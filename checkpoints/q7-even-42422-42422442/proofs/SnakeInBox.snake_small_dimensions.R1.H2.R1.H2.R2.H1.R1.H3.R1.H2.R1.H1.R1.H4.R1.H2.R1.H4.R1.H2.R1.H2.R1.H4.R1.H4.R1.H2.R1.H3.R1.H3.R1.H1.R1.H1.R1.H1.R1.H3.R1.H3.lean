import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s33003 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9445881521099197104318) (lf 1098968476816965668) (lf 57349)) (node (lf 88859811120682653817520134) (lf 13087014970) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1613893) (lf 1144013269854748700) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 1044951123436044330) (lf 7047258181) (lf 7047258181))) (node (node (lf 110512261111941) (lf 3457327) (lf 1153051258388316202) (lf 110512261111941)) (node (lf 1351139265060618276) (lf 819734303461523472) (lf 1351139265060618276) (lf 1351139265060618276)) (node (lf 59928820162629) (lf 1144050653250650140) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960235) (lf 7010510420318724866056) (lf 16040960235) (lf 16040960235))) (node (node (lf 44531361882121) (lf 3490135) (lf 1153051262549065832) (lf 44531361882121)) (node (lf 133602945163411) (lf 1080959575597105176) (lf 133602945163411) (lf 133602945163411)) (node (lf 132505178595473) (lf 9150539922645040398388) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129722695729) (lf 765688905688498188) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 2080612379) (lf 1080971122617221136) (lf 2080612379) (lf 2080612379)) (node (lf 66524816023593) (lf 1117005965339246616) (lf 66524816023593) (lf 66524816023593)) (node (lf 16711885001) (lf 1135043453861691488) (lf 16711885001) (lf 16711885001)) (node (lf 8523800631) (lf 9002776801278559600660) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1089541) (lf 1157564758855909568) (lf 91263223595046) (lf 1089541)) (node (lf 57727112241189) (lf 79166716444688) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670172895966150788) (lf 116553870163996) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369543845) (lf 134154579509296) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476885643) (lf 3522871) (lf 130849266139184) (lf 11476885643)) (node (lf 61026049810471) (lf 9150666003643397701648) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306960629901) (lf 1080950779504181278) (lf 130306960629901) (lf 130306960629901)) (node (lf 110016824881924623630630988) (lf 1044909887320358920) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 114358941221000) (lf 3342691) (lf 114358941221000) (lf 114358941221000)) (node (lf 64324987297813) (lf 100059450884120) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400632900) (lf 1135007169977778230) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419314385) (lf 1098955282677366796) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 105014031999119) (lf 116561319460888) (lf 105014031999119) (lf 105014031999119)) (node (lf 2064576) (lf 1144050653250650136) (lf 2064576) (lf 2064576)) (node (lf 1810587) (lf 116007872430092) (lf 1810587) (lf 1810587)) (node (lf 13872496543862660726840) (lf 1098959680723943444) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 13221601413) (lf 3326217) (lf 1153051258119880742) (lf 13221601413)) (node (lf 57728185999369) (lf 1143993478645219344) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535120437257) (lf 927851479636181020) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642341) (lf 17181696056) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 112159649513604) (lf 3506497) (lf 140753863868464) (lf 112159649513604)) (node (lf 105015105872015) (lf 139646432673816) (lf 105015105872015) (lf 105015105872015)) (node (lf 131405532717199) (lf 783718700582027304) (lf 131405532717199) (lf 131405532717199)) (node (lf 69826572574767) (lf 1153029265873731592) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 83417800140907063963435012) (lf 3277173) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 34638441930803) (lf 6442926104) (lf 34638441930803) (lf 34638441930803)) (node (lf 974919) (lf 7600959383852160712768) (lf 974919) (lf 974919)) (node (lf 66528306045013) (lf 9003074034455920082956) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1946361873) (lf 105557613084700) (lf 1946361873) (lf 1946361873)) (node (lf 69823216705567) (lf 1144001175226662940) (lf 69823216705567) (lf 69823216705567)) (node (lf 8389369941) (lf 122605479067668) (lf 8389369941) (lf 8389369941)) (node (lf 8255266875) (lf 7674593222366639472676) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 1122313) (lf 3490079) (lf 882798990016839722) (lf 1122313)) (node (lf 11678343306) (lf 1143993478645252112) (lf 11678343306) (lf 11678343306)) (node (lf 7969930299079227113608) (lf 1080977167783411740) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132506789388457) (lf 6124985639985762959368) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 96217938911371) (lf 3457357) (lf 1062953972912341048) (lf 96217938911371)) (node (lf 4362477609) (lf 783718697226534936) (lf 4362477609) (lf 4362477609)) (node (lf 53331750412305) (lf 864786792409727022) (lf 53331750412305) (lf 53331750412305)) (node (lf 140203773452463) (lf 9002677717688710758412) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3691241495) (lf 3506557) (lf 3691241495) (lf 3691241495)) (node (lf 9076653868811560468630) (lf 954873077803057176) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1630359) (lf 1144026463994642508) (lf 1630359) (lf 1630359)) (node (lf 136905641205973) (lf 1071934784022183950) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 88255274414891845003001860) (lf 878301993499017246) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 864796144030826654) (lf 918829986595848220) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 843877) (lf 1062972118612672548) (lf 843877) (lf 843877)) (node (lf 17249050869) (lf 882795691481890852) (lf 17249050869) (lf 17249050869))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304359002353) (lf 8781713118765142343716) (lf 77978150488493595035746308)) (node (lf 127005875314855) (lf 109964249792584) (lf 127005875314855) (lf 127005875314855)) (node (lf 97926681115943859833552900) (lf 918834384642424860) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564549) (lf 1098994318964588586) (lf 7852564549) (lf 7852564549))) (node (node (lf 900812293645844612) (lf 3244337) (lf 97860293378096) (lf 900812293645844612)) (node (lf 1433647) (lf 918813493921529872) (lf 1433647) (lf 1433647)) (node (lf 100344237589254090412032012) (lf 783713203023888414) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846282987) (lf 9002758780282980319240) (lf 16846282987) (lf 16846282987))) (node (node (lf 3288473609) (lf 3490139) (lf 3288473609) (lf 3288473609)) (node (lf 133052988022930) (lf 819754091852234776) (lf 133052988022930) (lf 133052988022930)) (node (lf 132505178546321) (lf 1144013269855109172) (lf 132505178546321) (lf 132505178546321)) (node (lf 13577312605488510992432) (lf 7231889365801174908940) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3959644171) (lf 86863767650328) (lf 3959644171) (lf 3959644171)) (node (lf 94300641436780481776877592) (lf 1080980466318344216) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 1007709) (lf 950352988990685192) (lf 1007709) (lf 1007709)) (node (lf 16712130743) (lf 936830091722620948) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 4630585349) (lf 3195139) (lf 1062940778772693030) (lf 4630585349)) (node (lf 31338833174537) (lf 810727101253746704) (lf 31338833174537) (lf 31338833174537)) (node (lf 4899528711) (lf 138546787074076) (lf 4899528711) (lf 4899528711)) (node (lf 7449927719) (lf 116010422566962) (lf 7449927719) (lf 7449927719))) (node (node (lf 5167489035) (lf 3277113) (lf 1071961172301299760) (lf 5167489035)) (node (lf 61026049777679) (lf 98959536390168) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898132620) (lf 900806793335734302) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104396091621) (lf 140746615554056) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12013707411) (lf 3342697) (lf 12013707411) (lf 12013707411)) (node (lf 12148170917) (lf 927841584031383576) (lf 12148170917) (lf 12148170917)) (node (lf 134704470204565) (lf 927851479636181050) (lf 134704470204565) (lf 134704470204565)) (node (lf 1153054011731804368) (lf 9002812825677532119052) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 999903581552427150) (lf 131954482479128) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 35738356244535) (lf 810734797835190300) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056403) (lf 140746884276236) (lf 2056403) (lf 2056403)) (node (lf 136905641238745) (lf 7674728321559367811092) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 7231862348606289805445) (lf 3227925) (lf 855777391849898026) (lf 7231862348606289805445)) (node (lf 128104447402121) (lf 810727101253779472) (lf 128104447402121) (lf 128104447402121)) (node (lf 99135164195684672269221896) (lf 1117002666804314140) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 62129453998121) (lf 1099008065611399276) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 43433863536651) (lf 3260741) (lf 1098976173398360114) (lf 43433863536651)) (node (lf 855780147877691534) (lf 819741997224149016) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8781650092566125297806) (lf 92365419659304) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826438291503) (lf 9002947931467330224136) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 117110136283283) (lf 3408249) (lf 117110136283283) (lf 117110136283283)) (node (lf 93694038668630720082395158) (lf 139646432919576) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1777875) (lf 954868680561950784) (lf 1777875) (lf 1777875)) (node (lf 68727329169461) (lf 6125057700878335901710) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 6509797393) (lf 113262784528412) (lf 6509797393) (lf 6509797393)) (node (lf 69823216607263) (lf 864783491727163420) (lf 69823216607263) (lf 69823216607263)) (node (lf 8389369885) (lf 1004393987374891044) (lf 8389369885) (lf 8389369885)) (node (lf 17114816755) (lf 1153012775078117412) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 40133852274697) (lf 3227941) (lf 1098971775351849002) (lf 40133852274697)) (node (lf 128654538793098) (lf 7084261372214724771856) (lf 128654538793098) (lf 128654538793098)) (node (lf 8560262142083443753096) (lf 1080980466318344220) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136905372803241) (lf 7674512142180183867400) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 6420178585566483398790) (lf 3457359) (lf 1062977062656868408) (lf 6420178585566483398790)) (node (lf 7583834161) (lf 954855485616750616) (lf 7583834161) (lf 7583834161)) (node (lf 44535388905489) (lf 927837187193028654) (lf 44535388905489) (lf 44535388905489)) (node (lf 8855513644349823500462) (lf 738667307924226060) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10671546503) (lf 3408255) (lf 10671546503) (lf 10671546503)) (node (lf 66524279136309) (lf 1135017065582231576) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510288981) (lf 1080977167783559246) (lf 6510288981) (lf 6510288981)) (node (lf 139104664461493) (lf 6567779561946705330196) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 98967322140804) (lf 107213658783784) (lf 98967322140804) (lf 98967322140804)) (node (lf 1144019320927797406) (lf 1080959575597105180) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1925349) (lf 1004396186532397094) (lf 1925349) (lf 1925349)) (node (lf 16980549853) (lf 1071946878650023972) (lf 16980549853) (lf 16980549853))))) (node (node (node (node (lf 1597573) (lf 141304358904001) (lf 1153055656032239652) (lf 1597573)) (node (lf 1035927981531660455) (lf 1117009268907638868) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 117111478853765) (lf 1080963973643681820) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443580645) (lf 14160429104) (lf 16443580645) (lf 16443580645))) (node (node (lf 5033517067) (lf 3375413) (lf 1071954575231434800) (lf 5033517067)) (node (lf 61026184060971) (lf 900799096754339856) (lf 61026184060971) (lf 61026184060971)) (node (lf 130305886871749) (lf 9371756724247253647390) (lf 130305886871749) (lf 130305886871749)) (node (lf 15772246187) (lf 7674611221371986198536) (lf 15772246187) (lf 15772246187))) (node (node (lf 114908697059469) (lf 3440993) (lf 114908697059469) (lf 114908697059469)) (node (lf 31339638579221) (lf 918833285130780696) (lf 31339638579221) (lf 31339638579221)) (node (lf 1080978823225868432) (lf 864791190456238134) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 13577312604388730732592) (lf 1153014972490792972) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1946329101) (lf 107214061027352) (lf 1946329101) (lf 1946329101)) (node (lf 11584834533905444192282) (lf 131948912312344) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 679963) (lf 1004417075240370184) (lf 679963) (lf 679963)) (node (lf 17114783927) (lf 1098959680723877908) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 4630683653) (lf 3293443) (lf 801731996895559718) (lf 4630683653)) (node (lf 26940786647049) (lf 900799095143333904) (lf 26940786647049) (lf 26940786647049)) (node (lf 15503794375) (lf 927847081589604380) (lf 15503794375) (lf 15503794375)) (node (lf 16040911047) (lf 1099000916571226162) (lf 16040911047) (lf 16040911047))) (node (node (lf 5167489029) (lf 3473723) (lf 1062957271447273520) (lf 5167489029)) (node (lf 91277957943850287122169870) (lf 109955994845208) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 61028331806795) (lf 927828391100006430) (lf 61028331806795) (lf 61028331806795)) (node (lf 9298240007368016167116) (lf 936823494652919816) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 46730922074131) (lf 3285391) (lf 46730922074131) (lf 46730922074131)) (node (lf 134702322573477) (lf 1116992771199516696) (lf 134702322573477) (lf 134702322573477)) (node (lf 9002984002601856041108) (lf 113256140750906) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16846315699) (lf 936825693676175372) (lf 16846315699) (lf 16846315699))) (node (node (lf 4362330141) (lf 86863767650332) (lf 4362330141) (lf 4362330141)) (node (lf 69823350956087) (lf 900806791724777500) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056347) (lf 950352989393338382) (lf 2056347) (lf 2056347)) (node (lf 1121531563521933528) (lf 8781695095570539806740) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 2617368583) (lf 3473689) (lf 1098971775351783466) (lf 2617368583)) (node (lf 1044928033423917192) (lf 900799095143366672) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128107132035271) (lf 954875276826345500) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807751456828358694338600) (lf 6124949611188743929864) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 96216999387275) (lf 3408201) (lf 8707908135768241799218) (lf 96216999387275)) (node (lf 1071961176664227982) (lf 918821190502694936) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 44535523156041) (lf 1080956277062631464) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507192090799) (lf 639588116121894924) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 116560313360530) (lf 3506553) (lf 116560313360530) (lf 116560313360530)) (node (lf 105015642841255) (lf 954868679756480536) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777815) (lf 1144019866924875840) (lf 1777815) (lf 1777815)) (node (lf 139104933028083) (lf 8781388847497343172622) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 6510092313) (lf 13087014940) (lf 6510092313) (lf 6510092313)) (node (lf 140200686117047) (lf 1116985074618007580) (lf 140200686117047) (lf 140200686117047)) (node (lf 794719) (lf 122606552743972) (lf 794719) (lf 794719)) (node (lf 1711436586065756268) (lf 7010528450110397169700) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 79791760605864921497911300) (lf 3162407) (lf 9002866885365735079978) (lf 79791760605864921497911300)) (node (lf 2885984269) (lf 7379454313390888255504) (lf 2885984269) (lf 2885984269)) (node (lf 13893214411) (lf 131948912312348) (lf 13893214411) (lf 13893214411)) (node (lf 9150666052579048063144) (lf 738665108900970504) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 7600842271574514024582) (lf 3424597) (lf 140753326932024) (lf 7600842271574514024582)) (node (lf 91882494649641645491159056) (lf 819750793317302296) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 62128917192777) (lf 1135002771931267118) (lf 62128917192777) (lf 62128917192777)) (node (lf 1974385) (lf 8707601870102859120652) (lf 1974385) (lf 1974385))) (node (node (lf 31337759301653) (lf 3539327) (lf 31337759301653) (lf 31337759301653)) (node (lf 31339772715033) (lf 112156629106712) (lf 31339772715033) (lf 31339772715033)) (node (lf 6510288969) (lf 1080980466318442580) (lf 6510288969) (lf 6510288969)) (node (lf 9298276040563618513076) (lf 1153011674492731412) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 125356406513796) (lf 107214061436974) (lf 125356406513796) (lf 125356406513796)) (node (lf 1441187619047669808) (lf 819754091852234780) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990887) (lf 122606955397162) (lf 1990887) (lf 1990887)) (node (lf 14093884496544902529118) (lf 8707664933691781955620) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 1204363) (lf 141303956250817) (lf 8707628905994274553894) (lf 1204363)) (node (lf 1384489) (lf 138551552344160) (lf 1384489) (lf 1384489)) (node (lf 8412670172896167502018) (lf 105557411708956) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676933) (lf 116011630624816) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624254603) (lf 3408183) (lf 107756703383600) (lf 13624254603)) (node (lf 61027123601455) (lf 1080943082923098128) (lf 61027123601455) (lf 61027123601455)) (node (lf 130306960662733) (lf 819742000042917918) (lf 130306960662733) (lf 130306960662733)) (node (lf 68727060930637) (lf 74770549178376) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 936828446616682632) (lf 3162467) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 64324987412501) (lf 1080962874132037656) (lf 64324987412501) (lf 64324987412501)) (node (lf 1990867) (lf 927841585239539766) (lf 1990867) (lf 1990867)) (node (lf 132507192074449) (lf 882782497342357516) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 86441664369572064459407374) (lf 107215269134360) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 11585104749883086422042) (lf 1117024657037197336) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1827037) (lf 1004392886252634124) (lf 1827037) (lf 1827037)) (node (lf 13872496543863466164312) (lf 9002812830075578630164) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 11074084997) (lf 3514795) (lf 1044926379994841126) (lf 11074084997)) (node (lf 57727112224777) (lf 79171279847440) (lf 57727112224777) (lf 57727112224777)) (node (lf 8486430125394151096454) (lf 1116998268757737500) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266164902) (lf 129756532932664) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112709673787525) (lf 3350935) (lf 1099008059235991600) (lf 112709673787525)) (node (lf 131403384971431) (lf 6442680344) (lf 131403384971431) (lf 131403384971431)) (node (lf 100948774286038799349235726) (lf 1134993975838244894) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1135037413930598604) (lf 140746615619592) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 46732801155093) (lf 3482023) (lf 46732801155093) (lf 46732801155093)) (node (lf 16443154581) (lf 109955995090968) (lf 16443154581) (lf 16443154581)) (node (lf 974937) (lf 136347495694394) (lf 974937) (lf 974937)) (node (lf 68727329415253) (lf 140746884055052) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 6509813785) (lf 107214061027356) (lf 6509813785) (lf 6509813785)) (node (lf 34638576148511) (lf 86867861291036) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510321741) (lf 1004392886789505044) (lf 6510321741) (lf 6510321741)) (node (lf 8523849851) (lf 1153055654958497812) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 13355835527) (lf 3490077) (lf 8781451913285289263146) (lf 13355835527)) (node (lf 3959808043) (lf 79171279880208) (lf 3959808043) (lf 3959808043)) (node (lf 128106595131529) (lf 1135019264605519900) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789404841) (lf 8707493781512778776584) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 113809185431687) (lf 3244363) (lf 1153051258925187122) (lf 113809185431687)) (node (lf 7583703087) (lf 1080950779503951896) (lf 7583703087) (lf 7583703087)) (node (lf 53331750412361) (lf 810743596881182766) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203907735759) (lf 666609713886167052) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1237015) (lf 3391869) (lf 1237015) (lf 1237015)) (node (lf 1107989974220161190) (lf 1135012667535654936) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1827015) (lf 954875277631717452) (lf 1827015) (lf 1827015)) (node (lf 139104664576181) (lf 1044913185855242254) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 319523) (lf 136352529055772) (lf 319523) (lf 319523)) (node (lf 105015642808479) (lf 819750793317302300) (lf 105015642808479) (lf 105015642808479)) (node (lf 1827023) (lf 122606552809508) (lf 1827023) (lf 1827023)) (node (lf 1711436585663037532) (lf 1153014974101405732) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 92918464454791) (lf 3391789) (lf 1153035865225297962) (lf 92918464454791)) (node (lf 7315267621) (lf 783705506442493968) (lf 7315267621) (lf 7315267621)) (node (lf 13893197963) (lf 1117024657037197340) (lf 13893197963) (lf 13893197963)) (node (lf 9150666052578913616040) (lf 6272640657369000624136) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 3288473615) (lf 3359063) (lf 1153051259730493502) (lf 3288473615)) (node (lf 63225878470707) (lf 918829986595848216) (lf 63225878470707) (lf 63225878470707)) (node (lf 132505178595533) (lf 98962489425972) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856913489) (lf 747674507178983436) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 31337759285257) (lf 878294295977984016) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339638497305) (lf 1144026463994478616) (lf 31339638497305) (lf 31339638497305)) (node (lf 5973286937) (lf 9372081013107238862932) (lf 5973286937) (lf 5973286937)) (node (lf 9298276040562678857908) (lf 6567806583544469602324) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 56628540203047) (lf 1116999922052169780) (lf 56628540203047) (lf 56628540203047)) (node (lf 614467) (lf 954862082686615580) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 93464864161834) (lf 1990851) (lf 1990851)) (node (lf 115457101795695841518534718) (lf 936838887815708708) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))))) (node (node (node (node (node (lf 155653) (lf 9445881518900173848766) (lf 140748494667812) (lf 155653)) (node (lf 100617059377319) (lf 105559559241763) (lf 100617059377319) (lf 100617059377319)) (node (lf 46734412161093) (lf 100059450884124) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 1062965521945559082) (lf 7047258149) (lf 7047258149))) (node (node (lf 110512261177481) (lf 3506479) (lf 9003083058147849257002) (lf 110512261177481)) (node (lf 1351139265060618252) (lf 8855256889685120040976) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 59928820162573) (lf 1144052852273938460) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846266603) (lf 7231871349203642138632) (lf 16846266603) (lf 16846266603))) (node (node (lf 3288473613) (lf 3359067) (lf 1153052362060709992) (lf 3288473613)) (node (lf 100067639189650) (lf 1116988373152940056) (lf 100067639189650) (lf 100067639189650)) (node (lf 132505178579145) (lf 1080962874132398132) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129722499121) (lf 6567806579146423091212) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3959660571) (lf 2349039640) (lf 3959660571) (lf 3959660571)) (node (lf 66524816023577) (lf 1135020364117164056) (lf 66524816023577) (lf 66524816023577)) (node (lf 136354006204616) (lf 1144050653250650208) (lf 136354006204616) (lf 136354006204616)) (node (lf 16712130803) (lf 1153014973027663892) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 872488965) (lf 1157563659344281792) (lf 882796790993518630) (lf 872488965)) (node (lf 31339370061863) (lf 711647907975200784) (lf 31339370061863) (lf 31339370061863)) (node (lf 1630279) (lf 6442926108) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 17180549168) (lf 1892455) (lf 1892455))) (node (node (lf 13624500363) (lf 3178809) (lf 134148203675696) (lf 13624500363)) (node (lf 34637770743823) (lf 86863432089624) (lf 34637770743823) (lf 34637770743823)) (node (lf 8707854109071898132676) (lf 1144001175226892318) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104396091627) (lf 1062924286098276360) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 3422724115) (lf 3424615) (lf 3422724115) (lf 3422724115)) (node (lf 11363446580124630417428) (lf 864791188308672536) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 102762089264516544363790356) (lf 1144014369366736950) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1153054011731837160) (lf 140746883989516) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 999886538786652302) (lf 6442737688) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 2064564) (lf 1144052852273938456) (lf 2064564) (lf 2064564)) (node (lf 1827019) (lf 122604942196748) (lf 1827019) (lf 1827019)) (node (lf 13872496542763149099064) (lf 140747420925972) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 11074183301) (lf 3195149) (lf 1153052357631524902) (lf 11074183301)) (node (lf 89464347826474012186542088) (lf 711647907975233552) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 57729259970569) (lf 954873077803057180) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500738633) (lf 1099000917779185732) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 112159850864772) (lf 3522881) (lf 855781789896474674) (lf 112159850864772)) (node (lf 131404458746023) (lf 756691601501437976) (lf 131404458746023) (lf 131404458746023)) (node (lf 131405532684431) (lf 810740298346299432) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856700463) (lf 8560226073697495678984) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 83418980840614172431630340) (lf 3309941) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772796967) (lf 131948912001048) (lf 31339772796967) (lf 31339772796967)) (node (lf 581655) (lf 900825485033406528) (lf 581655) (lf 581655)) (node (lf 66528306044981) (lf 1153051256375050252) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 4362313753) (lf 107215269134364) (lf 4362313753) (lf 4362313753)) (node (lf 34638307647519) (lf 783718697226534940) (lf 34638307647519) (lf 34638307647519)) (node (lf 6241820701) (lf 1062965520469164052) (lf 6241820701) (lf 6241820701)) (node (lf 17114833147) (lf 8560036937906308562980) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 40133852209157) (lf 3244321) (lf 936842186350592042) (lf 40133852209157)) (node (lf 15704899755) (lf 6198817656675055681552) (lf 15704899755) (lf 15704899755)) (node (lf 8560226109437932765320) (lf 1117005965339246620) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136904835899593) (lf 6272559592575707807752) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 113810124955787) (lf 3490125) (lf 1071961172301299768) (lf 113810124955787)) (node (lf 3288670225) (lf 92362869375000) (lf 3288670225) (lf 3288670225)) (node (lf 62127843434513) (lf 900815589428756526) (lf 62127843434513) (lf 62127843434513)) (node (lf 140203773255855) (lf 1153002877862707212) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 3691175943) (lf 3539325) (lf 3691175943) (lf 3691175943)) (node (lf 35737953558581) (lf 109957605818392) (lf 35737953558581) (lf 35737953558581)) (node (lf 2023575) (lf 9372026965513663807564) (lf 2023575) (lf 2023575)) (node (lf 136905641205941) (lf 1153052356020912142) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 99517145063557) (lf 878307491057238046) (lf 99517145063557) (lf 99517145063557)) (node (lf 1144019871287656622) (lf 927837185984806940) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 942183) (lf 1098994318561935396) (lf 942183) (lf 942183)) (node (lf 17249050861) (lf 936838887815643172) (lf 17249050861) (lf 17249050861))))) (node (node (node (node (lf 1106053) (lf 141304359002305) (lf 9003074047650059616292) (lf 1106053)) (node (lf 100617059360903) (lf 112163273048140) (lf 100617059360903) (lf 100617059360903)) (node (lf 117111747322053) (lf 927841584031383580) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564517) (lf 140751649718314) (lf 7852564517) (lf 7852564517))) (node (node (lf 900812294115631238) (lf 3326257) (lf 855781789896425520) (lf 900812294115631238)) (node (lf 26941189349415) (lf 79171280125968) (lf 26941189349415) (lf 26941189349415)) (node (lf 100344827939109294114947084) (lf 8855220868584682405918) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943819) (lf 765686706665242632) (lf 16040943819) (lf 16040943819))) (node (node (lf 44533509398537) (lf 3318163) (lf 44533509398537) (lf 44533509398537)) (node (lf 133053122240658) (lf 98959939239960) (lf 133053122240658) (lf 133053122240658)) (node (lf 941365585509941392) (lf 100062001053750) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 111225344864161882050265136) (lf 8707628891700623392780) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10671579283) (lf 86865915133976) (lf 10671579283) (lf 10671579283)) (node (lf 94300641436780481642561560) (lf 1117009263874179096) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 761883) (lf 122604673695752) (lf 761883) (lf 761883)) (node (lf 17114783987) (lf 1044916484390125588) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 1071947978161651750) (lf 1409392645)) (node (lf 57728185999399) (lf 819734300642705424) (lf 57728185999399) (lf 57728185999399)) (node (lf 6912860231) (lf 139646432919580) (lf 6912860231) (lf 6912860231)) (node (lf 108203214782563847118569510) (lf 122607492333618) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1946296333) (lf 3359035) (lf 1098982770468175920) (lf 1946296333)) (node (lf 91276186993368266130636814) (lf 100059182235672) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8707854107422429315212) (lf 918821191845249054) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057823949) (lf 7674647250169005228040) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 12013756563) (lf 3178861) (lf 12013756563) (lf 12013756563)) (node (lf 12148170901) (lf 954863182198259736) (lf 12148170901) (lf 12148170901)) (node (lf 9003002018649834406084) (lf 109957605818426) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1153054011597586640) (lf 1153019370537369612) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 8191210140077751713934) (lf 136352529055768) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738356244527) (lf 819741997224149020) (lf 35738356244527) (lf 35738356244527)) (node (lf 1728667) (lf 140751649472524) (lf 1728667) (lf 1728667)) (node (lf 9445854497302812360920) (lf 8781587009179482718228) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 1105927) (lf 3277077) (lf 882798990016774186) (lf 1105927)) (node (lf 128104447385737) (lf 819734300642738192) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135754527527676485877768) (lf 1135017065582231580) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66527500509225) (lf 1099008066416705644) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 25840603750407) (lf 3293509) (lf 140749434191922) (lf 25840603750407)) (node (lf 1071961176664260774) (lf 86865311154200) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8781650092566125265038) (lf 864783493874843688) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826438094895) (lf 1153035862943596552) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 117110136283269) (lf 3424633) (lf 117110136283269) (lf 117110136283269)) (node (lf 93696104730989123407855654) (lf 900825483422728216) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827033) (lf 1080969471202164800) (lf 1827033) (lf 1827033)) (node (lf 112434676557187077582389300) (lf 6272631653468280750094) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 6510092317) (lf 116561319460892) (lf 6510092317) (lf 6510092317)) (node (lf 96114251527134608588390430) (lf 954855485616750620) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 14832804045) (lf 950352990869733412) (lf 14832804045) (lf 14832804045)) (node (lf 17114816747) (lf 765702099828031524) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 40134926016521) (lf 3260709) (lf 140748897321002) (lf 40134926016521)) (node (lf 3288686629) (lf 711647912404434960) (lf 3288686629) (lf 3288686629)) (node (lf 1663051) (lf 1117009263874179100) (lf 1663051) (lf 1663051)) (node (lf 132506789159081) (lf 8707529810309797806088) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 7600842263877932630150) (lf 3490127) (lf 1071984262045827128) (lf 7600842263877932630150)) (node (lf 7583703057) (lf 92365419511832) (lf 7583703057) (lf 7583703057)) (node (lf 62128917192781) (lf 954858784957300782) (lf 62128917192781) (lf 62128917192781)) (node (lf 9372026984762365821102) (lf 6567779557548658819084) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 12282224791) (lf 3441023) (lf 12282224791) (lf 12282224791)) (node (lf 35737953558569) (lf 1144024264971190296) (lf 35737953558569) (lf 35737953558569)) (node (lf 5973385289) (lf 1117005965339394126) (lf 5973385289) (lf 5973385289)) (node (lf 139104664330421) (lf 738671706507608084) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 125356406538405) (lf 954870335063883822) (lf 125356406538405) (lf 125356406538405)) (node (lf 1581121) (lf 1116988373152940060) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 122606686961702) (lf 1990885) (lf 1990885)) (node (lf 16980484317) (lf 1098968476816900132) (lf 16980484317) (lf 16980484317))))) (node (node (node (node (lf 1138823) (lf 141304224751857) (lf 765703199339659302) (lf 1138823)) (node (lf 1035923583082487942) (lf 1135023667417153620) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 125908377247941) (lf 1116992771199516700) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241477) (lf 14965735472) (lf 15638241477) (lf 15638241477))) (node (node (lf 9597722763) (lf 3391797) (lf 1098976173398310960) (lf 9597722763)) (node (lf 34637904994343) (lf 918813495263854608) (lf 34637904994343) (lf 34637904994343)) (node (lf 130305886871693) (lf 7379517371482252951582) (lf 130305886871693) (lf 130305886871693)) (node (lf 9224444023324234301610) (lf 8781415865796572561416) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114908697059465) (lf 3473761) (lf 114908697059465) (lf 114908697059465)) (node (lf 64325255864371) (lf 927840484519739416) (lf 64325255864371) (lf 64325255864371)) (node (lf 696403) (lf 7527172402059630149686) (lf 696403) (lf 696403)) (node (lf 132507192107241) (lf 801717702841729036) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10478164980977407000588) (lf 107214463729688) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11585104751532957909034) (lf 136347495694360) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1007691) (lf 1004380791624548364) (lf 1007691) (lf 1007691)) (node (lf 16577781943) (lf 140747420860436) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4630814725) (lf 3318163) (lf 855775192826708006) (lf 4630814725)) (node (lf 57727649128485) (lf 918813493921251344) (lf 57727649128485) (lf 57727649128485)) (node (lf 13490512007) (lf 954868679756480540) (lf 13490512007) (lf 13490512007)) (node (lf 16040911015) (lf 122608297689144) (lf 16040911015) (lf 16040911015))) (node (node (lf 5167620109) (lf 3506491) (lf 1062963868517138480) (lf 5167620109)) (node (lf 91277957943849737030778894) (lf 112155286536216) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 61028197556295) (lf 954849988864278558) (lf 61028197556295) (lf 61028197556295)) (node (lf 1135039063399416036) (lf 1044909887320424456) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 29139004497941) (lf 3375473) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702322573461) (lf 1135007169977434136) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002017000365523092) (lf 1080977167783411770) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9224480056519836713138) (lf 1062926485121597452) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 6509813789) (lf 86865915133980) (lf 6509813789) (lf 6509813789)) (node (lf 69823350956079) (lf 918821190502694940) (lf 69823350956079) (lf 69823350956079)) (node (lf 9224371956932425629850) (lf 1004396184921784334) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1153058410315186392) (lf 8781713109969049321492) (lf 1153058410315186392) (lf 1153058410315186392)))) (node (node (node (lf 9597689991) (lf 3375389) (lf 140748897255466) (lf 9597689991)) (node (lf 127554691580040) (lf 918813493921284112) (lf 127554691580040) (lf 127554691580040)) (node (lf 128107132035269) (lf 112156629106716) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807751488355205487591464) (lf 630578717843881992) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 113809185431691) (lf 3424585) (lf 8781695112063214223410) (lf 113809185431691)) (node (lf 3288719401) (lf 927828389891653656) (lf 3288719401) (lf 3288719401)) (node (lf 53331750412365) (lf 1116985074618466344) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203907735783) (lf 639588116658765836) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 954862087049461892) (lf 3187075) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015642742935) (lf 105559559241752) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728711) (lf 7822347338732888768584) (lf 1728711) (lf 1728711)) (node (lf 136905641320661) (lf 8781397854696597929998) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 6510092305) (lf 131948911812636) (lf 6510092305) (lf 6510092305)) (node (lf 106115691307167) (lf 1134999473395925020) (lf 106115691307167) (lf 106115691307167)) (node (lf 778319) (lf 950357388916310052) (lf 778319) (lf 778319)) (node (lf 1711436586065756252) (lf 8707628904894762926116) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 79791760605869319544422404) (lf 3211559) (lf 1153025969620500522) (lf 79791760605869319544422404)) (node (lf 7315218469) (lf 756683908678221840) (lf 7315218469) (lf 7315218469)) (node (lf 15772262603) (lf 136347495694364) (lf 15772262603) (lf 15772262603)) (node (lf 8855486620552901755048) (lf 8560027915313891016712) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1187857) (lf 3473749) (lf 140753461166136) (lf 1187857)) (node (lf 1466419) (lf 95661404307480) (lf 1466419) (lf 1466419)) (node (lf 53331750363153) (lf 1144009971320225838) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856946281) (lf 8781388846397831544844) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 31337759301641) (lf 107212047581200) (lf 31337759301641) (lf 31337759301641)) (node (lf 66524279136297) (lf 1080976068271767576) (lf 66524279136297) (lf 66524279136297)) (node (lf 8120967257) (lf 1117009263874277460) (lf 8120967257) (lf 8120967257)) (node (lf 9298276040563618382004) (lf 747678905225494548) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1368103) (lf 1080971124630487086) (lf 1368103) (lf 1368103)) (node (lf 17248559295) (lf 98959939239964) (lf 17248559295) (lf 17248559295)) (node (lf 1892547) (lf 950357389318963242) (lf 1892547) (lf 1892547)) (node (lf 14093884496544902398014) (lf 9002812838871671652388) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 1597579) (lf 1157564759124410608) (lf 8781415882289246978086) (lf 1597579)) (node (lf 26940786663461) (lf 139651063988320) (lf 26940786663461) (lf 26940786663461)) (node (lf 7822338331541218279556) (lf 109955995090972) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676901) (lf 127558314950704) (lf 15906676901) (lf 15906676901))) (node (node (lf 10403045515) (lf 3424567) (lf 114354578456624) (lf 10403045515)) (node (lf 61026184060943) (lf 1116971880478933008) (lf 61026184060943) (lf 61026184060943)) (node (lf 130306155323533) (lf 9150404802561591132190) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389533805) (lf 855758700152225800) (lf 8389533805) (lf 8389533805))) (node (node (lf 936828446616682632) (lf 3228003) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 31339638464533) (lf 1116991671687872536) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728659) (lf 954863183003811894) (lf 1728659) (lf 1728659)) (node (lf 141303419347177) (lf 936825693676109836) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 87421577519247) (lf 109964249595928) (lf 87421577519247) (lf 87421577519247)) (node (lf 16980123829) (lf 1135039055815114776) (lf 16980123829) (lf 16980123829)) (node (lf 1810643) (lf 950352989259120652) (lf 1810643) (lf 1810643)) (node (lf 13872496543863466164280) (lf 1153019371074240532) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 13221568645) (lf 3178761) (lf 1062940778772758566) (lf 13221568645)) (node (lf 31339370061833) (lf 1080943082922508304) (lf 31339370061833) (lf 31339370061833)) (node (lf 1646665) (lf 1135012667535654940) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 129757338239032) (lf 1908841) (lf 1908841))) (node (node (lf 79174300680324) (lf 3375425) (lf 140753326932016) (lf 79174300680324)) (node (lf 105015105904783) (lf 131948911755288) (lf 105015105904783) (lf 105015105904783)) (node (lf 100949364644900102929465358) (lf 1144001175227203614) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135039063399366860) (lf 7674701293364533772296) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 29139004465157) (lf 3178869) (lf 29139004465157) (lf 29139004465157)) (node (lf 134702322458773) (lf 112155286781976) (lf 134702322458773) (lf 134702322458773)) (node (lf 729111) (lf 138546787385402) (lf 729111) (lf 729111)) (node (lf 68727597867109) (lf 1153025967607234572) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 4362330129) (lf 107214597963804) (lf 4362330129) (lf 4362330129)) (node (lf 69823216705591) (lf 1080950779503951900) (lf 69823216705591) (lf 69823216705591)) (node (lf 8389402717) (lf 950352989795991572) (lf 8389402717) (lf 8389402717)) (node (lf 8389615675) (lf 6272640672762163413028) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 11208417415) (lf 3522845) (lf 9002812842170206535722) (lf 11208417415)) (node (lf 3959775243) (lf 1080943082922541072) (lf 3959775243) (lf 3959775243)) (node (lf 128107668971721) (lf 1144026463994478620) (lf 128107668971721) (lf 128107668971721)) (node (lf 136904835915977) (lf 1152998479547695112) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 96217938927759) (lf 3342667) (lf 1153052358436831282) (lf 96217938927759)) (node (lf 35737416622121) (lf 1116979577059786776) (lf 35737416622121) (lf 35737416622121)) (node (lf 62127843434569) (lf 819750796135940142) (lf 62127843434569) (lf 62127843434569)) (node (lf 140203907735727) (lf 6567707499954620760076) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 2080579607) (lf 3416479) (lf 2080579607) (lf 2080579607)) (node (lf 1107989974220161174) (lf 1144019866924613656) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2023647) (lf 1080976068271931468) (lf 2023647) (lf 2023647)) (node (lf 139104933028069) (lf 1062927584633159694) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 417827) (lf 138551552344092) (lf 417827) (lf 417827)) (node (lf 140200551833775) (lf 95661404307484) (lf 140200551833775) (lf 140200551833775)) (node (lf 2089183) (lf 1004407181514620964) (lf 2089183) (lf 2089183)) (node (lf 17249050875) (lf 801730896981262372) (lf 17249050875) (lf 17249050875)))) (node (node (node (lf 110510650499207) (lf 3457325) (lf 1153049059365027882) (lf 110510650499207)) (node (lf 7315267597) (lf 8855220860888101011472) (lf 7315267597) (lf 7315267597)) (node (lf 8634004080183119200394) (lf 1135039055815114780) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1925227) (lf 747672308155727880) (lf 1925227) (lf 1925227))) (node (node (lf 44533509398543) (lf 3408215) (lf 9003083069142965534782) (lf 44533509398543)) (node (lf 92487031301390908245950482) (lf 927837185984806936) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 114912858316945) (lf 864790090944610356) (lf 114912858316945) (lf 114912858316945)) (node (lf 62129856913457) (lf 747674507715854348) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3825410057) (lf 878301992559493136) (lf 3825410057) (lf 3825410057)) (node (lf 66524279119913) (lf 954876376337989656) (lf 66524279119913) (lf 66524279119913)) (node (lf 8120901657) (lf 1117024657037197408) (lf 8120901657) (lf 8120901657)) (node (lf 2023543) (lf 765693304271880212) (lf 2023543) (lf 2023543))) (node (node (lf 88858040197222780681601030) (lf 1135014320561684532) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1614019) (lf 98962489376796) (lf 1614019) (lf 1614019)) (node (lf 1089999768121016514) (lf 950363986388828202) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 141304358887615) (lf 1044925280483213348) (lf 141304358887615) (lf 141304358887615)))))) (node (node (node (node (node (lf 286725) (lf 9408965512754617893054) (lf 8707718976887310499876) (lf 286725)) (node (lf 96218610196615) (lf 105559559266368) (lf 96218610196615) (lf 96218610196615)) (node (lf 97926681079912863791333380) (lf 864791188308672540) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852630117) (lf 1071972721200316458) (lf 7852630117) (lf 7852630117))) (node (node (lf 756683911430455428) (lf 3178801) (lf 1153052357899960362) (lf 756683911430455428)) (node (lf 1351139264657915916) (lf 9150404794865009737744) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 59928551661581) (lf 6420223629252828135454) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 7674593206973476683784) (lf 15906726091) (lf 15906726091))) (node (node (lf 5435957261) (lf 3391835) (lf 1153052362329145452) (lf 5435957261)) (node (lf 133053122248883) (lf 1135002771930857496) (lf 133053122248883) (lf 133053122248883)) (node (lf 114912724066449) (lf 1116991671688233012) (lf 114912724066449) (lf 114912724066449)) (node (lf 62129454063665) (lf 765688906225369100) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3959676955) (lf 4496523288) (lf 3959676955) (lf 3959676955)) (node (lf 66524279021593) (lf 1144027563506122776) (lf 66524279021593) (lf 66524279021593)) (node (lf 761939) (lf 1144052852273938528) (lf 761939) (lf 761939)) (node (lf 17114800375) (lf 801722100888240148) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1409359877) (lf 3162371) (lf 936839987327270950) (lf 1409359877)) (node (lf 26940786663433) (lf 756683904919994384) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302198343) (lf 131948912001052) (lf 5302198343) (lf 5302198343)) (node (lf 7449944167) (lf 17181597744) (lf 7449944167) (lf 7449944167))) (node (node (lf 7453250302387237781643) (lf 3211577) (lf 17180327984) (lf 7453250302387237781643)) (node (lf 61027123585067) (lf 92361661317144) (lf 61027123585067) (lf 61027123585067)) (node (lf 8117504253868195217548) (lf 864777996316704798) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057873101) (lf 1071931485487235080) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10134659219) (lf 3211625) (lf 10134659219) (lf 10134659219)) (node (lf 11363716797751741530132) (lf 900819985864507416) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 102762974726248130400632852) (lf 9372080996614564446262) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1085498367919587536) (lf 801717703244398604) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 999903581552459926) (lf 6442999832) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 16913006772) (lf 756691601501437980) (lf 16913006772) (lf 16913006772)) (node (lf 2056415) (lf 1062972117002059788) (lf 2056415) (lf 2056415)) (node (lf 141303956300009) (lf 8781505944386189901844) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 13221666949) (lf 3244301) (lf 801734195516145706) (lf 13221666949)) (node (lf 92919941079177) (lf 756683904920027152) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874249) (lf 109957605818396) (lf 57729796874249) (lf 57729796874249)) (node (lf 66528037642313) (lf 140751649931332) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1171471) (lf 3547567) (lf 882803388063350834) (lf 1171471)) (node (lf 131403384938639) (lf 783713199668314136) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092566125297862) (lf 819747495050919976) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826438324303) (lf 8707800026287440527368) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 83418980840616371454885892) (lf 3252619) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 31339772796951) (lf 136347495383064) (lf 31339772796951) (lf 31339772796951)) (node (lf 974871) (lf 918839883542921280) (lf 974871) (lf 974871)) (node (lf 66528305913909) (lf 1153052355886694412) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 6509797401) (lf 109964249595932) (lf 6509797401) (lf 6509797401)) (node (lf 69823216672815) (lf 819747494782369820) (lf 69823216672815) (lf 69823216672815)) (node (lf 8389369933) (lf 140751649538068) (lf 8389369933) (lf 8389369933)) (node (lf 16980599027) (lf 8707610890496253411364) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 40134925950981) (lf 3178789) (lf 1062942977796014122) (lf 40134925950981)) (node (lf 128654538793098) (lf 6715326490739862650896) (lf 128654538793098) (lf 128654538793098)) (node (lf 8560262138234951729288) (lf 1144027563506122780) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835899561) (lf 666607514862911496) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 96217938911367) (lf 3359055) (lf 140750642249784) (lf 96217938911367)) (node (lf 7583703081) (lf 864783491727163416) (lf 7583703081) (lf 7583703081)) (node (lf 53331750395977) (lf 918829987938271278) (lf 53331750395977) (lf 53331750395977)) (node (lf 9372026984762366017742) (lf 6125057699778824273932) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10671546515) (lf 3359103) (lf 10671546515) (lf 10671546515)) (node (lf 31339772813353) (lf 1080973869248479256) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076798002143725928598) (lf 954876377143345230) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 136905641074869) (lf 6272631656766815633428) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 125906229469349) (lf 107212987695134) (lf 125906229469349) (lf 125906229469349)) (node (lf 1144019871287656606) (lf 954858784151683100) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 106994141370981130044981282) (lf 1099000915631702052) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050845) (lf 1044925280483147812) (lf 17249050845) (lf 17249050845))))) (node (node (node (node (lf 1138821) (lf 141304358969585) (lf 1153051257985663012) (lf 1138821)) (node (lf 127005875364007) (lf 113262784675918) (lf 127005875364007) (lf 127005875364007)) (node (lf 112713432342661) (lf 954863182198259740) (lf 112713432342661) (lf 112713432342661)) (node (lf 6778560549) (lf 140752455024682) (lf 6778560549) (lf 6778560549))) (node (node (lf 900812294115631236) (lf 3162419) (lf 1044932977064558640) (lf 900812294115631236)) (node (lf 34637904994347) (lf 1080943082922786832) (lf 34637904994347) (lf 34637904994347)) (node (lf 100344827939107644646129676) (lf 810734800788160542) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040943787) (lf 765686707202113544) (lf 16040943787) (lf 16040943787))) (node (node (lf 5436219409) (lf 3375457) (lf 5436219409) (lf 5436219409)) (node (lf 1482805) (lf 864790088797028376) (lf 1482805) (lf 1482805)) (node (lf 1080978823360118928) (lf 1116992771199549494) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 13577312605488510795824) (lf 8781415867995595816972) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10671579275) (lf 107212987154456) (lf 10671579275) (lf 10671579275)) (node (lf 34638576115755) (lf 1135023662652096536) (lf 34638576115755) (lf 34638576115755)) (node (lf 680011) (lf 122604673761288) (lf 680011) (lf 680011)) (node (lf 16577880247) (lf 1062930883168043028) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 2483134469) (lf 3252619) (lf 1098969576328527910) (lf 2483134469)) (node (lf 57727112241161) (lf 79168729710608) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302181895) (lf 900825483422728220) (lf 5302181895) (lf 5302181895)) (node (lf 16040927463) (lf 1062972119552196658) (lf 16040927463) (lf 16040927463))) (node (node (lf 5167521805) (lf 3391803) (lf 140750239547440) (lf 5167521805)) (node (lf 91277957943850287122169894) (lf 3892543512) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854109071898083468) (lf 8855355976573503766558) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104396091597) (lf 855758700152291336) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7748434236364146507923) (lf 3195245) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16443154611) (lf 100062001020952) (lf 16443154611) (lf 16443154611)) (node (lf 8117540287063797563540) (lf 1080973869248479290) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7852679219) (lf 855760899175546892) (lf 7852679219) (lf 7852679219))) (node (node (lf 2080612377) (lf 138551552344088) (lf 2080612377) (lf 2080612377)) (node (lf 69823350956091) (lf 86865311154204) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056395) (lf 140752454778892) (lf 2056395) (lf 2056395)) (node (lf 1153058410315284712) (lf 9002947938064399990804) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 2617319431) (lf 3293461) (lf 1062942977795948586) (lf 2617319431)) (node (lf 92919873962120) (lf 79168729743376) (lf 92919873962120) (lf 92919873962120)) (node (lf 99135754527527676485861384) (lf 1144024264971190300) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108807751488355205487820840) (lf 140753864646772) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 43433863667727) (lf 3342661) (lf 8707718984583891894322) (lf 43433863667727)) (node (lf 1071952929991475342) (lf 864777994168942616) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8781650092016033906830) (lf 900812290893873192) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203907735787) (lf 8707908112678497615880) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 98966046916740) (lf 3449251) (lf 98966046916740) (lf 98966046916740)) (node (lf 93696104730989123407855638) (lf 918839882200645656) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777863) (lf 1116998268757999680) (lf 1777863) (lf 1777863)) (node (lf 112434528969722038816768052) (lf 738668407435853838) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 4362280977) (lf 6442737692) (lf 4362280977) (lf 4362280977)) (node (lf 106115691372719) (lf 92365419511836) (lf 106115691372719) (lf 106115691372719)) (node (lf 16980353237) (lf 1004396186398179364) (lf 16980353237) (lf 16980353237)) (node (lf 2072701) (lf 6567806592340562624548) (lf 2072701) (lf 2072701)))) (node (node (node (lf 40134926082057) (lf 3309861) (lf 8707718980185845383210) (lf 40134926082057)) (node (lf 3288686605) (lf 6715371526736136437776) (lf 3288686605) (lf 3288686605)) (node (lf 5302231115) (lf 1135023662652096540) (lf 5302231115) (lf 5302231115)) (node (lf 136904835670185) (lf 1153002877594271752) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 7600842271574581174410) (lf 3375445) (lf 1071986461069115448) (lf 7600842271574581174410)) (node (lf 62126769446953) (lf 1144006672784883736) (lf 62126769446953) (lf 62126769446953)) (node (lf 53331750395921) (lf 1080959575597514798) (lf 53331750395921) (lf 53331750395921)) (node (lf 9372026984762097385646) (lf 738667308461096972) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 12282159239) (lf 3473791) (lf 12282159239) (lf 12282159239)) (node (lf 35737953558553) (lf 927853678659469336) (lf 35737953558553) (lf 35737953558553)) (node (lf 8120901717) (lf 1135020364117311566) (lf 8120901717) (lf 8120901717)) (node (lf 134705544077493) (lf 8707601874500905631764) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 125355601207428) (lf 95663954444323) (lf 125355601207428) (lf 125355601207428)) (node (lf 4362592313) (lf 1135002771930857500) (lf 4362592313) (lf 4362592313)) (node (lf 1876163) (lf 122606687027238) (lf 1876163) (lf 1876163)) (node (lf 9445872513900345131228) (lf 140748494602276) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 1204359) (lf 141304224751809) (lf 765703199876530214) (lf 1204359)) (node (lf 1035927981128999046) (lf 131954482479200) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 117111747289221) (lf 1135007169977434140) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241445) (lf 104459175182384) (lf 15638241445) (lf 15638241445))) (node (node (lf 10403029131) (lf 3506485) (lf 140749434142768) (lf 10403029131)) (node (lf 26941189316623) (lf 927820694518611984) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306155323589) (lf 7527091324072197799966) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941613) (lf 1153014972222357512) (lf 1941613) (lf 1941613))) (node (node (lf 114908697043081) (lf 3490145) (lf 114908697043081) (lf 114908697043081)) (node (lf 29140480991253) (lf 954862082686615576) (lf 29140480991253) (lf 29140480991253)) (node (lf 1745107) (lf 900819987475267638) (lf 1745107) (lf 1745107)) (node (lf 141303419363565) (lf 76969572433932) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1302559) (lf 107214597963800) (lf 1302559) (lf 1302559)) (node (lf 11585104751532957909018) (lf 138546787385368) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1007643) (lf 950340894631034892) (lf 1007643) (lf 1007643)) (node (lf 2039929) (lf 801722101290909716) (lf 2039929) (lf 2039929)))) (node (node (node (lf 9463472261) (lf 3326211) (lf 882796790993584166) (lf 9463472261)) (node (lf 31338833158153) (lf 927820693310210064) (lf 31338833158153) (lf 31338833158153)) (node (lf 15503843527) (lf 105559559241756) (lf 15503843527) (lf 15503843527)) (node (lf 16577781927) (lf 107757710114872) (lf 16577781927) (lf 16577781927))) (node (node (lf 81000833945388945089052676) (lf 3522875) (lf 140753058463792) (lf 81000833945388945089052676)) (node (lf 105015105904807) (lf 113254932381720) (lf 105015105904807) (lf 105015105904807)) (node (lf 61028197556239) (lf 1080950779504492574) (lf 61028197556239) (lf 61028197556239)) (node (lf 1080994218402152652) (lf 1062924286098341896) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 46731190542357) (lf 3408241) (lf 46731190542357) (lf 46731190542357)) (node (lf 12148056213) (lf 1144014369366392856) (lf 12148056213) (lf 12148056213)) (node (lf 729171) (lf 116554675683386) (lf 729171) (lf 729171)) (node (lf 2007157) (lf 1071933684510556172) (lf 2007157) (lf 2007157))) (node (node (lf 2080579601) (lf 107212987154460) (lf 2080579601) (lf 2080579601)) (node (lf 69823350956063) (lf 927828389891653660) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810525) (lf 122605076348942) (lf 1810525) (lf 1810525)) (node (lf 1153058410180968664) (lf 9003074038853966594068) (lf 1153058410180968664) (lf 1153058410180968664)))) (node (node (node (lf 11208302727) (lf 3391773) (lf 801734195918815274) (lf 11208302727)) (node (lf 127554691563656) (lf 927820693310242832) (lf 127554691563656) (lf 127554691563656)) (node (lf 114912455598217) (lf 1080976068271767580) (lf 114912455598217) (lf 114912455598217)) (node (lf 108807751488355205353373736) (lf 630578718380752904) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 87420906365063) (lf 3457353) (lf 8781713126461723738162) (lf 87420906365063)) (node (lf 4362477615) (lf 954849988058529816) (lf 4362477615) (lf 4362477615)) (node (lf 62127843434573) (lf 1144006672785342504) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192058063) (lf 6051198665889813790732) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 954862087049461892) (lf 3219847) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135802505322663) (lf 1080969471201902616) (lf 135802505322663) (lf 135802505322663)) (node (lf 2023635) (lf 954873078608461896) (lf 2023635) (lf 2023635)) (node (lf 136905641320629) (lf 1153012773601722382) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10625756967207314882576) (lf 131948912074780) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 140200686117039) (lf 1144006672784883740) (lf 140200686117039) (lf 140200686117039)) (node (lf 1040479) (lf 1004400584444756004) (lf 1040479) (lf 1040479)) (node (lf 1711436586065690716) (lf 8781415881189735350308) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 79791760605869320014209030) (lf 3457321) (lf 8707746001783609655338) (lf 79791760605869320014209030)) (node (lf 7315218445) (lf 8855193839290336739344) (lf 7315218445) (lf 7315218445)) (node (lf 13758980235) (lf 138546787385372) (lf 13758980235) (lf 13758980235)) (node (lf 9150634525732254580904) (lf 8707601867903835865096) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 26939175854093) (lf 3490133) (lf 140753863868472) (lf 26939175854093)) (node (lf 32439284441139) (lf 864786790262095896) (lf 32439284441139) (lf 32439284441139)) (node (lf 62128917192721) (lf 819754094670823476) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856946257) (lf 9002749775282748817420) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1677893641) (lf 107212047613968) (lf 1677893641) (lf 1677893641)) (node (lf 66524279136281) (lf 1117004865827602456) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510288921) (lf 1135023662652194900) (lf 6510288921) (lf 6510288921)) (node (lf 9150688575524852891828) (lf 747678905762365460) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 30239724216359) (lf 954870335466537012) (lf 30239724216359) (lf 30239724216359)) (node (lf 17181450430) (lf 864790088797028380) (lf 17181450430) (lf 17181450430)) (node (lf 1990891) (lf 93464058855466) (lf 1990891) (lf 1990891)) (node (lf 14093884496544365527102) (lf 1153019372147982372) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 1597587) (lf 1157564759124410560) (lf 1153014974235623462) (lf 1597587)) (node (lf 31338833174565) (lf 1117024662070427760) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412634141899923931268) (lf 112155286781980) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547845) (lf 129757338239024) (lf 16443547845) (lf 16443547845))) (node (node (lf 11476787339) (lf 3473719) (lf 127550328602672) (lf 11476787339)) (node (lf 34637770743847) (lf 1134986279256850448) (lf 34637770743847) (lf 34637770743847)) (node (lf 130306960629957) (lf 918821190502924318) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584194637) (lf 882780298319101960) (lf 7584194637) (lf 7584194637))) (node (node (lf 114358941237388) (lf 3260771) (lf 114358941237388) (lf 114358941237388)) (node (lf 64325255864357) (lf 1135006070465789976) (lf 64325255864357) (lf 64325255864357)) (node (lf 1744981) (lf 1080963973644025910) (lf 1744981) (lf 1744981)) (node (lf 132507057856721) (lf 1062926485121531916) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 105014032031895) (lf 112163272884248) (lf 105014032031895) (lf 105014032031895)) (node (lf 1573044) (lf 1144046255204073496) (lf 1573044) (lf 1573044)) (node (lf 1810635) (lf 1004396184787566604) (lf 1810635) (lf 1810635)) (node (lf 13872496543863466033208) (lf 936830091722686484) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 10000375941) (lf 3211529) (lf 1098969576328593446) (lf 10000375941)) (node (lf 57728186064937) (lf 1116971880478343184) (lf 57728186064937) (lf 57728186064937)) (node (lf 57729796874311) (lf 1144019866924613660) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528037642343) (lf 134154579509304) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 918813498284261508) (lf 3408193) (lf 1099009158747635760) (lf 918813498284261508)) (node (lf 131404458746027) (lf 136347495137304) (lf 131404458746027) (lf 131404458746027)) (node (lf 100949364644900102929432590) (lf 9150666011339979096094) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1957999) (lf 8781505937789120135176) (lf 1957999) (lf 1957999))) (node (node (lf 46731190509573) (lf 3195253) (lf 46731190509573) (lf 46731190509573)) (node (lf 1098977826827436180) (lf 113254932627480) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 680007) (lf 139646433230906) (lf 680007) (lf 680007)) (node (lf 68727597867093) (lf 8707800028486463782924) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 6509813777) (lf 13086703644) (lf 6509813777) (lf 6509813777)) (node (lf 34638576082975) (lf 1116979577059786780) (lf 34638576082975) (lf 34638576082975)) (node (lf 6510321693) (lf 116008409235476) (lf 6510321693) (lf 6510321693)) (node (lf 8523833403) (lf 747687701318516772) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 13356032135) (lf 3359007) (lf 1153019372550635562) (lf 13356032135)) (node (lf 7181131819) (lf 1116971880478375952) (lf 7181131819) (lf 7181131819)) (node (lf 128107132035209) (lf 954876376337989660) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835915945) (lf 7674485120582419595272) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 113810124972175) (lf 3375437) (lf 1153055656971763762) (lf 113810124972175)) (node (lf 62125695688745) (lf 1134993975837704216) (lf 62125695688745) (lf 62125695688745)) (node (lf 44535523123217) (lf 9150404811357684154414) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507191861423) (lf 666609714423037964) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 3691192343) (lf 3441021) (lf 3691192343) (lf 3691192343)) (node (lf 1107986125593821334) (lf 918844280247222296) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1826967) (lf 1117004865827766348) (lf 1826967) (lf 1826967)) (node (lf 139104933028053) (lf 140747018207246) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1351717) (lf 139651063988252) (lf 1351717) (lf 1351717)) (node (lf 140200551833759) (lf 864786790262095900) (lf 140200551833759) (lf 140200551833759)) (node (lf 1826975) (lf 1044957720103157796) (lf 1826975) (lf 1826975)) (node (lf 16980599029) (lf 90163711967268) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 92918464454789) (lf 3506477) (lf 8781713122063677227050) (lf 92918464454789)) (node (lf 7315169293) (lf 810727104206766096) (lf 7315169293) (lf 7315169293)) (node (lf 1679437) (lf 1144046255204073500) (lf 1679437) (lf 1679437)) (node (lf 7315742763) (lf 6567788562548890320904) (lf 7315742763) (lf 7315742763))) (node (node (lf 1140957193) (lf 3424599) (lf 1153052359242137662) (lf 1140957193)) (node (lf 100617462112403) (lf 954858784151683096) (lf 100617462112403) (lf 100617462112403)) (node (lf 132505178595529) (lf 7822338320538517733428) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856716849) (lf 8707610877302113878028) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 84628054252196339615170568) (lf 878307490117713936) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 66524279119897) (lf 113256140750872) (lf 66524279119897) (lf 66524279119897)) (node (lf 14564368585) (lf 1135039055815114848) (lf 14564368585) (lf 14564368585)) (node (lf 8523817079) (lf 7010528441314304147476) (lf 8523817079) (lf 8523817079))) (node (node (lf 88859811120685952419553314) (lf 107214597996598) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1630403) (lf 1080962874132037660) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 950367284923760682) (lf 1876069) (lf 1876069)) (node (lf 9445881521099734106334) (lf 1062939679261130788) (lf 9445881521099734106334) (lf 9445881521099734106334)))))) (node (node (node (node (node (lf 155655) (lf 141304359002361) (lf 1153025969217847332) (lf 155655)) (node (lf 100616656707719) (lf 107215269396544) (lf 100616656707719) (lf 100616656707719)) (node (lf 97926681115941660810297348) (lf 900819985864507420) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693605) (lf 1071979318270083114) (lf 7315693605) (lf 7315693605))) (node (node (lf 900799099506311300) (lf 3211569) (lf 1153055656434892842) (lf 900799099506311300)) (node (lf 1351139265060569100) (lf 864770297587777552) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 100344827939109294114947140) (lf 756691605259616286) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726059) (lf 8560036922513145774088) (lf 15906726059) (lf 15906726059))) (node (node (lf 44533509398541) (lf 3440987) (lf 1153055660864077932) (lf 44533509398541)) (node (lf 1089971177462849682) (lf 1144009971319816216) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 132505178579089) (lf 1135006070466150452) (lf 132505178579089) (lf 132505178579089)) (node (lf 13577312605488510992464) (lf 7010528436916257636364) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3959644179) (lf 13086457880) (lf 3959644179) (lf 3959644179)) (node (lf 94298575369917379513745432) (lf 116554675683352) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 761931) (lf 1004392885984198664) (lf 761931) (lf 761931)) (node (lf 16712130791) (lf 81367618945044) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 2483101701) (lf 3187075) (lf 1044926379994775590) (lf 2483101701)) (node (lf 57727649128487) (lf 783705503086870544) (lf 57727649128487) (lf 57727649128487)) (node (lf 6912811079) (lf 136347495383068) (lf 6912811079) (lf 6912811079)) (node (lf 7047274535) (lf 17181696048) (lf 7047274535) (lf 7047274535))) (node (node (lf 1155085) (lf 3227961) (lf 1062953972912341040) (lf 1155085)) (node (lf 61026049810447) (lf 95660598853656) (lf 61026049810447) (lf 61026049810447)) (node (lf 8707800064226900869260) (lf 8855301933377975222302) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127639757) (lf 1098953083654111240) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10403094675) (lf 3228009) (lf 10403094675) (lf 10403094675)) (node (lf 11363716797751741415444) (lf 918834384642424856) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 134704738771141) (lf 105559559241786) (lf 134704738771141) (lf 134704738771141)) (node (lf 1153054011731837136) (lf 8707664920497642422284) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 999903581552459918) (lf 13087014936) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1564735) (lf 783713199668314140) (lf 1564735) (lf 1564735)) (node (lf 1728715) (lf 1098994316951322636) (lf 1728715) (lf 1728715)) (node (lf 141303956283625) (lf 9002866873271107174420) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 13221798021) (lf 3195157) (lf 93462246850602) (lf 13221798021)) (node (lf 128104447402149) (lf 783705503086903312) (lf 128104447402149) (lf 128104447402149)) (node (lf 99135754527527676485877828) (lf 1080973869248479260) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66528037642281) (lf 1071984262045827155) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 25840603750411) (lf 3178821) (lf 1062947375842525234) (lf 25840603750411)) (node (lf 131404458745999) (lf 810734797835190296) (lf 131404458745999) (lf 131404458745999)) (node (lf 8191291231262545068174) (lf 7822239234749645635624) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826438291535) (lf 8781587002582412951560) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 83418980840616371656237060) (lf 3375481) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 34638441930791) (lf 138546787074072) (lf 34638441930791) (lf 34638441930791)) (node (lf 103367511432038938879508502) (lf 927847082797678656) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 68727329300565) (lf 1153055654421626892) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 4362313745) (lf 112163272884252) (lf 4362313745) (lf 4362313745)) (node (lf 69823216672799) (lf 92362869375004) (lf 69823216672799) (lf 69823216672799)) (node (lf 6241755165) (lf 950350791846445092) (lf 6241755165) (lf 6241755165)) (node (lf 16980599019) (lf 8781397866791225835556) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 22541666230281) (lf 3195173) (lf 1071950177184972842) (lf 22541666230281)) (node (lf 15704875146) (lf 711647909854298128) (lf 15704875146) (lf 15704875146)) (node (lf 8560262142083443769480) (lf 116554675683356) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136905372803273) (lf 666607515399782408) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 113811198828687) (lf 3440975) (lf 1098992666072973368) (lf 113811198828687)) (node (lf 4362477585) (lf 900812289282998296) (lf 4362477585) (lf 4362477585)) (node (lf 62127843418185) (lf 9150503890549486485550) (lf 62127843418185) (lf 62127843418185)) (node (lf 9372026984762366017710) (lf 6272631652368769122316) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 12282159251) (lf 3383707) (lf 12282159251) (lf 12282159251)) (node (lf 31339772813337) (lf 1117002666804314136) (lf 31339772813337) (lf 31339772813337)) (node (lf 1777753) (lf 8855392031758801862734) (lf 1777753) (lf 1777753)) (node (lf 139104664461525) (lf 738671705970737172) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 125906229436549) (lf 900827139132686376) (lf 125906229436549) (lf 125906229436549)) (node (lf 1144019871287591070) (lf 95663954444316) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1892581) (lf 950352991003951142) (lf 1892581) (lf 1892581)) (node (lf 16980549869) (lf 1062939679261065252) (lf 16980549869) (lf 16980549869))))) (node (node (node (node (lf 1204357) (lf 141304358969537) (lf 1153052357497307172) (lf 1204357)) (node (lf 819750800968704134) (lf 116561319559252) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 125908377215173) (lf 100062001020956) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906709733) (lf 122607492284464) (lf 15906709733) (lf 15906709733))) (node (node (lf 1138699) (lf 3326259) (lf 1062947375842476080) (lf 1138699)) (node (lf 26941189349391) (lf 864770299735310352) (lf 26941189349391) (lf 26941189349391)) (node (lf 130306155323595) (lf 8855247890182446678046) (lf 130306155323595) (lf 130306155323595)) (node (lf 16846250155) (lf 7010528434717234380808) (lf 16846250155) (lf 16846250155))) (node (node (lf 79724190736521) (lf 3408225) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339638579237) (lf 900818886352863256) (lf 31339638579237) (lf 31339638579237)) (node (lf 1080978823360086160) (lf 1135007169977466934) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 13577312605488242360368) (lf 9002776796880513089548) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 86871821664394) (lf 107213658325016) (lf 86871821664394) (lf 86871821664394)) (node (lf 67623924949035) (lf 1144030862041055256) (lf 67623924949035) (lf 67623924949035)) (node (lf 1007699) (lf 950373879711924232) (lf 1007699) (lf 1007699)) (node (lf 17114783975) (lf 1071938082557001748) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 2483200005) (lf 3285391) (lf 140748628820006) (lf 2483200005)) (node (lf 31339370061861) (lf 864770297587499024) (lf 31339370061861) (lf 31339370061861)) (node (lf 13893181639) (lf 918839882200645660) (lf 13893181639) (lf 13893181639)) (node (lf 15638257831) (lf 1098994319501459506) (lf 15638257831) (lf 15638257831))) (node (node (lf 1946263557) (lf 3440955) (lf 1044942872669356080) (lf 1946263557)) (node (lf 91277957880799342247591950) (lf 105557411463192) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 44535523139655) (lf 9371864810638310735902) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104127590605) (lf 882780298319167496) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1220629) (lf 3244397) (lf 1220629) (lf 1220629)) (node (lf 99517816152213) (lf 1080963973643681816) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834406036) (lf 112156629106746) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443662515) (lf 882782497342423052) (lf 16443662515) (lf 16443662515))) (node (node (lf 2080612369) (lf 139651063988248) (lf 2080612369) (lf 2080612369)) (node (lf 35738356211759) (lf 864777994168942620) (lf 35738356211759) (lf 35738356211759)) (node (lf 1663131) (lf 1004392886386851854) (lf 1663131) (lf 1663131)) (node (lf 1153058410315284696) (lf 8707908119275567382548) (lf 1153058410315284696) (lf 1153058410315284696)))) (node (node (node (lf 4764803079) (lf 3424537) (lf 1071950177184907306) (lf 4764803079)) (node (lf 127554691580068) (lf 864770297587531792) (lf 127554691580068) (lf 127554691580068)) (node (lf 128106595147973) (lf 927853678659469340) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807456308923179341512744) (lf 6051162634893771505672) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 87420906365067) (lf 3375433) (lf 1153025970157371442) (lf 87420906365067)) (node (lf 1071961176664260750) (lf 900806791724777496) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1712209) (lf 954855486422417448) (lf 1712209) (lf 1712209)) (node (lf 132507192090831) (lf 1153055654153191432) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 116558232961156) (lf 3473785) (lf 116558232961156) (lf 116558232961156)) (node (lf 93696104730989123407757334) (lf 927847081589604376) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2023641) (lf 1135012667535917120) (lf 2023641) (lf 2023641)) (node (lf 112434676543674628493180980) (lf 738668407972724750) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 6509764625) (lf 6442999836) (lf 6509764625) (lf 6509764625)) (node (lf 106115691372703) (lf 1080956277062172700) (lf 106115691372703) (lf 106115691372703)) (node (lf 16980353229) (lf 116009482977316) (lf 16980353229) (lf 16980353229)) (node (lf 14020088513050675347548) (lf 765702100364902436) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 79790579942186610048679940) (lf 3326245) (lf 8781505956480817807402) (lf 79790579942186610048679940)) (node (lf 7315267627) (lf 756683906128085008) (lf 7315267627) (lf 7315267627)) (node (lf 99740291179273090748661770) (lf 1144030862041055260) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9150666052579048063176) (lf 6125057697579801018376) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7600842271574581174406) (lf 3391829) (lf 1099008059235991608) (lf 7600842271574581174406)) (node (lf 62125695639569) (lf 810743593928343576) (lf 62125695639569) (lf 62125695639569)) (node (lf 62127843418129) (lf 1116988373153349678) (lf 62127843418129) (lf 62127843418129)) (node (lf 9372022478413690945710) (lf 7674584201973245181964) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 819742003734659206) (lf 3506559) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 66524816023607) (lf 954875276826345496) (lf 66524816023607) (lf 66524816023607)) (node (lf 5973385241) (lf 1144027563506270286) (lf 5973385241) (lf 5973385241)) (node (lf 9298276040563618513108) (lf 9002749779680795328532) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1026919682362613892) (lf 95663954616366) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 4362543153) (lf 1144009971319816220) (lf 4362543153) (lf 4362543153)) (node (lf 1925351) (lf 116009885630506) (lf 1925351) (lf 1925351)) (node (lf 2089087) (lf 801730897383931940) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1597575) (lf 141304224686273) (lf 7010528451209908797478) (lf 1597575)) (node (lf 1035927981531652230) (lf 136352529055840) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 125908377182341) (lf 1144014369366392860) (lf 125908377182341) (lf 125908377182341)) (node (lf 16443613413) (lf 122608297689136) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476770955) (lf 3359031) (lf 104457765847088) (lf 11476770955)) (node (lf 61026184060967) (lf 954842292282884112) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912724033677) (lf 7600878300367170224158) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389501035) (lf 801715503818473480) (lf 8389501035) (lf 8389501035))) (node (node (lf 79724123619464) (lf 3514795) (lf 79724123619464) (lf 79724123619464)) (node (lf 64324987412517) (lf 98962489376792) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728707) (lf 918834385984782390) (lf 1728707) (lf 1728707)) (node (lf 132507192107217) (lf 855760899175481356) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 4228112399) (lf 13086703640) (lf 4228112399) (lf 4228112399)) (node (lf 11585104751532957843482) (lf 139646433230872) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 104576584825608356753915930) (lf 950349690724188172) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 66528306077753) (lf 8707664924895688933396) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 10000343173) (lf 3350935) (lf 936839987327336486) (lf 10000343173)) (node (lf 57728185999397) (lf 954842291477086224) (lf 57728185999397) (lf 57728185999397)) (node (lf 13893165191) (lf 1080969471201902620) (lf 13893165191) (lf 13893165191)) (node (lf 15503777959) (lf 127558314950712) (lf 15503777959) (lf 15503777959))) (node (node (lf 112709673787531) (lf 3162431) (lf 1071986461069115440) (lf 112709673787531)) (node (lf 96218744414351) (lf 116553869918232) (lf 96218744414351) (lf 96218744414351)) (node (lf 100949364644900102929465414) (lf 1116979577060327454) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1135039063399416012) (lf 1098953083654176776) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 46730922074117) (lf 3457393) (lf 46730922074117) (lf 46730922074117)) (node (lf 16443154597) (lf 105557411708952) (lf 16443154597) (lf 16443154597)) (node (lf 729159) (lf 131948912312378) (lf 729159) (lf 729159)) (node (lf 68727597867123) (lf 1098955282677432332) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 4362330137) (lf 107213658325020) (lf 4362330137) (lf 4362330137)) (node (lf 34638576148527) (lf 954849988058529820) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510321749) (lf 1071979316391034894) (lf 6510321749) (lf 6510321749)) (node (lf 2056315) (lf 1153051256911921172) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11208351879) (lf 3473693) (lf 8707664936990316838954) (lf 11208351879)) (node (lf 1400875) (lf 954842291477118992) (lf 1400875) (lf 1400875)) (node (lf 128107668906181) (lf 1117004865827602460) (lf 128107668906181) (lf 128107668906181)) (node (lf 136905372803303) (lf 7674476113383164837896) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 96216999387271) (lf 3490121) (lf 9003074055346641010738) (lf 96216999387271)) (node (lf 3288719377) (lf 86867861291032) (lf 3288719377) (lf 3288719377)) (node (lf 44535523155985) (lf 9150666016837537234984) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507192058031) (lf 6272559594774731063308) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 116560313360516) (lf 3375485) (lf 116560313360516) (lf 116560313360516)) (node (lf 855784546461073558) (lf 1116998268757737496) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1728663) (lf 8855392028460266979400) (lf 1728663) (lf 1728663)) (node (lf 139104664576213) (lf 765690005200125966) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 303139) (lf 131954482479132) (lf 303139) (lf 303139)) (node (lf 140200686117023) (lf 810743593928343580) (lf 140200686117023) (lf 140200686117023)) (node (lf 778271) (lf 116009483042852) (lf 778271) (lf 778271)) (node (lf 14020088513050675347548) (lf 9002776810074652622884) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 79791760605869320014209028) (lf 3375405) (lf 1153029268155433002) (lf 79791760605869320014209028)) (node (lf 3288637453) (lf 9371702673355143708688) (lf 3288637453) (lf 3288637453)) (node (lf 15772278987) (lf 139646433230876) (lf 15772278987) (lf 15772278987)) (node (lf 9150666052579047833768) (lf 1153011673687425032) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 44531361898509) (lf 3539285) (lf 9003074061943710777406) (lf 44531361898509)) (node (lf 32439284424723) (lf 900815587817930776) (lf 32439284424723) (lf 32439284424723)) (node (lf 114912858317001) (lf 9371765743541136310324) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856946225) (lf 1153011673955860492) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 3825410069) (lf 878288798419763216) (lf 3825410069) (lf 3825410069)) (node (lf 66524816023605) (lf 1135019264605519896) (lf 66524816023605) (lf 66524816023605)) (node (lf 8120901705) (lf 1144030862041153620) (lf 8120901705) (lf 8120901705)) (node (lf 9298262528114529304756) (lf 765693303735009300) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 30239724199943) (lf 107214464090164) (lf 30239724199943) (lf 30239724199943)) (node (lf 565315) (lf 918833285130780700) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 116009885696042) (lf 1925315) (lf 1925315)) (node (lf 14093884494345342271550) (lf 855774093315080228) (lf 14093884494345342271550) (lf 14093884494345342271550))))) (node (node (node (node (lf 873778601320824964) (lf 1157564759124345024) (lf 801731996492890150) (lf 873778601320824964)) (node (lf 22542605918217) (lf 1135043458626453624) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670170696942895236) (lf 113254932627484) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547813) (lf 130856849883184) (lf 16443547813) (lf 16443547813))) (node (node (lf 13624270987) (lf 3506487) (lf 129749620293680) (lf 13624270987)) (node (lf 25841409253391) (lf 1143993478645809168) (lf 25841409253391) (lf 25841409253391)) (node (lf 130305886822541) (lf 86867861520414) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389501005) (lf 936823494652854280) (lf 8389501005) (lf 8389501005))) (node (node (lf 114358941237384) (lf 3309923) (lf 114358941237384) (lf 114358941237384)) (node (lf 64325255864341) (lf 1144013269854748696) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135043605) (lf 1116992771199860790) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419347153) (lf 1071933684510490636) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 105014032031887) (lf 113262784528408) (lf 105014032031887) (lf 105014032031887)) (node (lf 16913006772) (lf 1135043453861691416) (lf 16913006772) (lf 16913006772)) (node (lf 2056413) (lf 122604942131212) (lf 2056413) (lf 2056413)) (node (lf 113643491687329514818043960) (lf 1062930883168108564) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 11074117765) (lf 3293449) (lf 140748628885542) (lf 11074117765)) (node (lf 57727649128457) (lf 1134986279256260624) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729796874309) (lf 918844280247222300) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500755017) (lf 134155384815672) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 112159850864778) (lf 3440961) (lf 140753461166128) (lf 112159850864778)) (node (lf 131403384971407) (lf 138546786828312) (lf 131403384971407) (lf 131403384971407)) (node (lf 131405666967695) (lf 6715398561528040243240) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826572574799) (lf 7674728314962298044424) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 46732801187861) (lf 3228021) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499191) (lf 116553870163992) (lf 1499191) (lf 1499191)) (node (lf 778311) (lf 1117024657037197370) (lf 778311) (lf 778311)) (node (lf 68727597867061) (lf 8781713105571002810380) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 6510092319) (lf 105557411520540) (lf 6510092319) (lf 6510092319)) (node (lf 69823216705583) (lf 1134993975837704220) (lf 69823216705583) (lf 69823216705583)) (node (lf 6241820749) (lf 122605479002132) (lf 6241820749) (lf 6241820749)) (node (lf 8255332411) (lf 747687701855387684) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 7305658333200028598407) (lf 3440927) (lf 855777391849963562) (lf 7305658333200028598407)) (node (lf 32438747488267) (lf 1134986279256293392) (lf 32438747488267) (lf 32438747488267)) (node (lf 8560262142083443769540) (lf 113256140750876) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136905372803301) (lf 1152999579059339272) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 113811198713999) (lf 3391821) (lf 1044939574134423608) (lf 113811198713999)) (node (lf 62126769446959) (lf 1144001175226662936) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192783) (lf 95663954542638) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203773485231) (lf 8707529812508821061644) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3691175955) (lf 3473789) (lf 3691175955) (lf 3691175955)) (node (lf 1107989974220062870) (lf 927851479636181016) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2023623) (lf 1135019264605683788) (lf 2023623) (lf 2023623)) (node (lf 139104933028021) (lf 8781451897892126474254) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 3557105701) (lf 878297595452440606) (lf 3557105701) (lf 3557105701)) (node (lf 140200551768223) (lf 900815587817930780) (lf 140200551768223) (lf 140200551768223)) (node (lf 12986944728738600517712) (lf 1062965521542905892) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 16980599021) (lf 855774093315014692) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 110510650499205) (lf 3359023) (lf 9003074050948594499626) (lf 110510650499205)) (node (lf 1351106279309082636) (lf 8855247882485865283600) (lf 1351106279309082636) (lf 1351106279309082636)) (node (lf 42336231399437) (lf 1135043453861691420) (lf 42336231399437) (lf 42336231399437)) (node (lf 7181262891) (lf 747672308692598792) (lf 7181262891) (lf 7181262891))) (node (node (lf 26939175837705) (lf 3473751) (lf 1153052360450097232) (lf 26939175837705)) (node (lf 133602945179827) (lf 95663954444312) (lf 133602945179827) (lf 133602945179827)) (node (lf 114912858284177) (lf 954862083492184116) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129722695761) (lf 1153012773467504652) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1269787) (lf 107212048171024) (lf 1269787) (lf 1269787)) (node (lf 35737953443865) (lf 1080977167783411736) (lf 35737953443865) (lf 35737953443865)) (node (lf 16711885013) (lf 1144046255204073568) (lf 16711885013) (lf 16711885013)) (node (lf 8121147447) (lf 8707628896098669903892) (lf 8121147447) (lf 8121147447))) (node (node (lf 88859811084653856798556166) (lf 107214598307894) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663171) (lf 1116991671687872540) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 950373881993625642) (lf 7852597349) (lf 7852597349)) (node (lf 9445881521099733975230) (lf 1071946878650089508) (lf 9445881521099733975230) (lf 9445881521099733975230)))))))
set_option maxRecDepth 524288 in
private def p33003 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3aee48a891712a13ac64b388ba9d571ee43e94e9f8f0a3a463b28e858afe1eba734c18d034939762e5840b0a59395e15c86ec8c6f18dc31a85649b231a343734d8f8f221ffa3d6c6370f592ea62fa812b061124fe02a8212927b00f4060492f807a443405d492d8c1e19c2495c60f0d69249e2c087ae924b1f9c30b86b8919702842d940c3865a1a8205fc0bf001a030a452c6330d1a453410b488d83922aba444ca25110b2bac0e48aa4909329140e28a72908f18b4373433382520ccc8a0484590ce255445248438b0219b43d8482f9216232a250c0c10927124c25085b2874b1f9c1d2482d97522aa40dc8bfa905704a4414c03d0299209e219801e880f0fdc28f8406904b15f42b247b5808a14a40aa47ad80ba08523a5c72f06090b0e16182168d431eb42a787b48ca717d418446258bea1b9a210c8250011050e346826281eb17bc10b408f90520022001ce9f0006186c762826f1d2217a413d8e570057025c1334005812e2132001ce9f016a39a40478003000a0084015803103e2395c75f81431d8a09bc07a8e908287127c32940f5866e3b241948eab0e5a3ac48ad821921e63a7c04b80bb018203cc23e849f1d8a099c33d868d1d8e443c1308289084218941788885104e223417d834106863aec15a8e84811f02d47348e9f011e3b1413d826f1cae3a4401f809703e202ec06080f308fa0ca47558123066e3b2439681db1d8a1814758809722b608648798e9f01ea099c33d868d1d8e443c1308289084218941788885110e2224413882b105a2234496892705f61a841a1873d0285189639681db0c0a0fac1d087cd0d421d2c495836f22f5108619b8ec906523aac39681db1d62456c10c90f31d3e24ec49e882710562234443892505f60bc41a1836f0287189474240f588fa1cb47628605012e456c10c90f31d3e099c33d868d221e098414480f505e20fac1d087cd0e9e1a8449f8945125d03d6091872d03b62214443882710562234423893d0285023e05a8e6921e6023c72b803f03e20cdc1948ec91d563ac4210865308fa127c75f8609105e03d2329c0b51cd200fc0f883371d9210846c78d910182194c35dc7eb0fbe4432329c3371d920ca4755872d1d62456c10c90f31d3e1aec35c86811d8e194c76182530bfe1e5c3a68625127a255449246538e363b2a248d15f05e1108628e851f1d7e05161fd849f084103d61fb86090a3e1022047c0b51cd23a7c1368e910d0e023c764833722ce099a05ac043066a07c2047c7351d3e09b474886872242456c10c90f31b1e3644097917703e20ca47558eb1024645e475f917d08fa124413387df011e02743598e5d0de203d40c880b5028a210c8a9882b087619ac4928ec30f2e194a0a2c145016a21244a28844a2fb0fec21086b922aa173424ec57d0a5d124624e84910b6545ee413888d05f545e6091872d07ee182428f882f081211f405986b90f9a20ca8bbce9f04da45b4748515b9d3e45dc0f6800d007e395c136827b22b63a428bbd1491d7e0fdc8798e9f0bfa186c30f8ec51d9209ec1378e571d2200fc8b58097066a0ca47348eab1d62030428f803108fa20bc204517592a622324a1c7fb07c520ce3a781451066250a8b9c3fb084145c602e8564a2df18b433948c9919225064988940a2db0034133482f82461cb40ed88c71192209c417888d109625040a1c2fb0e9a0dd40a1516b807e07a28acc05704252486107821100264562438c95310e120de2f28837124145a601f81f0a2cf3a7c006809703e2395c30d827b1d8943ce8798eab1d620c3418883131cd23b24318c0430987187c0f8405987fa01642618631087145962f583088d071a0c34285b2a1e743cc734830d22c704a48b0c0430299457e4388953110945760b6835ea1e70c34879515b909a3b128acc5ef04c9455e1948e92a2ab0fec02386210839454e28e851f1d7e45461fd80470c42107a426c68704cd20ce419884ca29f172c251514d80260992256c55106bd129e256859d094d452e23a84a8a293011c31081eca28f00fc05d4869928a21a28a2c6910146099a8a1c12922831cbc18450f39d620c4418f8eab1d923af630f872f06123a6e00781f0923720b448d85e49d270c0c182800f0bd607c2312c247066e3b0c76486fb0bfe189432646b78d6e17a435d485d92ce2172077c6190fd903b6076801301dd3a061b98385164539e6881879721e50a7614e8e791d360a947524e7985220a3475e429d9d163a4c14c8e8e85170a2c73c8e8b05263a3a145c28b1d020a3473d428b853a0a2c74d513f8bf61b5435a513d8d0e09a246ac94b129a22fa33cc93911a919de33c85e70ced115e2ec912e889f115c2278564a27744dc3725139a23e06ac234c18d003d118e234854d08c544de34586890b6544d6487865592b623ba329c6550bc2194a899c18d014923ae4ad890e891311b42444839907223aa898c5d9085e11c427b84c6a25f10bc265512d88e2128a895c731061144a673d8e9904563a82376c68d04d11bae37685ef0dd5449e3c883e6a24b218448b896ea247060c1ca51218142099a88fc165031606aa88ec6110cdd1abe35386af0bf5446e1b183a922330bd41a6511785ea0c9288ac3f709e213ac20251138af60dd43ce5111834a062c0a6510f9d8e3b1437b8e9ea21b025404c85b2a21717a4884c04303e1) (ReplayFast.packedGroup 6 0x17442ef47f38baa1fca0ccc5d703311fd62ea87f48fe317543f844bd8baa1fe225dc5d3097912de2e984b683c3174c25d41d783ae078245ac8c51169240648b890091b7245c46d4859922e216246bc91711ad229e4a288a6811f2554047486792aa219a470c93911c121ee49c887a90eb24e443a462b929a18aa47dc94d11f523fe4a6894a91fb256c47e48df92b6237a449c95b112521e64ad88789173259c47f48ab92ce22aa43fc96710fd20d645c8834920f22e449448cd9172233241fc90b107d22a649888a8909724c4425490592a62412210c953084122de4a988b68c57248c31545e5923a1792482c9190bc9240e48f85e48b2f241c2cb49019212165a47fc9030b2d23f648285968a8f23fc2a348fb91fa151a46dc9010a8d236647d854688df2364237483591b611ba004c8350011497e313820183b208028dec5d12379497613185f504c2496e00c83089cbb15f42e58e5c8fef17543fb51138efe444a207c5cd081d3b0e2ed8ec29cd317747344ebd86623af220cc3fb0831107e1fd841e8e671464399412d8a3604b2299c5150a6514b628a852c8a631454298447b87fe11ea20dc3fb083510761fd841c898f1764263443987fa10e2264c5d9099113162ec84c48997176426544cd8bb21332402c5db10091ff62ed87fc9003176c40041a98bba06a20d1c5dd034506962ee81a48fff176c3ff48038bb6200a894c7c32251471e1e891c6a3431e2c8d0511f8bba447a8fcc7af0d4247e43c191b4a4b31f2c3e486d31d7e462c35041ab8bba06aa92bc4310ac9495621784ff08cd494e2c0881324a3199c3d541a78bba069a927d1d10f3949361ee917ca49705741a7440f8a2a1d9c2074ec38f1e3b0a3abc7670eae4612924c6a32399491e2ec842f0ac945ee2ee917aa1e71d24879524592c2238e48b88e2a1e7144c2e490f2a48723d44b050f38fa604fc87952418f5e1ecc3aa8ebea47f2344223479fa3be1e7a91ec0cf01aa007a8f0c57b0b92478291bc573246d48ee1b9877f0f3948e63be87b90b921cfc91bc9590fa548d64a48798a4671364907523191aa0fc2917c4f10e1d48b675883f0a4571f1c3e285faa45313ec25148d3929a234a913c6a9244d216e462885aa44f1a8c2fd52018f860f7c90052258eb21da48c252238f42251c4b2c9670baa25943f952218ebe1eba762c7bd0baa0eec3c087f2915b3b14456521f8f7a0eec8e0521d8ebe1a828c9c707096e1a548c9521b8bb61b643fe88010abe1e441f080df2371467e2ee842f09fe467a90cc373242f1dfc3d04d8f8bba0f746c752158bba1b6406e87fd0abe46e2897c5dd225d484e05c801ea25f039c89745238a26148a908c46d0915483e212844aa41b04bc297c57f0a5d482e40392098f0a1eba418c009121620c28d4c42f2351214633c885091eb245c47a48e592ce2392902d2050e1d481e1e291f4a40b459c49952018bb64802297c5150a5d480e29d8539069d4666289856d027e1d142e185249cbb14548cc44dd8a2a3972035c64b0aee01ac21284dd0895480640486db100124de49c8936a3ff15442b187aea3fb173c35687eca3f716cc3f691b30d5a11ea8fcc7870cae1eaa295c5cf0fd9103e207852aa3ef025c78a51298bb6201c3c287fe893b14542e6876b093914be3ae852e8483409c1209128a3eb07d41a751f392da220649c888092b31e741acc35912b147c68ef879ca3c3144c09a91e0a3df052c0a4801ea3db15842af835aa3d711c42d951e98eae17ea1acc95b12910d5e1ab856306b1479e42c891712c147963dd873f0fa5471e3c885db1016471a8f1c51323c31cf429240ed897e03b28bec5a10b3245f28efc65512913b263be8ec8a3bb0d348edc39523b322648ebc95b1159475628984030a410f1e3dc83c6912f259c44b51d38dbe47328e8d167128d473e21288f992ce23e42a351cd8f161e3c2fd48c3918a230a8e5c96d11d324e447451c98d5a141c25451c78f861ffa88cc77f06d244628e2c5c923871cf43e951c185ea448a8dfc5770c8a1e828c1c5d50792460a8dec57109e2177a8ddc0dd226146e628084caa36f1e243d751b58cbe17ec8d9c6a30f8e1fb28d8c61503d546be2ee83cf22fe39a40c5801e8a5f173429751ad81be44c244dc94d1135213e4a6884ea3571e1c3c185fa9d633ac44b251a98db213128d3c5db07ae1ffc2d881a4a34b1f2c3e485faa34700f40a680190181468628c87c90e65467e06e84c6a33b14542e5852ea33714542975199881614aa8cbc4fb08e212928cac60f0d65464e23584aaa32314542954915922e2452495c6810e2624aa8c7c129060502362ed83df0db6200a045c08b0016023275fc65f1d7d463636f86e10bf5462e3aa87630bf5461e40687850bb61d443ad87c3230d46263dd87d2a30f1ff48c2c6cd0da617ea8c1c6c10fe946061b3834ca2ff17741e7917d82d606928bdc18d019e068a450c8c5114145e62c086670f6545de486916792ce25928afc6670e55456e2ea878107621fca1e3c5d50f020f1c3f951538f020ec4764514d885e119a887c95b12b143ce4ae8ecb0a4923c647887d3129a2572477c44d11a323bc4ad88d09d9725344784ec98baa1ee475587f31d8f2564762c95b12d13b0e31687fc91d723ac4ac4ebf8f0a176c32b85fb0f961b343fe4861922e218242ac95b10a9)) (q (ReplayFast.packedGroup 6 0x28a293bc4030b6e122446f9276a78b16b425153c38aa2158423253c1886e03642634fd184f23f429dfc1bd14414ef62fa8774a703020c9c0535b9d8a22849ad53bb831605940d2412d831604b29dcc79d06b21f629dbc1ad17254ed60e08a9aa7672e4c0e48a3ca76309dc13e8f8ca75f2ccc17a8b46a513142494453ada43e22b476253aba7424e7467553a9831616ca9d3c46d03c14e960e081c515014e8e0e28b2aa74307040e28a96a4eb05a493a539f81b6069a9cec3d301b606a29cdc54f0aa2469a4a8c9510f414e662d0859f07ae4b0c9cbc3d70ffd473e2e991cea72b1b6c391444b8ba61094225479f8ada1e7c29253938f761a643ea539181ce069a9c7c5f50d694e3623d85b2a71716ec9a85389920225829c3c3b7112b096483942bf84c2099c15f87cb10090c96292889506494e1615f8260a7071a7c3ea53818cd614242314d258efe1df469253518e7e4d429bfc73f0e7a33fa22dc57308b54df606f811ea6f71e04598526f884a49ba9bcc7f726ef45dc2ef445b8ada15ec5c3445188b611442b248ef8b6e1492273c4e711dd4dd69b993710ae615ec2bb8b62a6e715a42b7856b16c54dc65c585751ae5477e8ef8524a6df237c245496592ca177a9b6c61b03e14dae06e81a2a6d317742ed83e8a6cf100c2915365a4863aaa927c7b9249e1fca9b1c9150bbd4d863ce935f9d76177a9aec77d0efe2cd2450c8a112e1225647a8894a6b70eec88c53598e8a1cfc5c653578aa206929aad11323a347447625353a2ce3b129a8c95923c947660ae82f507761e0490f91d906994d3e36d8802a25b1ab4896534d8f720f0491b8ec70fe54d2e36d8800a6931e24996496592ca24329a3c6570d41055e2e786ad094505460ab800f02a14d1696884baa6871604333845ea4b31e143ff925910054d06317821691e715ac479533f8d821fda99ec08104a9246e48d846ea677039c26653398f7243ca99bc7bd077e1fca99ac6dd266713e4264533187fe16ca3bcc8e50ef14cbe20084a4a65b20648bc532b8db21312994c6650d414c9e3a49188a64b0f543718802a6471e24407931307a21ecc3ff88030ec618b48d253218f661f2c3e4862d0c2217ea98fc3bf25614c768d287fca6371df43ce53198406093a98bc6170d0217ea98ac20304a54c4e4079208a623240c4178404a61f0b14374530d870a191c3d1530b8cda1eca984c23121494c1e466886ea60b03140d1443988721592981d1df0f314c0688788d8a5ff1eec45c495191b6254297ec161078e4bee3c088fb12d54be630e841892c70e5445ac8b512c54bde23a84aaa5eb024c05d52f389fe4bc621784c4a5df1abc91587eca5db164c24552498d524922975c46d11714ba635685070e554b9e020841aa43b19a490e52e58c3a107a971c425235149e62db856909ca100c93c52e181b2007a96fc6690d414b7620f8619095147e640991f881c30384072801ea5b7192c90c512d89f244b24a2c78512894b6640387c325af1e143fe48358f0249c2004c83500114b5633285faa5a718848b952d191d2244a967c4d323514b3602a824ea597100439a9190a54f15f42e686ad0a06137420592a6a5930f740d248ef880616fc4778522a3e347c429252c7808210723e7d2430f9d4b162ea815d0f02236c4b787f0a39712dc8e587f0a587158c0d252c189fa4a4295fc16b0f220f741ad52bd8d2a1c8a95dc79107ba201242bc48b11c2215a95cc7b925571df495552b7802a053295ad22b0b654ace2ba813924c94ac636087f4a55f1ee43f852ad8a8a1e72955c6bf0fe14aa601d8035094d4a9e25184a708ea4a9601e80baa5470f6490a52a18f1a0bfc39946798b261fc2225c5470cf2112a94fc5fb08ee1b3c262529d92d2443c91b529b8f724a663be87f0a52f00640a6444d889a234646885208843108443248399072258294ac7bd25271df43f944c1a26e130423d521786ea485a948c42f098d4a3e21284b8a51b00ec20d528b88021482944c0830cd6048408f846300824a1e04980c092a705b44a9528580820302941c7df0b654a0604185810cda495293fd1cb096d23ce2018523090e23844794eb582ea3ad2932c5b70e8a499293ec4bb23961fd293dc3df225149e6291865524ef243c2ef523f8b7e100c91f8522a4eb059400f52738efa49c63dc87f2a3271604336919308c949be47d896b097949b630e841ca4d71cd434a87d6a4d311c42624779884a12ea3b9c7790bd61dca933c46d097149962ef91350a4904b60b2812ca4c720c448152618f221ffa920c613083948de2e49188a437080c168521584060d7a8aec20722b9481e3468266a3731cf488951b5808e18840f851af8f861ff28d4c46d096d464e2af87b0a27f46448cd814b083944e62c987d4a22f11c426351118d820f143fb4ebf84060d5a247c48f0b653a063dc918283cb07940f1917292cf1e243d8495b806e00ec2964955882646424a9c167003d25362e991929297195c8da4945901a490249cc681227d24c62dd92369253485490d492382d646ba48fc5dd227124762ee911092331e049034917901a3afa485c363222d242627e91a8918b17648dc47f98b923aaa17dc3811d0107ee0ec81fa83b7076c17d41ff83b207fa0fec1d903f910161fb840488130fdc20444b98ba612e2292c5130a49148628985208bbf) (ReplayFast.packedGroup 6 0x43ec1f24d9387de0fb470b8e2707d6176c3f1881d103e0cdc38f8d93018a0474a424daf866e20726d2ce1304f638ea40ec55b0bb6152c3f1881d103e1c6c3d84d9d8c5e08426c9cd931b3a36bc6e8827b04da37847068dcc9b3b09f413b82711c3a36d47068df09b27364c6cf8d9904f209ac6d28d9d1c1b1a1c15d82629b5b389c6d6826d1c1943ee2ad855d04f609f413a8dd11be20ca487d54b58cd2207a738c5771ce152ce30a824b296300e40f6549d84925272a57c86d107e01baa56c1bd186952ae317892ca953303461083bb18dd529e4c389b503722742a52c1c515b936360d98b949b1732e46c3c1ad172924b638d892c994b32946c38dd1046a362a6c3c23b045e361a652ce131bb208c46c64acd959a32924f1ca0713c606cc4e14ddb9c6608bc6ed54a3836e2ee2a50c1ad03662d4a566c1c51599527e6e48e131ba208746f54dc9a93e37241178deca93f088c10d8dd8a93b18bca4dc055042952660dc8abaa92f06e463a549598762d660e28b58a92718cc108549180ae083aa47c1c51589523655381b9174d522e152948b291e5234709548b854a08646e88dd9044608ec6e4948b1b0d523e10c821b045e08c46f6948b1b19523610e823504320a946f5948b1b1536de02a820e9b6736cc6db548b80aa5226317821285fb0bf41ad54858bba06eca4294878396071c535548583761774a41cbb903a6290a0ddc1bb036206fc52c50fb856a0d7285ec1c91949381e02682009bd30d441f24db79c0e0a3c6db4db38bb217741448291052e0a6c6f48db300ae024c078508382f601ba838c7b30f5e195c8c54ddda0e232166428ddd179941c62ee90711749298e8418c871586073c5315083a10606e40de8a24a1072bac0da8a72990b06b464250718bba38de6438e1b838a2b0a642c1b315d52b866428bc3035a2b826eec1b915490d2e3199158854b0a9471b8e1304663762152c2a51c3608dc6e842a5845e08f46ee4299853242ac82882a521790a6614c90fb052241c214cc28d0532420a1a4c34b0a8a0d22987c09d056e0992466c6810c661c5c25f930e883b455420e803b04a921064668840a3b30d9c8ec539f87a64e7a910c8152441520636587f4a8ff109426c84b8a8fb1cbc18341a183420fd2a3dc31b06223f6aa3cd47906360c447f854799ffa0c5486354778afe17343ae9190a8eb1b5421a84c4a8e7172c23884f90d56104c251547181c644ca95ac5cf256951be22c86130076107aa36c57109b2177aa35c5710b76177a98fc7bd263d51a60b583cf03514b4626f86bf28ce1fc429c85410bbe4b4425b546792da25bc4748915096e14dc2ef54658ae213c44b254638076184c22c841ca8c31a1c30d86b4999b191c3228ccca8bf00fc060503383ea0f14819545d838a2b225e0cbc1038a2b7aa2dc1c515b15166a128cb7276e31caa12d425177a071456d545786ce347a739d4571ff63f0c1148e72a8af515c10e82351d0d515e759821f207150a64bc89e9039e263a93bc937122539c627292769cdf39c41198227047e39ba738ce710472088473d4e71a85239c2a2ac0370111514e0e28ae2a8a3002c00a814ea89f15cc2759360a89b006c00880c0a897285c3228a08a893186c0f65447942a282426d8a0ca88b187c0f55443a88602cc0558a88a88729340568c1ca883096480b543f8d1a00aaa1ec27b20d950ee135826f04da3fbc86393d51e4950e684a90a506260c4418790c11f2618c47f640ef8b9a1d9c0779190a86f422484b838d208d509e12c9426a0173f5c805826f1fd550d677a900b04f63faaa19cfed1dee09ec8065431a74a2cb287cd1450d1a42b689085b2a00f07146014f3ba0e642b4135826f04da401c87c93d51e7550be16c9048a6bf4d7c3d0542d89be4d8aa15d3e1024150a61168fbca84f0b4c7e55425836606e455e54238366304aa10c1b31849507e734801e9f9b3f34a0f908f04d63fc2a0fc26f04e63f6aa0ec01902a93f3682b904504f23f32a0dcbd9038a2bc2864d10d27c202ea7f9ca7917ce070457f4f9590160fd27b4cf9521923fcc18f8f68a1930c7418d8f989f2b43247ca83211fdd5066a0c8eeb04d63c4aa0cc27104da3f6aa0bcf03208a09dc7e65415a73a0374374479f8e8a1e7aa09c61b03d5504601e8154a81f171c0598192a81b07144dd537b8fde4d749bd540b968a1cfc5a35409a81213b427a8b72a81328ec2758a32a80f072455454058b9a1aa43b387eca80701f409053fb8ac205940b493fb098d50062dc85dea7ff0f5c91e53fd8b7213ac2ef53fb81c6007a9fcc72b097e1c8a9fbc0430a654d5e2d093570a614fd602180470a594fce10b878f0c66201298ec4f926394dbe9b7890ea7e3163425b53ef835216bc2b084cca7d746449f5919aa7db466c8c8812927d701140a653e98a1e137428653e78ac205a42638479003d4f962d781aa89bb15f426e53e38b4206929f0c03d008214b293fc6cb084a11b493f84bca47b4eec91e53dfa4ea068a9eece8b02ea3dda91ed23d08d34eec0d481a702d211a29edd1cd10054f6606880d7003d4f5e03e8079003d4f5601f936ca7a7024c075531d8db211c439484c50cb219842af931ca7a346948e9c7ff23a620029e7c5eb06094f36041811ea79346f427584f509be2c3c58893c914514f2e26f8964a79346ec58953c78392))) (q (q (ReplayFast.packedGroup 6 0x4b4e02392d2aa9723ec2cb55498106094aaa3c2590d3a3832aa2c1290611550e107821100b618daaa0c69d05d602b478e40a3814609a29c7c5eb271d54f68a285b29d6b01e4103824c9cd739ac75a4cc7aa7a0e141ba8cc6a483114c92051e38ada478aa9fd53f163e0dd467b553f86fa0da459a553d95d20dcc595553b8a9e15441ad52618bd217d43b850ed87a24982735c17702f639aa661ccc3162e0dec57550e9a13e43a437d90ec8c3b18740209172aa7351e47cf8f6d199b0c3c7cb4677999a19dc88055378f22200aa9ac54b0b6554ce10182c8aa63185c30c85329d6b3ad47cf552f9f4605d475c52ff8bae4bfaa96c46d09a61b2ca3387f6aa571a1c131552989a65002a93c0d9023d4b8606992e0aa4b20441fa5523aa460f041e48cdeaa4734f41de8cf299870df41c28cc2aa431404264551f8c764c62a8ec385190d546e36e80df099120962ec842f1049546627284ed14614af631d92bcaa2f0964829551585a6414a966d2cd04a9544e0bb88f0aa1b543c12c950caa230efc4b2550f8f764e0a256c54f09594b369668086aa1b22d41cb550b87824a52a84c69f015a122aa6dc4fd29b5541e1eb950581ba069a53ac37b14e9540e2178df0aa031324266842f0a21491e2be9246a77b17a49de54ff87aa3e52a7ec08103c60932a7dc259072d0d661ac879aa9f31b0c9d352ed8b124bb21b0c30906c153de2bd83830f4153d632c8661234953ce13385e903e153c61fe85170ac953bea4184d3188153b62dc91bca9d726d40df89d083cb079412a548389a2139462f40d78376520a02fc0d70416017a805d00b29d609e4135907ea9d742e41399050a9d33c8428f8ed8a0eb53a413d826d20e953a68588275209519d62f485ef0ce94df6280937ca9cf504c0f5861f0fd9539676f8ed504f23b62a71c5550a3250f6184835ca1cb09b4a1e4433a1ea3e8c28f90e480bf10cc02f44ef89de13ac26a8a94a9c325a48eb8394a9bf144c2df88fca9bb272c00f48d19376007a03bc8d1088d01d603a800100ed1e6e3cd85390f45536e36e92f0a5ff061497f47cf8ada1f3a4f0c9e1003d53663e183df0ffd535e3be87bd0d7e472aa6ac2e907e1534e1d683a9182d53460b583d90351132e06f86e30995533e28493cca99b16bc0d153678b7e4d9aa50c1cd03a229629c9c5c527250afe04e82be89cf15ac273530d8af64c32932c57324c948fe2b5923ea8e306c4a5051118f024442a2fc16503454dc622d9370a42f15ec90b521d90264872237c3f908dd37ae2db8dea872718741c952c98f72456a23cc47928e1242604b945e914b05ac96446318bb6242215cc2b911490cee19d8630881f15f42074a138f7a0eb494949fba37a13c448989370e211e2e3c7878b234a461440048258a2a2092260c4d9084a12da04fc5b3013e13024acc77d12b23aaa4faca1313ea1cf44fd4a138e8a1cfc5095363a6c62582478c5690b821cf44788524a9970e9c1fa54c9901e531e1ea83f4a98b490c3e847cf8e7a1f3aa61cf691f420c3c7b754c18dce1332a5fc77f06d2513e2dc944ea897512c50a4e1f9c3e06e4a5ec1b3130d52ee3348252a97306b44f254b7838225faa4fc011003602ec06081578a0e055aa42c9a7038227429dfc30f270b4d0c8328279208d4d0e1358273213d4c8642d819282af0fec1ff815691c3238448952d58a0243ea8e8c3fb07fe173c35684aaa2ef3c54799826f1e0943ee1ff83fd265539ce1fd83fd268539be2bf852c9c9726640e289c29c8705ac1af4e418b024c2a719c9a71c4f070c4e84e1f934e38760d689d09c2f1a6c12c8e0d85b241326f8c0d308f2131a6f6c80d25ad37ae2b485de8f9f17043e785249bb739bc73943938a52107a1c8c3930b2a0e426e0c65d25a936fe40193210ffd1f661758db48fa31f442c487d89b6b1a6c3864db3813a4e126d7d1771d8932962bd91d1242d2b7e6d98df11c3e0a9c6da481d802602ea0a2c0410c32051236bc6d70da217ea2fec00b001a03c22d1ca2303922a8a2aec1b303724efa1c0c26104c600341c043ed822a02ea1f3c2670bee007a1f2c03d093e51dc0a743b5807e51221c0c5e903d90a962ee85db07d60ed4152838106520cb4195855d07ca0cfc1f383510b32152c8cd85a307da37041f78dbe8b4737641f78dd087db0a241f6830d005e17f40eb886510e220742d181fc903b37b41f78dea8b470a241f581fb0c52014456f83ef04f2168c40e8e3a95bf387c1638db48bfb17f4306860b0c0e390c72580410289168e72083ef1c4d0e0615283b507d60e042aece3307de385a22cc09704c10e062ee855b0bb615741f383e506ba080c6ee42a5876a0fb41f585a50b46156c2ed85dd0b32152c10c8381066a0ce4195803d0e660e8456f83e707ca527c65282a504160834a2a845908ba46440a78019003a24f435784a295bf376c70b438184320fb41f585dd07422b7c6d7838106fe383456d8abd03662e4a706c55b0a961d7c3d8833d1bd3185401f81ec9b5f0b847094adf876a0ca417083eb0bb61774a4f8de91c2d0ed62ed8daf15be06fc1da8b9695bf176c2ee8acb075a2b7a6d7c5db0bba07440db8c9f075a32ea6cfc1c303962b5a6c9c45d01110fb61f68da307de367a1f6c3eb07da384c6d282771c8236bc6ec43ed87d6176c2ee83ef07da385c6c98e1d07ce) (ReplayFast.packedGroup 6 0x58ee1eb8f94ac732434b1bd167263d58d63c08161030a1ef417a91dcac67062c0d1563181ce5342b17d62f1472071c5a9562f8392072c5174f9b9f360c6c18a90ca9f373e8c1878f9a8283048c0a04231843e08c481745118b021442b16c4770999441637d870122094c8699088f6ac57049c0c756298b6e16e42de8c50ac4f1b94167535f8ae64d7aa93c4ff2a4d589612a824f00aa085ab11c87122ea381c2f181da9083180422180751082101267bc77d0efe33dab10c3d72a493aee2b98645237a3aec3cc561f921e587688795f6ac3700e430a81eeac330d0c8eb8390ac2f027413056158a3614540aa52838fd64a0a466c4a50956233438f88051035584e0c2816107720662b08c7c31012363a8f4c5cd280a47a43f655778afa55da347c68f04cd580647291672c01583e36c87c31bd91dc63bb8e6f0ee13fee194865306120064a7941ff80a20a540ff4f6b9fba3fec1138fbe9e6b3dac18c90009da73b4c14d8f34887318dc21c560d8f020d3ab05c68f04c5582636b8722ac0f174c2dc92eaac0b17343e187ec9f733ee487a831b2021580e093814ca67f145428c8776a3eb0ecc99f471b8efe0dcc8fa453d8a06103425184a50e3600d423144b38a7a12cc47e5601897607842a08678abff15840d155fd8dba578a9a7c811269d194e007800d0ca6099aafdc303060a00542f88216a71715cc9c5466382da0d6a32dc6630cb64692afcc81322f157de2dd95dc92ab1d842bf8954a9f31354a7c54a183865282481c3d5120523be2b488eeaabb1424aae53678ad64d9aa2fc18b28bd028e34880a2a3f74cc48fd50c98a2a43224a5c813129550e61869438a4ff134493f53e782ca4f9a92cc80d24b14bf62ea92fc889b15ac226554f8f0a203caa7534f87aa240c36d934f0f961c9c35591cc8e171af4385469388e61a4aafac75d1cb957ce2bf88150eba46daaf8c7210e36129a218c65b0862117aaf7c6bd2bc557b613787d4abd71ee43ea43078a36146418355e98dc6578a9a5c80d241124661b88918920720449a547478afe467239cc7390e8e240aaf3c01700360ff407484c68e871d0c93144cb89fe132aa81c4ff2a0511d634f848a814b11d405253318a2e4cc2999c6d926651c1e3228706abcb16ec75555e381be578627d84710991577e28d8519061557763dd95db8d361f52999c47126650cc6101833106ad47ae2ec91eaaa3f1054296533588e24cd2198c7350662547c3cc55d984b20b6482955d787a20f5457855d588e213dc97855d3857e0b2aae8c79107a2200a995c47109f24caaae7c5012655573621a88c4ab9710bca3851c98b9e4722ae4c6c3129927ee32289faab8f56cc4b45303a6061492ae2cdeb09be30c2ae1c8f710b6503aae0c6bd059954b637180df059d44968928198a3bf16e4a96479b8ae616dc3a291df0f351d5e3e18809280a1d5cadfd1a1230956f63de9222a8ab239c4698448a433191c90c544f8e6a513a912c7c31012568c91287fca8a35144a2a55bb826a1492adcc4db096d12e605384b892531f0c49455b7a21a03028aad19b0a6615f48aa478b8f161ffaadac4150a6556ce8eb8396ab6314146a155af8252010c0aa55ad86de0e0c5964393808a0e4aad5c77f237d56a6129824d0cc207c2917c645245d49b6296926d2335488e3be9222ab4f010c0f444b9822e048406284cf0971569640486db0d5a141c39344cb885e132a02fc07b02da017aad1c8090f8647f2a38c0df0dba2312224c42509a211220d8d471036147d60b083c323e9567e88793828363567c0d88aae90a305f4428920eab430184907559f837206b4acf49518af60dd43bf8950aabb157c2a7866b2ab9567e0d88c34a22f13ec88b4d678e6a14c26abcc191a67071459b4d2d8bde1aca694cd2909e213646994d299a52137c6964d539aa613c426c8d669aa7355c26f8d52ab3b0f44a92532f922a23d42ef8521099e4cba890c6872241566e1e883f4ab331a548bb827504f6411aacbc41509495656282840b0949564e03e811683cb020c33581e5270156464b089152379563e08e812101a2014e029801eab1b0bcc0f9835ca5b715dc96d558b8a0e0482ac4c6451561561e01381d6a5bb4b7425252e7892e4b9aac2c9051275560e28384a6ab031db42098532aaff141c08e557d88e213ec254557b884a111aabcc083024155de208895b27c24fd402452e389a24b8a8f1d18d2ad50f6e101879107b60d7a413c5c123c506fe205857d104e01ec23041b1836e06fc0d88ab8a6c315cc9b052ad8a764ab2ab6c5090e554dfe5bf92e316c91e8e322857711fe1e8c2a091bea4cf134c933479b86f61e6a683d56d26fe341aabac6950e4d495e3c992568c33186420c4929901224a2ab9c77f277155c6509956f9d625352ab6c30d26fe1d146ba51f3a3e60ac23cdc6470f354b2e3229216904f0ff441347a391fe234c3d192cb088d55ae3c883db100955a63228710aacf1e441ed934eaacb14f447e44878802121aab1c77f06de1e72ab0c60f0cdd537e23694deaabf1714a87550d8f761714a86445789fe115aaaec08308cd556e29e91a8aa431b64a905559824212fc08b496392c64622aabc71f024155562f685f90ee1554e2f685f30cdd53062f983fd0bee0ffca6055518cde093a8f8c56d23e1553e1ea934eaa9b0d7c1ab878d0611)) (q (ReplayFast.packedGroup 6 0xfacab68ce32c0e4b6c17848cf87a62f0c6768bc307a6337c1e78cdb07ae33cc2a38ec512d2443c3de96649143174c224454797860f4c1eb88a119e5112626884250a2616fc20188d911f2151c46f88cf11d21122450cbc307a6337c9e78bc3079e0f4c1d38cdb19e222841cd8cd8a79f2f0c1e98afe97872f0c9e783d307ae0e9cb6d8af3160e2bbca7083d3154e5b6e5e183d3038a2f5c1eb83d3038a2fbc1e993cf038a0e9c4508bda97874f3c1e983d7074e0fcc1cd96dd2dc25b6c2ba85bb0f021ee441a896512d225ac0e284cf221e23fc5ed87d30faa57dc39a869517d21c9c39581430c76485c5f592df17860dc4b03826f20d55b862dd8af3160e2a9c3dd8835030625a48eb910f072a0e5c3ea955f2bee1a5413a826f04e62be45808f232c0e3fb4283872b068637a4123902eadbf09d40c956dd960a07145f6541ba8362bcab6dc1c517dd506e0e28bdaa79f0f3c1e9941a83df4f3c0f756d9a8f23e7ab6bc56912c95b562ee80db273e4e74b6885ab031a15442b181bb0bde18ccb69c267059d5b4606d939f05920b440c69206ad9f08bc8175341849a4d0412a56cd8b9e47aaa70c1830f7a5382b65c4cf27995b2626f86bf26215b1e8fe87c512964ba2b62c3bb11415b0e334872a91431e044508ec4ad830f148ef533581ce4cd2b36c1330b8659b2b5fc21d21394e0e3ac9382ad7b16bc25156bb801a07c28c0c3d10f22203c32d87fe914322840ae82f523014be697c84190c261a82b5cc8dd091555ce35f956525314e269c49392aacb535cab28968897315b439e95728893112403084b8a54705ac3c492a2aa6f0f74a9b5171a7ea130a21cd171087101de2b5840309a2109403b5575839228da9d4c51b2751487e05c841ea25b1e043de921f206f22b425e50258b9e44b27fcc6bd2ae91e1e3c386570f6524fe1e6893e9fc70cdca224fc19f82426c81b821b1ff13f068128fe304463f02812c21d045e4092001d4b300054c5e39593170e515ade0ae8918ad6b0f4c1fa569f912e446a742c5cd0a2a51dc3ae852f0d423a141fd8613008a156c3c387832c0617ec915969ead670f3c1fa52098be21e4c184835aa3f317342bf875d23f136fe1eb939b1b7e4822b58c76b2c095abe1eb83f482df005c00e816f29e15ab61e8835e8cb71e142c0865b0f6508ce81c823320415aae10b8252a5870f5c481808d0b624b0a8edd1db06915aa635c8722ad4f0844a49878f235d5a960d481a70ac616c49cb56a38422524410785f3001611a2b50c01b003a063c99852f189fa4bc23cfc13f0f3d24762be91912336104448e479f8b861e7ab4fc6830fd95a7630787130d65588e1899644a483125c920513b8b661f0c89d41238246588ab4ad695015602cc519569b890a147c5b747718bea1ae2293c0b5066e5a5c3bb87710a4e4fd2b4cc93b04ba2412895c32922555a5e19b84c29067147c01881230e5a0c644195695944202b45595687a29214c2985c5810f124c2a93ec42524f94d9eb439366ad2720641fa53f7808e4fdab48c1c1162d5a3e45285b125755a3606d94d0ad1749d42b244b9884a11b425c8488ad130f54a92527d8d9649f2a84c46d2a114c469888deaa8ff15cc26c968928fe2394474890d12da177c2c49292ad1315cc3be85930b0e2592927c73d0efa493a9c1c7c5254119e62e49382898351b4365890d11ca459c33c84c09a3b04d42914c11877e5932597cb2f1a3a3042b43c8ed11ca4b8ab42c0db247a4f844ad81169a3b071468e5683818a069aaddc5c32b755a060a59576acff1d943a34a8398222cbc0e08a82acfb1e14421567ba3de466ab3cc5cd0b65479e8f38192acef0efcadec96923ae5932acac30b067906fe2dc84d32b79049eb3a85af0b42141426e9595024e580c05b81bf23dd59d62d785a10a0a103405c84a4ace70efc36587bd0979420e07e9082ace3172c20584a2acdf0f7c07388050b5a16c42668561035547c63a291f0a96b3a14a5a87b0aacf2044ab3566d8e8a0df48f850ada28a1a1c85655878a1a397428749f9861e435a4fac9f513f134b613a8fca943f179c6964a118c16561a4fcca1113f21d2450f566b89361adab34d60b02861ff2b33c0dd28d1490e39e92372486209ab32d5db17cd598e0e08a78acc306b4644565f893602fa8d4cc89035a2bfa226c403089915064729167235215043f8565d8efa3aeab2dc78906b5576e2e495da952f3b1c9c94a37946e2a5ab2cc3bf2c9622b499b5657ac3e46f2b2ac57109ca557c52bc8eb280128de52b8a36aca74c7cb0ed61d12d1295e0e28a56aca30f341fa564f8f7a0eeca70c2f529c23b12b26c18329f5592e3dd94faac931eec8915607a14a0fcc84b52b18f724ac2adec6cb08da519ca4055319b1e16c445254ad8e6a0cf202ec05d04254e2e3bf938a92c71eec4b154878f760bd44b15311ac022432758ceb11d891aae35585faa58f05ac0d250bd877e56f2534c4d32802581c48643f787ee4c42464c7851005127ea9885332336127c2be92c6883f184c20f445388a61062203c51f080e23243a641bb8f5a085402d856481af035c0dd8a69295a293a534c1af03662a3a06bc0d7290e42f453440d781ae2ebab23c013001a0212b22c72d03b5590e3058321005e075ab20c60303ad588e1a19622ac7f08740eb563d8b6206aa9c8c3d32721) (q (ReplayFast.packedGroup 6 0x283c28985971d964664725c39b13ed26de50c87bb0b8e269c0e0897f035a27944db9621143649ccacf896882af27440c183fb07fe17dc00d81570a0e286413387bb0b92392c2e589b72c42128c50d869524e63b1c3ea4e4b93a228642e489a7002217e400e85ed029e283c3b7873d23c204d447b8f811f22216c1368192936f0e9c4ce9525143526761dd83bf13fe5a344f8499b9c963eac2a88a09273a49fc4f8498f8a8e09a44cf89b72002263c0ab85bd0ae606cc0e2898d133a58ec26989af0f7a1df44b28f6907762644b468994931f16f42b981c5135a1eec4c7899d2a52567c487498f836626344d685bd0ae60fec00885f70bf2006c2f6850704ce406c4a4890f28da266c9c0898f03da41643b789a10e7a48ec80589952d1a0f3c4c883f50e2a0a6282cc011003a137472e83390299406e1fd83ff221e1f548e28695229e2682800c9b7200207144b95001839226da4efd63b13bd3eae2be8e4b8b9a0fec008801d0a5a392c8c849b7936e16e42dd89c723a2276a4dbc9870a8e267c4db81cf12e93d863be8f68936f261c008801d0036005c4db877b0efe1df446889dd07a220443ff85b1114a27224dbc98707f63eac4e29381136e0e1480d89b9294e14242b983fb002200741fe801b002e3d84b46939d200223442a889dd0776117c31d9222a037261c1fd8fab138a4e044db83850a1215cc1fe94a7200227747b490bd077e134c31d89c708be055c2be89db249e272a800c50907f60ffc1fe881107ae4e649cd96a508c2117c087863b094a4d7c26989c69f573eac4ee881103725abc4da4fab89b210942b98011003a006c00b87bd03723eac4b289b513720eecb4688d09f571df43de8f690d96161c8e54fa58f7a0eec4b24f698ae61ef4a884f618f7a1eec4ee963b13b53d7e0fa82d320253d4e6ed942893e71cf44bd429f853e072c4f94f3582d60f6a4a8c15d12a1392e3b5814c9c671eec2e9846d271101a6034898e9c4f0eaca7d4a079c660a7a4f9c1c3134d27ae2b985bb13cf587c2ef49e1826a490a4efc7c32d4125ee3e9910f246901a6034806713cd09a6134948504d225ec0e4898692f7073c134c26912f626bc50d81c513b925ee2a3897b130e27444c089c9837226d24bdc54712f6438c4c0c80f2d5d25ee2a381c5134e203c0d696af13c925de8008f6906260c5c79a45479c4e0a7a134ce2704d20a7e7258a0684d3406c7a98e1f053e09a43f7899f002217dc00e85f30a8e1b944ef897b12ee25d44c0816b1392177426f86bf2986160451b814f0a1e04d47d549df8022007400d80171f4a3d842ee968d02d651a44f994c3018a137c35f931113d5151e008801d0036005c7af96930a8e277c1e689e0a0370a7c7a98e1f04d20eec3c085750f7a267cb7093cb203620640e289b5205727bc1fa501b838a275a7a9ce1f04d21fbc2fb801b0be625fc4f289f113de036c1fa82671032589a14fc2690fde17dc2f9897313220a7c37290e312332064b5a429f932217dc00d8e1f131a27bc06d96d2851f52f44c642698fde267c2fb85f305121b2c3778919134e438c2ee828f018a09a40b589c9298616044d0899b09b24c42134c6cb077e17e400e830b132a1e04b39896d110209642fb801b051209a4159829f20b10a3e2fb801b051209a42fc801d0be6005ca34830b132a085c7a9828f20b2406c14fc34320cd0a3e14f828f2055438e70f898c92331fbc2f985f705121bbc4cf891921c6503670f89e4a1c706e47d2c1c51369246636583bf1f4a24640ae940c9f4b1774008801d02d60f3ca6190e3029e05dc7d24919a81a1e04b39896b113624643c0967312d2475c1df87bd2dc659344e856e38f0259cc4b78915077e1ef41fd83fd0aea5b840e2946d12ca26dc4e284cf0b0219b422f540da81a27fa7b0c1c511a13d7e0e289749ea73d7c7b083431ea5232640788c8adc35b844e885c90b865b8ab70c5bb2dc15ba62d887ecadcf04bca5651d1a93e4742713ce271c650bb61b582ed07e151561d696e49c4f389ca2a56e18b7a16dcb7054558396261a9b3c4030ade4d9c971817528a94bee0ae92fb1d895b963de86bf0fe95b8e1fd8a1928ee283ab70c3fb0022007400d801729ba51dc4ed512987ba44a2046c785101a0232b0dc2f50752430a713c1d11c4d53c63b2814ca98715fc3c494f0a0033da4a618311062a4002506c24b2c3527263c489c8933f267c50649c98bba05aca78499f933e07144e452338ae248cab6ec0b92db701fc09056b98b5e0692b32c5cd23210e36832838d218d5876021833503d1538619494f2a79f1af4a80529dac3a3b12935c969221e5772889c81507363a127f9c1cf146d246e212842712353c162e9846d11725ae272acf151dda09ac7824bc3a4e61cf494e49ef8a8e0f4c7f989ef144e072455349ef839e071452348d9839e291a467c1c9144d222e350926b0e45151e1e783d307ae0e9c5e1854719b633cc467888b19de236466f49ed866a52cc6f48e670322395246cc8190f7a3b144b491d7221e2f9c2e48183246e1f541cb873504de09cc13a86a125be3c8c6f48fec9117233c1eb83d3178633cc66f87bd279e0f3c66d815d13da27bc2a383a70af60dd4949922312d225ac8eb910f11fe226c889960d17ce1cec39b86270b92060c3ea83970d2a19f441b888b07e618ec1ba86f101e6) (ReplayFast.packedGroup 6 0xe0404b8e471b3d066e8a285dd033610341e9960b2c2e09840c685b30aae068a206d3bb013a0f9c130801701ca11a20cdc19b000608648a2800d04c2099c1e985e90bde1a1c25584a9081a452401d83f51bb61c84339419b800608648a285dd012e00ac00282610d1e17a42f7868d07a65b4405d8041006a00fc25187990b56066c1fa8ddb0e421144338419b87a6066c16847998bba16cc2ab81a48e07000c10c830d09ae1c0c4bb83a30fc21e62424c5cf07451e66186870307ea27bc1e9961702863e6c6cf409d801a006c04e84688e071c0c130826707a617d49dd83088e07004c00680190036248c18144d783d607a42f4916c821b585c130818d034d000e4248e4b27763b3404e961701ca0f9c001824f0072094a001ce4b1d9a0314b0b80e701b6027434793bb01ca0f9c13385e90bde17d43438849228a36cc001810d07ea18ec53f87031ff60c24185824d09de53f4196816b2d1e45f401a803b0e420d7c25485330ef64dd43cc84d718b2314439e8c5689af2fdc26b962929de5004487910f039e297ca878a4c8f331e6426b94ef1f5a439c0bb8bf68f3331646298c5718b616ec3dc897a8e0745147258ecd2c2e039c06d809d0d1e4eec07283e704ce17a42fa8687109217bc6d9800314fe18ec062810d07ea0d5c1d181e329fa1c0c7a6824d0e6a240c390803525521e645ae8c5718b630746528c088f332fdc26b85b90f31135e52c8c5f015a135c7774799a9de15d4a00890f1222443c47f87992bca4624615479998fe34943cc4bf7957e2ae45569655156129fe1fa93bb25461e9c18583a30e07078c19e410d87ea4eec1d181e3049e043495187a72b2904361d181e3049e18ec126803b006a53f41fa8f4d12061c84af88703065a0d5c53f810d16bb2d745938b6d16ea2dc459d8b79077651fa541c1c1038a2a4a53fc1c1038a4e945458a9f194a2a6a381d3bb067a0c2c8be85330e06070451b81c515162a744f08a9a8e070434274cb71039228ca086c10d2d2a3bba086d519147213a45b14003a7760e6c7ca830907ea20543f287e1102e1e9408684ef000628a455481c9162d000e8b4850f007239ac0018bfd0d3a2fda001c00314fd13be126824f010219ba001d16900724fdc28782531cd61434277800302ea3b6a277c4ef0e0604d467e4a7f9a06072453f410d92ee45a4023803927ee143c129850d021a35a48008c4f02663b44a218edb0e062a0c9d68d628e071c0c37a8f8e9db7000c0bd8f9c989f313c6288c5318ae294c62a84e3256535a628689771ad23b6c09c81330d3a31a276dced1090612147d44ed19dba3b841898eda9ad314347d58ed12812135c2778d689da33b44001410d9cd63eacb4a8f1d021a3cf2800cb2715662cec9d68b789f5728b45108f6994824eb45154f639532071452d4f558aae16ca7a6c1e329fa554278dc72d080d3bfe01f95f09dfb135ca844eef9e363bbc13c8f3c90933b34b0b80db10913b4608480fd1e353b3672585dd034e16842d585b1031a43e4168826090932124442c8850382073c5e6484990922892287c4a90a1e103620684aa9c9727bc1e983f32c2e050c7258e6f20860a6c7aa4e6f852e0a547b14e4ba05e3d7415490be9c8f391c13c827d1df23c7c1548ed09c8f391c81490b705523d6a723c2771dfa0a5c79f4d9f9b3e3f2414b900e9b3f3ef47f482a91e99364e08e8d93022d2ebe820827d1dfd038e316868d057a0f5c37686ef1b22003400d818d01c61c649f381a28f4b05acaa644518ce61e942284acd83622b345d78aa303a22ee2566cd9f159928261d992b093d71b8cb3749e98ad243ca245c48b143123e63bf815d11f126761fd8011003a0534aaa853092f324342ef48f391e64af491f406980d225e20abc99d02ae28024f3c973038625d24efc2e50e1915062dc846d28ce15043f8890d0a72177a4dbc5b908da1ee4968499f8d7e1e043f8499d82ae26f40ab81c5132d1926324920e932307144c6459787f6004400e857f0b964644a7885cb1cdd09a60e2899082af09a40ab8a1713b207144d5417389be279a0abc59702e6267c2a3815713ae26744ed84df13d5267626f8573133a24342ef8deb0b6a161c4e5898f13ba535c2128fab138926768b3894d13ba58eca534597933e151c0b985730b7a165c26f85df121a459c4a6899d038a26bcb1d81b3131926764cf81730b2e137c4ce81c5135926762de857313cd266e0e289ae931f176c4ef494d8f7a4aaa2cbc15702e607144d4448b8e7a283a0b9c9d10bee055c50a854704d2267c2f989a70916165c3728a1b0f7a1df435f92ab12d605cc7d58a0f2cda392a0b9c8d311fe15ec4cf85d32aa6512ca238a091c8e483c3d0842502e623ea245c99f0a8e055c24589a713a2060c1348a190f76278450785cb296e28641fd83ff0bee17b44a686b3094525362e48a15099e1414aa9944b1412253405381150936576c34d89611d9a21640ba8192929b10942bd83fb07fe12ac34a87d512ae25844ae895f11ca235c47f8937241e485c4a6806100da27fc36189e9262a27c2245c9a713a2060c50a8a0b08da13542e3898f1436165c50c86992726258447180b30915263e2e987bd2ae5165e4e8963b2971055e2a38269133e174c4c789d1134e060c0d681c113ca25fc0ab8a0b08da171c4db963b14361ef43be899d1336))))) (q (q (q (ReplayFast.packedGroup 6 0x37fc2308441021629c2039c0f3022201c42208dfe80a337bc0ed81fb00a201ca0edc29500e5051e14481fd03f618a40288e05058e36c20a0ce010c4e497c70380511b1201ce0298db0800f00840178dfd006621ac425886522ea21c4000821d00e6001c70481011be6051c6dd8177032205020a3c03706725852003c1f30aaa155c0a38dbb03b60d746f983432c46001c10081fb0c520a247028e0b07e6250a0edc5190a360cac184414782ee064428f81468203146428d832d061101ce010802f1bfa00cc436883f043a076c6c4402f90da20fc0178d9b020221bc483821d0a2a01cc10f8d8928de11549468e0125ca12543138e091c061e5c32687011bdd087e016821d03b701348414101807601146c48dbb009a03f410f4073805e366c016821d1bfe01cc01d80451b1236ec0268101043d01ce6ff8d9b10de241c436883f0b4e14542cd80731c02189c0ed843b25ba106a0edc64f0e0a37ba039c51528de107c6c4843b009a367a017c86f120e21b441f821d0a2a01040ed8dff005e3804a37841f1b1210ec013804d02f601ca0edc0410a2a490424b8e010c3a106c3138e0908761e5c328402f8a2a051470180410c4e1bfc327864d08761e5c9728e08804314540108515005d000628a8001005f18343038dfd1c0605146cd82771bdd0006000887310ce15542ab81f306be0a4c28a80218a3658fc010802f029e36ea000c5550aae07cc1af82931bf60d1c10e851503b645d4432800124be080470085e12c7e00cc0138dfd28de3622000c21d0a2a0004026963f2c8236243068e0128de37f2149c30d061e0c1c6f941db9bf60d1c10e81db052607f20edcdfb068e08742f18e7f1be6076c0038e669cff15542ab81f306be577a73ec51b0615399e0fd8293852637ba029c0350a2e146c04980529ccb1524a9a421f843e009c18d8179295e58fa730c26f016a3b5a72fd59922ee09b48324e55ab32427a729ce5304ee09ec1368fd29ca73944778826b1e15394613782791dcd377e13b827b1bbd27e618e89f88c2f185c99f4e4b8bce17a437340e9802e006c0744e478ad64752240cf311e66120479743e1a24e0f826cfc10100e12a3e4f88b53151e070461a49f1a94258bc55c81d3144126e6a748f18927f395449f8fdd04da3f3a49fc27704e2411a29fc5bb0ae64ddc94d426993e209a44dc44b38a7e12ca420c93f269d00a601488409ad30ee4b1a4d63a3a24892692c5c51df934762e495ea99fb1414b6e48338c1220ca03bc5bf00ed313e1dd912c97ef20449614baf87ae5a925aec56f1a392a763c8966894ff0da49c54a5f80f6549a281c51b0a05292632994e094531a04b4e49ed8ade56ea329c3290ca512a61ff84a892f753040ab49558b96255249fd0fb02ad214696a81568f4f0adc8ac85ef261d1c0e2b4932e8cf715e442846718ada4c0a23ac5c508e9140e2ab94e28953579c0ab44838b824c9a228c33522c10fde3178249127e52721f6c5031032457a1c0c035012e0fb21a5cfe32d0d0b461f189ef07d10906162834a847f0cb40959140847b2ea489b422b8456073c0e08c74846f28dc55b81c9170d08ce1198a99172207046384233846628ec0e48aba8467073c7b1423198f62e6c0e28d7c845b2fb467881c5160908ae54e81c514bd079e5418a5283b3079c53e81d91451079e0f3969117f5079ea0381d9839e071452440e38b96547a001c0030432076411080e30336079c1308013001a025c6c941e787a65b420cdc0db2c2d038e0ec80030442066c07183f3013a098413386870d1a0b44073822d1f8202fc0f3822b046240a413e8ef8846308bc13c903a84573ef47e2827b1dc9079e0f3822a845b1c84286422b84563f747b38ee91fce05dc0828483146508ae11182299ffa089613d8eec83cf086c10e909f04fa3c52071c22104320fd44f783d301c654acb0b8261012e367cb2382311cbe2ebc14a8ea883b3066c381800304320e047f1914909ae0f4cb68809d081a099c010803903ce1a1c34682290bde08641fa822b044a0762114d35727ed0896408880f0ce1076611583f50cf617bc1948357017e08648a48fe3095220643908675087607641168225045239fc81d8f751df640d40ba969b207908a605f823b070a5a547284225a042408c7b9902d0a3e331a0ecc0bf065208648a48fe303b2089411b823f0e5a090411e82292136427c78a90a121321814241862907ed08a605f8229070a5a54729419b8e06000c0cd85a10b9e172c424917f08a24eec04e840d034e069413380210ac606842f485ef0bea1a1c15f830b0466011c01c822b1dfe12a611582191fc619cc338843b0f2a08b41128237047e08f4120cf870452399211fd0a304523a9a11ec72d047e08a484f823d213108fe7518e9d047b18142034237a11208a474b422584323f8c111822513da3adc7578ead1cce147ca54422d846e08b411d903b1eea40c481a903d0c0a3c6a116ce891d0639f41168e60846f408c7b9901f205a08b63048f1a845708ac1168241047a08ec743422d845639fc810823f207108ae115822d044a089c759422d84563a64116909c8457088c11582291d4108ce19e876f0f4e088611982211ed6088c1158fe4846712a4119822f046e409a254cfbf1f7a08f47e1422184360884b5f4451800608644f783d307e654acb0b82610286) (ReplayFast.packedGroup 6 0x36c620396032719367e3bf8eba8cc70d5c319866294ef1e440b5835f14df5a3c12081a894db29bc53b8a6d2d8a2892312c5f10c49198e10882130f22198a6cdc4f526c5258e0c189629b134eec0b581a90f4a48248ac4d018f0a1ffa67cc16b0f22469a646c78504021ffa54bca971d8932161b4923895cf04fc2924a71990a321c70d8ba494af475cb244943a21e576a483d64b0d3622ac4ab87d69153172c97b4887898a131c35e80c5224a12f2439c00b03c64d0208cc5af0b4202e427d80dd094a00ec08c48718afa01fc284942a90d7506c66f486788e248a2432c083232518be8c3862e9097394c7f3904d04e23c7241dc93f282639523bbcf2b1fea09c482e471986c6586a37fc30f0626404237ed4ff04c51b961ba834106862bd4a208b368ca32e4c0e18c728c9f443449e464d8c9a193c849830f1fd5193e18e83131fb519368518fdd062e4222317c5810f0a203492846299b821a82310d62f038a2a3a30ecab909d62aea30bcc2f18a60744559460d8b9e1292303c1570dd24f4437246038c3602d2300d37108b615a42b78b928bc706b45c845e18f921f2c8c693da8b37229456a4519835a326222ac45515ad12fe0e281ad1969125e39f9458892b4bd400593d288a70d9417a8440888b114c222448580164ada22ec1ad08ab06cc0d78a3888a706b40d98b16888b2b1c0e28c8c888707045354441876e07d48ed441fa0060c447fa441b89d6295c9c94407801a4a5a1f7c1ad2c42327a1c9c1c115150e2e1fe815710a203a436c84cc868f06b45a04307837a292a178c3b9030a592a173cc7306f62f32163c3d10587203c1fa42bb83722eaa15bc1cf14990a4e0dc8bac849306e45dd424590224e5210fc1b514b108063e183a283ff06e45df41fd86fa04e43a28fa083f70bd41b490c282a70da486541478c2618448c84145835a32e20a0c1b315b9048e0e48a3e821703745d741078abe200a07fcb0b038a33e207dc1d1155903e61f58acc80eb04e455c40538b92060c8f3923680a3071459f404d82d6036c0d5402f8576585a014c2b72c2d0096309845280470af40a140078c660b0a000c0011b96001ca5980011b9600bc70480231bfa380428a85550a9237dc3d88797004a013419a8dbb0a3e05dc5c540258002372c6f780291b36186c012404d8002372c003803903e100be28c85150aaa152430f83370eee1dd43f087b28053001c6f780531b6200bc07c8028805f00046e5800700725a5c70480231bfa380428a85550a9200846dd8df70f62147c18f87971a0100a60008dcb000e00e4b4b8e091c02008c6fe86010a2a0c3419a83291bee36ec6f987970a3e00c43968a37080e045421f8dfe804738040008dcb000e00e46f785150aaa155c2a491510c4211546ff802900a645a40f696971b620ca412280831c121ec407d8022805314540008dcb22a2001c22a8dff0c42380401c8def0aaa155c2a48d9b020e46d40f69697065209140418e090f62008e6fb8df306ba379c3cb83431509001e6fb8d890002372c0268dbb02f2008c7008075000e366c01f8051005e5a5c587831f1c11001e03a80011b9646d46f78d8901fe01d40118e010002372c0268dbb02f2152411d85531bfa11940148443090a2c3c701831f000e382203ac0231c0236240008dcb009a36ec0bc85491bde14542a98555066e38243d887971716147c6fe92d322a201442338d9b092a009613d8e02804736240008dcb009a36ec0bc8def047614540128d9b0046091c5748075066e382428f91491bf901d600091b11b95013628a851b00860cd40a940239bce01340118def01fe08ec0bc806f107601d40768df30622048a076c5190a360c2203acdef047600046e5830d0652048c6f940258002372c30a8d891bde08ec01f8de903e202d4123830d065236ec6f38df3004a05e4091804d068620ec451806f05ce0e1a039c039048a07a2028c5150aa615242328467092e4b4a019c62703fd00060008df6805f145407640019bde01cc6f783ef045e14542a98549006636240bd8109005e09e47018145000237f4700846508862b9a017cd891bde08bc0ee825500a200060008de70c5e009c0178515028a183c6fe860d03ae21ac43688a9107e0e2c03a879508761104337871d1bfd00ce6f780011bce014c6d880f90b56155c0d1851700aa00d41f7822f005e146428a82791c0605146fe80330c1a075c4368867105e221c0a0840508fa051c31782490c1e042c10985fb08ba0a243408dff05e21bf47024147828e076e01a85530a920224042811508bd051e0a38083017d051e01a85150a36053c6dd8177159e2ac40d98b62828314540a28dfd006a10ec0858e01087e37fc08a965e82170154124808881db10ec22184451bfa4b9c6ff407384ee366a028c2791c0500be28c830d06360c3c6dd95451be5008601e9614800f1f9c30b400183e6000418685030525000610e8515004221b441f80010c1a181c30586031bfa380c7048e01028a51bc6cd8d89005a013407e807100de10ec0bc83931b75000600083431be6146419f8e7c8003001c6cd8021005e37f4019886d107e21944388001043a07cc0ee8141028e01446c4804d1c0e07ec3148e0500e636c414a8dee80e736246fe80731bde36242d5824d021603b425f87190dd622940848a6c821736246fe85530a92)) (q (ReplayFast.packedGroup 6 0x2fac13496c506fa2f649c28e5522fe1e946c4818d040e007c01f8fc39dfe3f7279dc2d90d82399c613837d1bf639548508fdd1d9b392c8b44e6784b23b32682c81507e6205c3f0839b1a0a399c0868aa7155a3a1c55d4ecd877e4122733d3bb1cce2af41b4837b15562a9473fc2030f49399e55e8aad1cce05640b5935b1555399e55d81a9273a03140738a21156a0bac27a86bf2622426cac38ab69a0b1f8c40a83f3102e1f846828aac9a13077c1728fdc9a0b06f45514cf797560eec1b481fb1d26396267acba519b30dec0ef82e510763f72600c7bd180222b494a41bd8f7a06141e08c011166475c48a89692a161fcc3fa8c790a721af436086bf27fa2fac6318c57037a578c52e4c01872e0e541798f3a97ff0e6c07a882d01ea0e6c2224bf19cfe3b325ebc2d9209d2aa62d98eb72c552486a9d919c81ff3ddc0bb904681eb03fc5eb839b2c7603d455483d31cce24840e28d04924303fc5eb8183073658ec07a8aa907a6399c4f783cf19ee2fccb1d839b12412f5e1cd80ff2c7603d455483d31cce27bc12c83cf07e60e9c6008bff17e21ef42bd83752c0e488c83582d90c7654ac0a1872317f92aa65eb80f52c7603fc1cd8cd915522c7c58d8b170f7a1df42de857319ea2c241fa83bb1d8a205c4b2896f163224549e44cf5ad1a4f1a66ccbd701ea58ec07f839b19b2300467a968d03b133d61cd8bff17e20fd41dd8375194a205c3f1909721c21c045fe4cd997ae4eec07a963b01fe0e6c0ec8d09038a5a34b6a939f01b627dc6828cf507ea063423483bb06ea1f8c9eb8e59007e045a5ebc0f52c7603fc1cd8e671f8604347e88bd7038a33627e8c259077e412416c8fd1038a3f145fe4fd19a063f1640b83f49f870e6c07f80f52c763424733caa9163e2bbc7df8b1a9a133004490c1c51a1103d61cd911302a2205407a8e6700060fd41e983cf1f5a3d3449081692681399e07a839b22260544b1d80ff1f8227bc1e782591cc62c7c12c81511cce398e731817502ee3a32731ce6302f63dea733caa91612394e0c1819d8f022fca07ac39b2226054440a819d000601541fa83d3079e03d4131419d81fe20542ee839b07ea3eac4f7825900023f0c8ff819d0fd21f743f3933120a617747338e53006a49d27e1c39b102a444c0a88fab07ea27bc07f825920d63f648298f8304ee09e40ec82d902ee3c44840917b163200d435680c09097394c4254fc1902a0fd27dfc1831f7b1df45f94fb983062fca7d6c2612c2e02840d14bf38f7a09641df95c7266d03fe1cd80ff17e53eae01c94b309861a827d4d14509553e762e691b522e25992357c6af0a553e6e2e685329f0309ec8224f7d9efa3dec834831920a93df67be8f810622416a7bec31f06263de27bac4d71d7e3d327b9ce5f22c63d9472a8f0f063e3db67bf8f6b9eee09ec76b4f0fa0a23c3c13d907e9dbf095c72a83111e4e09bc7894ed99db209b413a8f8c9db33b641378ede9ecb45a476d91649ec7397c8b18f7c9e9b098c1308f3d8bd25aea72fce970ca607c272ace5f1ca920eea09916b09ae20ea79dce4f04de3cc686690e1062643da41dce5f10753cbe35695828d5f1a9c35791ab0e653c06135826f20193ba613582771e2134b67f6905304e23c8a423c6810e26211a425c84b1dd209f46964ee99dd209cc7804ecd9d9a3f7a78dd09f270a09f48fb82609dff4e1477e4ef59dea09b47eb44a1801e04ac2504ef99bc209bc6e6433386663be277ecfcf04de3ff277dcdef04de3db277cd54502521cc4a0885cd0fd9380e135938504f20c74701907e9c770e6c3f485cd1c1f3adc4bb4d999df2383c6cc4e2d84f251e4666cccd2db1107e7cd841f1ee1384e13c8f27061e3cca707ce0f04f238b41878e3a9c1f384c1878e0e9df3369477c8de104f6374277cc30f04fa38b2777c97702a2101c2e6884d0d1e1fb2773c7c524b61a3a772c66d04a93b861e48bda9dbb3b747708f87062a4222770c31b061e3e1276ecfdd28f63d9a76dc019001e02ea76acee91e2a0c3c18e831b1e263c841998ed89d9b429c13990489d6f0034a0e4dd38626374a751cef71fda09b47ec42259fba3ff475182249c2309ec7084df381da37ca6ffc25704d637fa751cfdd1ffe3ff41378ea29d6708a47ee4ead84f63ff26dcc31d063e3d9c6dc8ed5215a09b47b2400586363e4413b827904d63b847da80051f010c867dc83211d4f0c7418f8f709d4750fc7e743219f460c848014ea1861255342fa820304c53a5e2f485eb24b6099a744c259077e3df2743c259077e50ba741c6150169393e72790968eb71d443ad86692c1139fe73e900504d641b273ec26f1fa139d630f91689ccf003488684c31ca538068a2826304c24ef40508e009197232c1304e59a12e438413c8ff69c0b0efc1e08ba697a32ffc6138bd105c6381426b864c9c9f42ac189908a9c371ef40c283c12a163cec4b482572b65382ea1c906b04d609bc136900321e24f5479c4e09a3fe596a703d43b20a938161bc82e3286d169618283030bea006413345998b3216943f64e0383ba419418d830f1bde0ccc7e64e018a2a16ca6ffcdfb06363ddc6fec2731f1937ee9a190469bef3f746e78f671ba251ec6f9c23f0b6537be7bf8f7704f23d926f3cf871f3e09bc7bd4dcb9b9609e413d8e4e9b9739d413b8e589b7750cc13c82771e85) (ReplayFast.packedGroup 6 0x1f941cd80b5025606f46158c7718fa32045608efd228a0434206809d04ce1e645d480ad1fce3f920dec1bd1b0607145d041bd837a34f46bf8b971dfa4514086840d013a099c3cc8ba91fce3f940e08a9e853b04fc2e19321233106f60de81fb838a2e720dec1c51692266c9dd81c50392290491e81bd06062cd40fd8fe7076e3f9458341bd8f4a51a4b33968d00521bac5c28b070d8609645eb412b978232ea07ad0891fde09e486340b5808a202c1cd80f5192101165ff87e3102a0fcc3f080b5008a04ac0d993b6825706f40d681b31681011602280b5102e04aca2d8cb482570b9c02280b50fb61f8c40a83f30fc21f941cd829d275a1ef4095945909de0b2ca2e8c9885973afc10182f305961af494c8969112619bc56b813306fa4e14191466f92d219548cc896f122a16f42b981c527fa46f456a8ad11cba2b3a277ccd91c6d04aea2c93ad0efa04aa228c4f126bd04ae228837d06f62b5c5648ac30b7a3afc101812b1cbe093c56a863b027e13ba228c66f2cda071464c8cb308a204ac75f445188a2321a337cac90cde1144561466f9d7e080c0958e5f049e2b5431d879e88a3135c68442e7808a02d43f1880b102a0fcc40b87e107360b9c228829d0366337c69b83f307920b6478b90a71c9e064413e82751ec63f7a228c66f036606f46bd845119dd19be0c1883b0cde11461df8e8705b21b040a190a885cf1164173818308a219c441dcc8b1f7a32f2338c4511d0e19bea478c8888a306cc0de8d7b1d0e33ba173c459053a06cc66f8d372a460b643608bf11d9a42a214ecc9f01d707145654073aa46327a022c0b50fc6202c40a83f3102e1f843f2839b05ce01cc14e810d01d6011422880bb25ea02540d34451a776212c228866e808b3f9c022866f9efa3b640c88ede81d704349dd8303061245fc0b587a5241236242f585f90c4a06340d4820701d6248c33793f71eca3dcc021850d1db119be42580bf006a57543378254853b0fcc9dd87db0fc6205440b87e10fca0e6c14e830306121e94a6885eb0bf2080c01480e103d6402c425803d008214cc28689fd1bce07141be8d38853b0a747f3804512ee46d49fb850d1db23b447be8fa92885143609f8133167d01167f38043006e0114425864d1b96451408484ab151a2a24a21869d1e6627e4778429d8bba103414e884b12ee0084497429da77607c42f6829981c211a2039d3bb05325a349ce80db060615449f5815112ee0a747f28117081a01cc164429d807e45a42f6923c85334eec086886b05320cfc1e283031c9e3cc416c826f1a7e0da482f429990d604349dd850d0ce245fc6c496670b5e01f43758299053a20ec425803d008214cc4fe813302f6379a4fecb450e8a2cfa41dd1b5008600fc72a84ab063e05ec59d8ed9168602cc34e8f0a8ce30c0c6868fe71caa0df4590450d890227f491e4481acce055c91e42e787e64eec05a87e3102a205c3f087e507364eb40c1848105ce0434286867117e60efc73382591d0e1df45f882d321ca3c1c5978cd7143a00fc3d28207124519c608687bd275a09a491e883b22fe3624b3385af144a402c42581c50ce1289603e91b5007e12ac09081c5099e2bec5808af90d7e150241dc10d19ba2cbc77e8af08ce300f4020853316061d1457e450d87e604340c18815102e07140e4850d1d0e289a286ca7b1f7a2a82173c481275a4eec2868b2f0f4a5a34a68802904060b9c0e48a75154114369d693bb039214343d2968d29a200a410182e7038a143e512837b147914360e485bd27760c0c28696d5273a4e7c06d85510b5e4fac0a8860112ee46d428785df121e19540e28b3123322caa287c4cf09d613c49e684a31a25143628691b508a214cc5428a3703fa28aa286c64d05d60714515448183064eb49dd84811a3e0c0c597877d17e6336c5968efd081a3f9c7f2943089034eec0b587a5035200a42408d7b1d0e33bcb468203058a039c54d8cd31ad602ac17581df0d7e3fa48b58f1e890305ac0d493bb0f4a00a40c1877d17e612041018ced1dfa2bfa277c7450ce112060b581a927761e940148cc305cf4e1472a883b1dfe3f5a05ac7e3102a0fcc40b87e1073602d46118c7318e21df40de8bb9277612040bf8bf318022f9c1dd8c0f2d1a1e94a688a59040600a417582e7107612b66fd8fdc890345fc55c96c5181d06f60c283c1180102d63ed87e3101620541f988170fc21f941cd8d05016a12041be84ef052606f45dd8cf719ea14342878ebf040612b49f6450f9e762e9a286c12b1eea3afc7028e58825745149f685511cca04ac75044ef890205440fe8bb7037a3082240cc27037a2ef205acfd11f864514206809d04ce1e645d48fe71fca02b46138a5d2d8a2f4475f8c12815b0274133868d0bde17a42069145277602b401487a5000602d432684ef039e08cc1728a6c815b0df47f393bb035215442b093eb2c5a0544287897703fa314428691b5146e02b42404fe5ad1a5b5406d95929f874eec7e181cf1fca0df477e8e55137a2934b46923d06063f9e01e803f12ed3f966138a5d2d8a5a346094efda7760df49c28e551fae0bac77e91b508a200fc8b4853303fa17b491e8a369faf50dc7ee83090bd645a27e1cc2518f25b141be8b2f270a39548bf968d031a451c7e14fd1821a3f4479dcf3b184a31e412c83bf06fa417a7e8d3bb17b6))) (q (q (ReplayFast.packedGroup 6 0x205c34687230d221f1c15c8ab30b720014555839b155a00942e6854904c253fc5608daf28010096556800515562ffc17a839b0b4a0ae45598501156a11b42848ab1084a18ec2678817156e0094479807708060c7c8624613800a0ae440b86130c9f1aa4133839b17fe249400685a503e23bba309c2b90b7e008c2848ab10ae2133c0028aab0dfa2b043c08ab30b723e9455645bf8572205c3938db3023a047c095c09702550ae640b85070d5a4514393943f239108962628db30dba028c26340238736205c1fa802f044a008c04f87270e46141ca598909022d08960e28bff000a0e6c2d288171dde1f9c112837d06ce0de46098bc50cd20ae2112c817073607145ff80050b4a3bbc3f3854b0a0e0fd401780f50b7e0bd430982251fba06e478d96b51759089613c8f4f044a06e414d89ef1759184e7fe864f213d16fe40b839b038a2ffc00285a51dde1f9c2a585070c2616fc7fe864fadb209dc8d18f328c273f740dc8f1b2d6a2eaa2dfc817073607145ff80050b4a3bbc3f3854b0a0e1fa43ee827904f637646eb8eed21f2193c0dc87230a062eaa2adc36705ea432a15cc7230572093a2a5c7271b6650fc08e4549801a02842038e6524d9140e00288170336000ca4e81172d6a1162250c1c503722e9223dc5bf1c8d10760d68cb286a31c9c316872a86670ff433881568603160c21c41018dba055c36b407380e6548c64483bf1975034e2e994de81271d7c9a34005a38e205c7e283cd0736024c002892f013e034c03e94b303e21cac39185e70bd2140437740d3813e047c08b850122d2179c2f486150dde1c8a04fd3d510d64db2002c09f1f8a205c1cd8093079a0f3c5ff80050fd61f9c3ef86ad0d521a8ca9580d323460c82069d4cf023a0824280871d02a2101cb15847b083a39948c8400597fe027c7e2881707360f34002925d08b209840a1960b1dde366471d87230cd23802002c09f1f8a205c1cd8093079e212ca4f800502a2101c8d183332c56008401e85cd12a6141c974811f0e4e198432c83f701b20d742ad9136800b212ca4f81bd17fe205c165800506360c443f487dd1f9a04041a8823f0e5e093412781150cc2196439385fb0d1644dc77c8df6813f3f141cd8093079a1e645ff809f023e045c28391a301a606f400282cb06223f348a082e78032003c06042cb9bde37fc0ed4005a016001418f81db9df63d9a069c8170736024c04f811f0a0e045c8d185011f8a0f3c5ff83cd0f321fac3f387df03b61c744bb80ed06a208845708adf0d7612840c791fa813f3f141e78bff079a1e641cd80d30596027c0de893f0fd61f7c3568035234603044bb8095013203b42d9948b1bb9027e04f94588597034c40b8fc517fe0f343cc839b2be61e243d781510a92152c17382cb03790b9e3f587df0d5a0824886812b806a0302069c8171f8a0f3c5ff83cd0f320e6c3f381bd1096045401a872b07ee027ca2c87892692022400a816d22820d7204fc37b06fa330c55281b31585024e7e283cf079a027c2fe89fd005e471c40b8bff012603c400a8eb500ae05b40a6812b1096044439587270c5a034c37787890bea50f2095c7eb0fce1f7c35692870411024e049840705cd034e5ff8fc5079e0f3404f85fd13fa00bc8e388170482140c095884b0222034a095c2410fd61f9c3ef86ad0d46211c9438221041237746d840d38e56212c31692870dde212423985e90bea19d48d996710ee9027e7e289fd005e205c069809f17fe1aa49fc884b0c22184c812893d064102d6222882c813f14042ec8fc513fa00bc40b8bff013e02d4a4f928710921ab423881bd0e4e51d436780d9245647f46f98edd1f9a380c1888f7081b304ac0a840b5813e205c5ff80d301b214042ec8fc513fa00bc1e7884b02421fac3f387df0d5a5a8418082092a8a254c91389390f2602d439442099096082449f409f97fe3f144fe802f013e043c01b82e7927e212c3f587e70fbe08264bb800501da36e4173409f9f8a00bc4fe8501102e2ffc10480d3079e003c0c78011024202e401e809f0fce0c82002c31d0009027e2ec81bd27f21c9c31682412456140c04f87e905973a9c8054209802201f4126812106aa0d44104803d0596287676e81bd1f9a380c1888efa93fb0f341e791c7102e0e6c4fe8a1d0a0228948b4940303e1289630a861b27f128762fe81f126da18544fe87230e56044c1298207041203c479e86ee93fb504c8d881eb0e464fe42f385e90ddd266e28a967886031e34180801e8e672adc5db81b918cd17c66598559835a2e1a24fc1c508bf06cc56a430186021cca1b0c5f10f260d820edc7eb0fce1f7c35686a90e2e1c4c08e811f234600d424f91730182004c04a80990112076c73285b30ab2117a497d16b03d221ae01c81169077414c13c9080815b2f040d980ac8f4b3f647808fec85971f9c3ef82ca8f3f46a45f3479988b20984b0b811d022e004c0068509011119c628084c6895b53fc40b83f52d6a0f34256866f984614661a38c9e895b12b4277cb97197606b463b44ad895a2ee46078ab906ce35a2256c4ad23b21462256d3ad1659103609f95c323310b9e77a8fea85971ccc91341bd9dfe12b2095d22b23d102d61fb835c813b5a9c7af4045813a011440580b5036606b45cb40b598ee02b60dc8ac0813b01143ed87e3101620541f988170fc2) (ReplayFast.packedGroup 6 0x1a4c35d859b0b7e2f0414681c515392316b33815711892a763c889a1093e05acb5688c52ae90a361e8880f191a07143c883d1101e1ffc3e587b711921af40c185bd13422e2499191810aa254ec5b096ad05e613c48de8633121a244c8c588ab126e1a8454e83990c760a343874bc197822f460e28afc978307145704ba98f7a1eec6bc4ae18b7a2e245c787bd263e127c1df896912de05ac1e791d7122a2a7430085df0392137c0d48a3701ba2dea54ed65b05e6448a2cdc6930d7607142cd86fc8eaf173c8e887568b372b845d481c510222a743c883d10ffe16c457e825920e60ef42cd4ba9838a2dbe57e8b8f1f7e2e2a570c1c50f1720640d996b315a91d5e9c1875f12491a4e35d85bf0d261bfc3c58757038a2a2256fc37505b2581a544c1830b7a2bf45958b89076e127cb1d8b8d116b577445a964a8eaf071430085bd15fa2cac5c78b89076e127c9bd87bd28ca25940e48b6109be1d5c51b478ba74607143c585bd15fa2e24544839b171a1eecaee88b516292a264078a888f17071457e8b8f17121da61db8759a63e1ef4ade469395c21bfa1f0d5a30eb21da43e185db23a21ab42e78d630f1646142aa91cd07c211cc34985b3031a0982546ca8d15bd2cfe3af95a2962b0edcb264ae18d7655d457093a31022071424f8baf15fa0f5c0cd938695c34e8c0e2800515422e3a56fc1c5171d2a860c181c50f022bf4b2c8b8c95132a24546c1c516564eb458a4a89838a127c36a8b8e950b5a34aba4a7b879a3f1253ac8192ca129b61008dec944b01dc11046ab8d4a1aaa4fec273217527e635685cf0a0e472490f84a2927313340ab49259026252c35048f38d964a6a462c79102d617749ff9667114a59d4180c5ab060120b636587c789be58023d6c17f22fd1e6605b92128c93203c3c288c90ffe1b8436f87c90c911e4e67e923c8eaf46ec5bd472f83a230ca37fc1c5156e1bf60e58b5088bf117c55b46d587ae3232367c1c517191aee0288c208d47039c9f295008b7f16fc5b7468d800a55d233ac0051fe5193e1e78fc0848318cc1208649a31618a2309c80d0c23496464645bf98a207146ac44398db60f7c4004355879e48f21a9c35306aa10e22c6d1cb0b1a4b122dcc3c12dc9156e2bc806d0c9115264a6846d2ac9143636a95cc8a0714cc2c144c582d6068a165c0dd0436140416584c3823e00d408e44ad84364f5c08f4491a9261eb4462444d9f0e428c18c908886a31b64199c0dd0a02132446285af2bfd0b2e06e801f27ce53349e0423b85ce5042104c209004609e44fc4209861e0c4ca1a40f1812e24f2060c00721963fd418e90dc80473bac7ed827b1fe1001e37f9003062e43d2002c0070736008c0028bff0182212c35686a3124a1fac3ef893f0412463c11d80d9a832505a060cbff000e0e6c002881701b2030407886ad234625da078c817000a0e6c06c80c117fe001c011900b01e23f3206ccbff000e0e6c01180050fce1d2c7e680d9037a0c4416542c1927e08ee11d864c857352446db811681830304182423b861e0c4c77a423582ae086c2ec80dd2d41030618187c50032003c8fe80c081b31fa43ee949f0736205c0a891a30a52501428384a306a211cc06c40f1862606f2003c39b0046001440b91b51d26001c07891b128265874974956d047506867a083191e4d03c61cd91b52702001c0028e930046205c1fa82350016003401c80430242562c08b850104761a8c38e892504a61a847cd82c10b064da40788217034227bc31b80011b8a2ffc12c850d155a04e4610423b97fe08ec76c8f6c847739540bb82b920ea06445598ab10476100ca3b8ab6857339541888edf1e0508ee5558369157908d61cd8007000a3a4c011881703e24db426185e70bd217ac2f686150e461cac314850105721d5c11a815104750ae640b87230dde205c1fa83d307362ffc72a84ad28b20da41be8503155508ee5ff8f7d04da3b7c76c4235a8722ffa003c39b000a205c01f916b22d24f5430a87230e564ba408a80c100260fd400395a88067089c14a8491006508be00580130181086e1ff833280ef08bc03b949d046a429410d903e846b0874b67422fa0063fb411d82231cee52747e4409f80ee400c7f6823b1ced01de03b8eb9045e3aa203bc235261100961fe83ff098a055a011c54900460ae4002881707ea0e6c2d2809f005e00940a8872317fe01dc334892f102e11322a4c2b9000a205c351864e844b0ff41ff81570a02089204fc81700460ae4002839b1d0a2ffc03bc077102e0fd401785a50ab60d9c04f8c231a5e12b405981431e9a11642a48cde8ab701dc40b83f5005e303c68b8d1f095a02cc1be81431e9a116466d85499da63b5204fc8170ab501de2d28b2d16822ae45b88b1717260bd405984ad06d21164792402380460e6c00285a50572205c01283f5005e01dc04f89090e46283408b407787363bbc5ff4023902e008c012c143057a0fd2011c8170fce1c8c03b839b0fd21f7415c9145102e1f9c2a585090a920984a7f8005004a008cb5a8503836602d40568ac9275a2b2a03bc63b102e1f9c2a58509099e1cd41cd802500460ae40a8850307ea00bc2dc85f5005601da2dcc8170c220e6c0a880050b4a1dd43348fe3089b107c5ff40778b7a045c03081b3093e2b442268ace804b008c30986a30b7e14245588571099e)) (q (ReplayFast.packedGroup 6 0x3b1494a931f25564a6456a8b2b074e2bf45bd86bd02d65a343514559a38e53fc544445f838a0d460df8d351aea0d446b880050dc10d4663386930b7e35cc5c3839b02a233fc099837d06a235dc481872f2742599c66c8d6511d225b44a6435190163e8a0dfc1bf18422adc64885590d2616fc3008a5f181a06e45db83510d26117c2df4a5f98d62adc52f8811037231bc5db877d1fe62d8634985bf2cce5a3462e8be5077e477a52fc6930b7e180422fc41b18d106fe2ac80511922156434985bf0b8a18040e487bb146e333c4088b6f093e07144d08b8b16562e3c9ae845f07762bf44b281bf099e13945bd8b6101ba297ca81945f0986007a5b7c1c516de06ccb468ad4999f18045e04c918ab218046488ab718421a4c2df8ccf18d233ac60681b9176e0d46aaf85bf12ae25848b389151d8a54a40e78c6f18ba0d4451b4ceb83725acc5db4ccf8d26106c2df4c918ab2180464886930b7e333c02881c51656127c3dd955f12ae22ac8b38b151d8a2bf45fb8b8e99bb443c33c4ccfad66127a648c6930b7e01445e0c41b038a2e222acc6930b7e319c5c38d350ab233ac6338b8719ba1564408872f03064e846b98d770efa5a345e0455999ba319c6b98b87141e1a4c2df85c50f9a18046b8881b0d324e4c4ab895d11ca23fc0e08a370ab232cc66c93ff1a360dd490b9219192218ec66781e300fa095266ecc671ae62e1c34985bf19ba06b465996b319d7346c4a1d55f12ae459c4a18ec51aed33765c385bf0f9a35c434c939312ae23940e08a37035a32cc66c8d1b06ea1adc8784cd9ad1a599ca348ceb1aca0314a7c4cd785b2096482249078f76241a2acc55918cd334e327963b1a3635dc8ec839b19fd331e20e87851b7d221e0c287bd0782221a36fc78526261ecc316918a848305ac1af824103551a4e349847d0dbe34d2648c45b0efe341c9dc4c8b879e2cba5e0cbf319d51a4e23e86df170e322c6bb8c6703061a4c6b88c9110320fcc6b9872f0efa2fcc6758bc12741324623e86df0dc211f436f8b8718ce060c6458d770d2635c41fa81ad196632441e787811a3532465f98ceb13de2f02645c47d0dbe2e1c3498d7118ce250e4a183d70839250e40881ad19662fdc675810d270e33e468d48c581ce06a2349c47d0dbe319c5c388c51a361a4c6458d7712061ef47628bff12d2250c6ba4c8b98ce322cb1d841c9917203c6338d750f76576c4ab88ab162a531c67546939a362e1c6b983750d2635dc48187bd07763b146528bff2c0e25a43808d75221e17243ea46939ae61dfc1ba8a0f035a32ccb1d8d750f76576c4ab895d115623fc58a81c1237e33ac51b86931aa9231623e86df170e319c46282c71aee1ef40d68cb302d6193c6ba95db12ae459c98f93aa918b11f436f8b8718ce060c6b988c51aee1cbc3be816b17e64eaa462c47d0dbe2e1c6338791038228dc0d68cb302d62314b56470789b61c1a628c1830b9222d2621d60b25ad3006b3b931e97a32adcb628c0c92072e1c6bb96c51a351e4e637950b18d51cbe5c3841d18cd1b8651b8b870382319a36fc5bf0d7608dc55b87330e5e1b8460689030dbe31a44e5963b07ae31b42dd865b18d60dd43bf81cf146e4ffc3c9935f09e2137c6218c5d175359d4a834793939619143c98c428cb758ec63685bb1396203c3c293970cb62f42370cba90dc12f46b2b8c4297531ccc36f8c691206471c63689cb02d62ea49ff88a5273a51a4b33967517ca031462e8d5318861b0c212934528d52ea651b81cf156d240e4818ab695d301141fa49039fe6240c397873302d631bc3de86df18d2272c1e7939d28d2599c91e81a517ca031462e9675077e137c93e8c42920731bc36f8c69181a3b140e896c512d230cc5fc910f073657dc63646e19866074455b46df956e1cbc55b86e103722edc0b586df18de1e4440891a68dbf1b8436f8c6d156e06e45db85bb120631ac3be8ff3079e272cb4696670f262f9462e84c11885240e3708ab70f1f06e45db86fd879e5a4a370cab7181a1ccc3708ff310220f5c5e0810d270e2f92370cc0d0dbe31b43088c6b0efe0dd40ae85750f7616ec4e585d118de52a441a8ca5039e25944b5896f146e23fc44d834f03e61b845e596b725b62f943498c428dc318ecaa4824f1886454421f843d1c6a236a308c9cb10321b841eb86108dc3206460685750f7616ec63794a9106a1e044b2896912d6133c887889b07ea27bcb5b87d517961a54b6146df8cea2ada303c18b0232007a146c77d2cb109161f49692846f071437e828d0d7616fc12281c5175255d45c489a1046e16f4af48b7b09be181c3008b8b093e177c9ff80db0d26244405c8b6111a6045c32295a08c0f26841ea880f1192323436f86e10c92462c3038ae90d42185403b4237838a2e2411b8b8e88bf2e3c3de845e846f06cc56a85bd0f1e2cacb4682368f932054b28478f8f7a26841dd878128ca2d8411b869387a61e4a122c28d0b7a16fc34981c510220f5436d88030abe4cac0ab878f0ef6240c3e4954f2ace2e2c42086ab099e091431d94f5198e4d7a349c28d0d262ea60e281b3150a2b52349c6930d760a343468ba9038a117a5e0c5072bfa055c5e0445f8c0216f44d08b2b171e4dec22f83bb03920f4c4b28a37099e2f0691e8a9d81b6130a349c28d0b37071440c81b32d6a2b52146c6ff17a2) (q (ReplayFast.packedGroup 6 0xfac96f925315d62d8c20189f12d1a2bfc16d968d15fe1e24929816b1682204c7d686a104b2197c20c904a8473070c5a085c3165a0c941f581c310062d044118b7113e22cb43c083ad134e175440992df15d602cc17084490472186633392530a1255b439487830d521b5a224caeb165a2d0457f83e304b207d4b51810d202d08e65b88b6308062bac4d388130bba147406d84490ce21fb430c8f191c320ed4adb8fe1098600d438e8e9d047242ba338c8130b621f140d1894b0aa2158c3d5444981b62d8c9b9859d0b42068c0ac8561089219c45be482383862d041f588230eae0e72411c5c3165a208c192c7350ebe0c9458b48238b9e269c40983eb23fa1f144a592e913e1202e3fa94810d7a0ccc5be480383861ece0e58b968097012c047470f94fa2a049d68a8a840b004c10b405d80ba0d72025c04b0882070c0e58b9715fe0ecc3ac8b40838f173c977404b8096023e0e181cb1721012e0e3804a80df578c658404b87d62b34387844107d6070c025968d13e1012e2e1851307d6072c5a08b97165a060c1d487bd275a17547628b1712d225c43af885510f2475c47e88c3072a0e5c23582ed05e60bdc12b809105d253541a189f115d6269c4d189a50b86036c3d480a7032604bc09e812d067a0774143869d16e21e640258079040a023c73d883d00dd1ea608b913300fa4f5c3c9d2752c6518de2e7919680bb159431b805c8e1f0fac38789f08f1f3ac4176470f8882170c1f5881f0386072c5668b9517222e5c5a0878b165a1e24b468aff14120b7c360896912da443c49b87f927261cd45b886a10f5e18ec2a685810e1e0c8c5b184db16f91e2e93592c88e870f649634733a6ca1492397c2ad2b1a0e42389c1b319791106220855a8dff4f5c12646e18f220f7472146df87be1b549dd815705311b561ef89eb01ce158c0d446cf8fc6208a35dc79107ba017a328c69d2421017e401805f100918e640188010ac658f22adc1cb0ca111060e3855b101a110464683eb0c720f7456646398882156c2e181c30c721cd40e58b17165a2d04192c363027e0c921b1cb1706c62cb231cc1c3040237b436d851d02a2203496f81cb162e2bfc57586cf027e0b6c7c34441888203e21c5c3ff0715184e40686a10cae197c48b91a5254111062ad8441101a0f74a9b86130db2055a220c55b0882156c3af92d90d76050cb078157101a1a8496f865f0e2656fc8ab832b037a18e40e586cf95d60dac5964639826a0db41bf8def198a096465f44418d9e1aec3c281c303962e5457f8b2d168225140c187bb0a9a154422087630eaa1ea48c28ded0daa16c48d281a3292218e2220c80d0d424b7c48b8aeb23420dac17984408dab37b42d687b70f0a203433487b30a9a170c2898b411472060cae7872911162df428389570ba64bac5b846cf90a2279a35dc3eb011a2b32351c6e302ae463229dd1a525ad0c9617a890b064a224429d85392d3d1a4e2d081a28c430fac310468d9a5234dc6948d2b1a52136c6984675855a0d0c1c8465b8bea1ba22adc1cb01f2070c5c88b410ab62e5440392d924f62bfc16f81432a2d156e3e6834987d60e82191c0dd222d0bbe26d855a84bf18cc1af415f88da13542e386c10baa060c98f87bd05dd04ee191834907221efc3e0815f02c64ab409d81f904be1d0a308c1f524064862191c183075e0bd488d91c10646242c1a4839102be058c2c487bf0f82182c0fc825f032600b4931405f8f86208a026c16b009a036c02f9675123d15263de85d50a9117c6073913083c31c34499893511ca443c89c81e08b7f174c3bf83750c8a136c8df8425128e254447293f08b37014437f80511a92070c5c3455994ae25a224fc5012a35117e059869d04b20b64141887710fa22ac47192ed162910762b9841a85df25a44b688fd11d2556a120c785264906fe06f9145059d06ae3c096c080a3014461081bf035631b420e963b18de193c5e8839b17f106ae0288c67156e15d461081bf0d2616fc20e81ab181a184463493fd0cb624349a98c6e835710740288c67156e15d461081bf079e09042f88c6f2d2606aa120cc670aea272c1208c6f0f1e06ae1e7816b18ce1a4c2df8c6909d61a649fe89b7121a244c62e9167126e599c98f8a3717ca4a8c0738bcb03560bbc2d793cf0e1909061e7816b2cb60bfc3c4880f272e57442d887cb048110763998051883a01442ac841d037e117c24f963b0b36193c546459b8ab206fc20e839b08bf166c24f85f108be2a322f8c80f0da9166e5c689a10d2616fc24f85f1171e117c5958a971712166c550445f8f162b8422f45f18f0a203c1eb93970cea23243e58bc10ace1b7a2acc1c5083b06fc5c38d35083a334c2f8441d9a6a06fc20e85588ceb0f5c92c45599a3635d45c386930b7e15644a18d708ab3283c34985bf152e35dc4078cc6883b06fc6ba8d35170e15646b888192d6610722accb870d2616fc9c9895711ca070451b8cd908390d4610090ec837f0d440df86ba88bf2a1457e41bf86a206fc22f8559156e19d4636455988be0d440df868d0d9d117e1a881bf0c021a4c2df845f18da31ac63493fd121a459c2ac879318de2edc3de877d1d8a4a5498f92ab253230341d38be518ba1af45b0816b0d451566b1d873288bf0d440df86010d2616fc22f8b8b17122e349fe890d22ce15645c781b30f7a) (ReplayFast.packedGroup 6 0x450222dc7bb21e510a61e98e7e88330f4c9c880e727dd0e3e0258b53172e2d045ca8b1715ae2bfc1df838f02d60f3c12a8051172615fcb2d82f32c9219cc8eb873512d246dc98f881917210e3e99c84830a7220f44ab427f972e2cb44db8b4084ab1cfc11cc5c91d91070e1b489028097070c025421b84fa42ea0fcd2cb1951072e3bf836f0f41058e0ab80dd043625ea09ec0ab0471034e05f85cb2191023e390825480970fac56681cb0c42034cb468b410306012c1d687bd0832284c4b491d7072e097412d839512e2230c4b588ff221e21544d189a50c42034c06d877d0baa56b459694d507e2593c17b82f9011e0b84136826f15d63474a678b630aee4c6c3d085ff0c7e17944a0874f0a26170c0c9813d24c6058c21488fa82771ee4aed40d38832012c3be81cb015f2bfc7dc8b4080971884057968d01a60ba437880af0096072c1f58b9715fe2d041ee86bb075609640a1904881a702bc0e583eb172e2e44b0883a0815f1f1c3d981cb015e0f7c31080db223e0ba420c95ad165a2d0438c877f0752060ca6a88bb117a22fc44b887911fe46fc5b184cb16fa1b7c0d381a90b4259d40ac968116e20d342cd80d3071e0322057c2e9083218840e589a5134656b45968b4115fe1dfc1d4818304b23144a6a8b95117622f445f887f112e22ac472885510f2224c47f8611162a0e4409d91bf0b12164c3e087bf05ee2c5c5b181f7015e2df406480dd22622dc2064c0b3134102be20c877f237e2d8c4d189a505d21b0c15682b103f20324057853708b612dc3b58e5d09aa2dc2057c4190efe0ba448d87a10c82498c41b80af10de064cb21827e83ef07dc4a149a18d3a0a0a3e3c1cb07d62e5c5c887c724020e823e3cb4115fe096416a8183165a0ea420c877f2b5a268c4d2804b07d60fc445d88bd117e225c455885510f2224c47f964b072204ec5ca82f3162e20241f08b710166503c141827f025e1a540ee96b10c0252b43ce43778d7e1f1a09dc41906ee0eac3bf82f5223204ec8e04719965a2d0458b83030e31250e0b1834e9277052c2e595b491ab062c25642eda4322354176492989b655a248dc36f2462558a481c5c3027e47c247cc2df23ea1b048f9454189a615022c3c0b70b0d024e409809290170f7453b478d865e458a3c5c27b1ca10d2eb0e834a8ec30fac4f846db87a61b6a3acc00512510afe01782be85b70ff416d474d8656463a120c80f04811b4e2e18b5c8d9b0144619404b8f2a012a2fdc6d30d9a1b640ab85fa87f30fe448d47038b6e1c0a25cc5c109711c362bd88f88db75a34b6a45278c3e149a33ec4dd0672397231cc55f0f1a4a7a302d2610dd117860a580e28b0f141c8a5455b88da279a20cc04b0ab502363c087bd112e22ac8b3834f072e023425e42db8bda17e416d436387be1b6c06d8638864b029cabf425f87fa0ffc49c423d8bc2474a092c6bd03e60ab2046c1f304ae5702025c1250396070c0258b87134e023411e81c303962bfc1f58acd04be2e5c1d9857f0a2a17744f887cd0b921ee4405896923ae443c755873506c62cb43c4816b12862d040c1832507290d8e0e181cb15fe0fac566825f172e0ecc3dc89f1101625a48eb8b151681097e2bf89a7269620343c287610eca1d4c8c28a6c811b072c0e189a700962e1c092808d047b47e45ca408d8396070c1f58acd024a02345cb8b410f7a060c4f8968d08322cb406d89a3134a012c5c385c9259226844e593ad12d225b442a91d7221e23a41cb83951a3a19f417c86050e9a24ec482823d023a029c0c9812f2cfe19e45b8423d8a0e14242808b7116c62df436392e2824b012c0e581c307d6023c56689f1170e269c092968d16822bfc1d5823d0eb22e5a11ec16b22f65a343c485150bba0f74b47924d0352097c06a80dd12a21ba411e965a824b072c0e18b2d024a2e5c2c38363162d161e0e581c3275a2d021b1c08f0396070c0928b97165a2d041d887810396070c4d383eb13e22b340c187bd1d8a25a44b6885523ae24dc1cb8363172a14bc097814b05d2503c5b895f516c6161c5be84fb08e24fec9e0917b23dd161e35f842509b6472c38685872dbd0d8e2e4878a824b1e140e181cb165a15fc4d383eb13e22b340478a0915fe0b7c1d78a0f06c608044858b950b920fc445d88bd11ca443c481812516e24e4c5a04903972a1cd48c48b40824b172c28a85dd27d639748ce818b024a2d8c2d991eb0aca11ac5be84231205283e0e581c3134e1e142bf8e91100e2e5459683eb159a27c45048aff075e31445a04a0981b60f7c0d389638b425a12103c16d040e0d72339c5c912c5083610686728ec315fc3b0865f0f5527ae0ab85d92985279e268928e9397070c4dbd3ad162d26862e4915292a315fc3b2967a92971cd48ce4945882214c20a3c765227e051c4b349438f1215fca5a42cb9be20b2a49ac4c702ad24ce2af8322923f34f412c8cf2922f45049f6490b8afe1d7490549038d8656e2445c7891d2110c6282843090ef1a0c359483da2ce49c2411c15727b1200e2e992ea8daf4f14295404b8096156a354d63305951a9635e83328893327c9d68c9888831a94ac140f9a35641c2025c04b01f110661d883ad1a150c96179805c85b704041ff933b02ad08e60598a928097012c22083490396070c1f5882304720b6c3af839c85b71e245b888130a3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x191c99e888492ff07140e0822b15060fcc34d85c915362a2c4bf8b7b2bba01444ae867d0b9623fc54892cb15021e4422193bb22fe05ac95f86e1031a06a457e832d00ae56d400f4c3b87320bcc75f4a83838a1a6c2e48a9b15162decaee805112ba19f447f8a912596566c54044e9950613a20e1c77f0385215e23688568cc7198cae848018286200242bc5c70166503c34e885698671eec0c188b89843100c09a95c30da530362019076980342fc7a2826d21092fe61cd8c7e97cb3aa40bd90a4971f012c3c48b8f0f5d05c62b68959151a144c212817126010156164953300aa02223fbc7f50fee1ee43de87811a1d2f463de839686d70dac1f84aa180962ab45508aaa96f71cf45bd4a87950e012c5264bcb82ee503a5e0c5d525f52ede3cc84a6971f05ac39a832d0ff20d6c4ab83d922ce4c7c57a4b8d966e3b145914a898b822a341ac89610c7623d4945846286b30d645464a85950a2a220bacf8f02ea3a925c5cec72bd52e26b358e6a970f2cdc1dd8b2296f753148f04b6f969a19f45a54299a7760a625b0c7bd18012d7633e8bb096571dfc9254b1797ca19f45ef4afd86560d6a570c32b1d7d2b5635f84e30fb1115634c845495430dbc1d695709073557c9228d248ab720e42ad456d8ada1cf42e087329527166c3664a8d8b82470a4acc5c10e7a15b44ac45598ada1562542ca8504e609c479f4a89a0fa3c3413e8fd4950b402413a8ef294db179c5364a7d897e31c2536c5ef0d71134626884e509a6350252fcb5306ea344252bc039024127ce48d8116911b1d844f9888c926b001405f47538afe1d4c3d547fd87fa0ffc49a460f8c1e1ff251bc00f0605283e1e6826293e7073c54744d19a8613446a347fda39a1ff24f8cb01038a2fa24f3cb97038231da4e5d249235d08161028942903b002c40e47fda9ea1ff24dbc1c5145d22364468a8e934b1684b5e49a380962aea4d0cd4b009631c231acce100962f9a102c635040a09824b1c61522dd224e2fc83ff0d46224a4a6c62d0dd61b9c725868b252245ba4a1d60b0ff92006b058800928330ec49cc1d1157d246e009800d0111245e3c4917891ef1774b454633849e18ccb1248c592a60d72450c03f008e12aa2aac5550b521ff2449c3fd127121de6888ce103ea332a437c56b1141216e12c8aa6907b2f7412c8c18904f30bc6168c3126ce1b323a4c6952bd50ec63a494d318560ec46014749983230f41dd8c04875f1d241d78bdb07522f623a4cc1917ba0edc60243b38e92209c1d583b31855209e5ed83ad17dd0ebe1d583af18051dc63b886bf0d822f8a25bc8270d8212da413cd6f0d8633ca3e3cd3d1a460edc67947adab122af23b8cc7d17de1b0c632474997ba30641df8c3c8e4334e412c8cee86b31cf41ac44558b8a57aa221c44308a91c3e5ba8ad12a162cea37cc2611095165619b833522a916362f585f50d6515663be87b913e509ae8a48de9094d076e0ed8def04d637f22a4c5c3104e23dc765885b12ba064c2ca91c288ff04d428981830b924e4c4ab89611172216447a819308fe1b4a296cec507761562224c09729e504ce09982310d3a357a099c69b0d3e356a029c4a7094a16bc43b40078096001c1d18bff19f5001e1ce800707460114296815100a604cc0d696b30892110c3e480050f3e32d416c8f928a5b0e741d18045000e57cc224c053035a5acc64f8cb719761df47dc96510f3d001e1ce80530266001c0a883a3008a070438781ad000a11247d18367165e0fd47c982d913dd001e029839d0746011474286f9008a04cc7d1858d080e463c003804329e6382a003c0452006001c3f390f104f24292221c1ad088512de35f8ce8881b06b465d427f880e4a9212acee304f63e4a057c2771d59014e0298b1680e72ffc1d1405380a61f1c5cb827f015e2e4c5a087bd04fe0e8c00287c90c9e2e4457f807315ae56f48c140af96821df4057968d079a2b5c1e08e1b04aa01145ca438f8bd61dc2193c12f281d03860ef837b064d014e51c81af00a62dc451c87c715ae03841c784b717250e3e58b87c7172e1df41c78051081a1eb4390438f972e1df42e38b170f8e173413f8b41015e0f3c8bf818329a24eec2d880e708522df4575854903be0b8c2968b9081c32b5c0298b7114721f1c5cb8b950f7219e44b088e31a4a2df413f83cf02d623141c74053947206bc51c87c715ae03840298b95096f193c13f405381562c5c3e384b700a204fc3a48053168112de3e3857f0b9609fc1e784b681c328e45c980e1172a173c5cb877d162e1f1c13f80af16820f3c8bf94d1277616c4073842916fa2bac0ef82e30a5a2e444a686bf09c6191c902452d902e539c7f640e1972e1df40558b17134e1f1c2e482550e7e0e9c3fc896111ea466402885cb277620f4596816b015e2d040d480e10852014c20a8cc3025e4d442b3852c907b0cfc13f47c780962d4a3e0c7c117361a7c5b947c18d361a745bb47bf8e924d645cf47b3958e4ce456e475d861e3c4a3a3c1af15011c8658b81c316591c3e3878a9e8e3306bc54f4449889232ea37cc37d28ad152626a85488d771d740a846738df2485a310c81925bd184609781350e8e01422f2c16b079e1e248be93bb122e0d6a2c9c963273d16367d1918f219514de26d85790f021afc212858c899713f431c8824896f05acb2d93ed2776) (ReplayFast.packedGroup 6 0x18044d58a0915b5065e2e48197132e2b2c9ff86d506c62cf405c84df1676177c470819a832f57dc20d8961122a177c26784df032e2a7436f419795a257a456941678b922d045c88ad703061eecaee895712c222ac471816715fe096458a8399165a064617992be82cf269c9ff86d506c62df405c819b16e103460d9818102160fcc2e4811301562d045c88b93050a1eec34d95dd12ae25844af885d112e22ac471893701a22cb40b0877f0772584c1cb80c504ae0b3c16486bd0dc607cc5be834f03361c1c1b98b7116c62bac28293cc81a31724085811316822e44aee895711561a6c3dd8285172606041f980ab0f22034412b82bf07320e5c17981971d7e0d5c57582e50c8e3d6ca558f5881a30fcc068952d16f903462e48b412bba257c49b887b12c2238c4ab869b0f76269c0c085d707e6066c5b880d109b62d8c67e867d00a2144c3e788b9032212c40ee82e515d654cc1ed816727b10776143870903ba18ec323931915d503465a095dd12be24dc34d83f301a2031416795330d7a277c57540d1968257744af89370d36269c1f9847501a207841728aeb07b63afc101816706521bfa0f0c1e10e221af432381f915d511d634d82cf2a661af457582e503c1066e05984d508da11d2085c113015613a40cd94c702162d1456d8b0307ae54c408693871661042e2e4810b16862b2c579869b175e0b6406280dd167a1b0c26f81e08217042c56c8b0107ae54c40869387165d042e2b985c92bee258448a85df09be042ca658c5082172b140858afa83372d0456b83d72a622ebc59680db03364e1c57f44e9822606cca63828596822e4457f83bd18a1044e0558113038a0a12209c50702450fbe19b8335065224821c6d547165d0d8e1ea8fe50dbd0a1614281ad2c4232e2142ca191a7636046be828519e20b6412c81ad19720f5c08693ff18ba348495f880b065601f49ee428587aa06b465c86df01b6130c7f28035007a59ac05c81331cd5041e1ea81071d7e07e417f86a2820f172c0834113838a044c1f7838d0d3e044c40885c90156060c3dd828506c6214c4ab940f0fae516409781350e6a104c0284363902222ac1b18cef035a2c5465b95311a3d0d8e1b184bf835a32da142c7bb03060e3434f80b30b9206b425f83a707aa0f441eb879f19320964b26815d06ea1dfc45888b31156477443d885912ae0bcc142940f0fae0774b7344bfaa4a044a209d3992736466a1c6c0ab02260e340d69621196d0e361f7857b10a220443dd81ad071a141c4209525074e0f441eb8c990f3e05741ba877f162a09644578ecb11364784595805103ea19f45388ca9263a32c42e9842511f6048c6fa438dac4232aa091d52b0a95044e055811308fa02cc34f86b7024634e45008b7b00a206b464f93ff029639ac01a807d1e660e146644123822611f435b812305df060c34f80b308fa0fccaaf896110b2503c09781771cd63ccc870812b071a0ca40de4123830611f435b869f2abe258442c940f02ee43c2089c0ab0bb6048c69b8d39140234bc34d8b7b00a214542e581ad193e0f5c08941f98f22080cae9921a824702ac0c187bb024635746bd8a1728b20f5c9ff80b92bb63f944ab8cef0e4222ac1cc8b1505e64afc68f41238bb606b4091841307e6278402885150b9607e450a84bf02274ffc05c814b082a178454185330aa2014c19b81a9022601220fcc9e100a219f41f981ad0f76060c34d95db12ae25844ae895f1156235c47f887b126e0bbc27481f9021a18c496589ff19b64ffc16c825902960a0c0c88f768c6325fc68a44e98b9619f41f9879109d2120445294690dc202e420a85af0b622332274cca91912191416c82590e121c4449483990d7a133c65882f323da49a2177c8ff0b9657a40ab82ef03f24ffc24ac0b91fc907e60fc8c9885df15ecb468ca91962191426d82ef241e321c0bd83db0aa21e8a209c1ad13c20144a638413142a12fc9ff939b0bc1104e0c185c907ea0e9c1eb88b51911048e35b8133141632ac9ff89e10016003402891ef1cd601f401a80390db61be2083c4130eda4644299832b2a7502ae08393b3020e02ac23e80bf092a048c40880b30b8e13a42e88573039236a451681830f76557cb2a8a6912ae28c43188a3489d320440598b4108862fdca9883d715fe20046368b2c892b041c24a812382462e5224ac1070156125451d8a39083a28b224ac107092a07245c84495910a041e05580b308fa02fc08381c1102207142218bf72a622a2c1eb8a79100231b45404107815602cc23e80bf0d6e070411981c504561a6454581832abe25847998859179502ae2748811153602ac516845d14460f5c5fb9531021a289c9c38a2a81572a6c2748c6b039202ac4088b4108860f5c5fb9531175e041c57f8801165a1254636c259076e3c1a635c1c916e12a6e27481c1038a204454d8a8b08860f5c5fb953114f220045408c6984b231761ba83b720bd2a0e2e59580820f1b64083932a8c6330cc235863092ff2c5467144e9846613a44bf8a83147e28e451e8a2d0b921a6c2b995f70f7625844af891510f6177c0d991bd09be288c5188a350cfa17c411b8a2711e20b6412c819105052a0e44281c9172922160e4869b0b920bac0558b41134e2e4caee895f088621ec49b83d705060a1c12c81dd15fe1b5414c8b7d09c624a43888b630c76)) (q (ReplayFast.packedGroup 6 0x54a4a368ab31cba2ac2143c2871a9d0afe60c81c9150d0a8e44689b7149d0a1e0258c74840b0dd483541f982863eb42b1894282e716ec0b941e18d36096416c90532a5642ea0eec69f0b8a1f5a0ebd1bd180d065e2dd8d9b2bed06460e48a6482cf0edc62840ff951a0142068c25905a6509c823821d2025002634b800881571cd439e893b00a1014e05580d100a62afc5fc8bbf01fe20441eb8c2917ee54c45f6810d18d2305207fc3d71852276c11593ff01fe2fb4086825918ba305495f880b0656046603e8e6281ff276c9ff8c7b02320d8c34e80b918b1014e06880ab00a62ae455e8aa3155a15cc07f8abb10220f5c5568bf72a622a9c4009387155503fe2dd95f70836258455989150bbe46f427a84df15622884071d1bb1569014e06880ab00a6038cb108bbc81c7014c06880ab01c658845d640e3ad125884ace8811174e2eac12c8375076e581ca92906b005e050c1028e6f207d014e06880ab00a6308c5d68c27137a30942dd869b039e29349ff811917b60b644fd8c1b01c61cd439e8051029615f44a240e38aea1f444b0891527fa33f460e405381a202ac02989d918f22ef463995f70aea16ec4b0841b122a315c0e785df237a297426f8c4927fe2ea463140538f76034405585db0af603fc2dd81cf02ce06444eb8bbb27fe0f5c0cb8be9021a096400081d700a2052c07187d512c224542ef84cf00a61adc7bf817720c9014e0a585cb01722a0c20a805281c71a5434f8c550b9602e4071841509561544b5c41d78b7615ec39e91c311e225840bb891511ea0d642ef8521099e10fc623807f1511065e4eb93ff02320d8c34f80b918a906460e781670b7615ec18687ef0d3657dc20d896112be245443d85df237a133c26f8197032201440cd83d7021a075c12c82d90506029c82686b7023a19f406e8c4083af2c5c5f0419b96ba2eca0c8c57b0b7657dc4b089150bbe257c43d895d11fe23d434d87bb0e7a1f3c0c88521261a05dc09b825905b20d64140864103ae4c1c88a4197832e046436f4197976657a45da41918b7615ec1f591b90e7a1f3c2908177026e0d643208705222a581c46388b70795059e2dd857b14b6290cafb841b12ae25844ae8a5310fe245447f85df237a137c5288a550cfa1b5489895d500a2291c06286bd2372096416c82af149607cc37040ff93a231c45dc869b07ae4eec07f93ff001a04641308be704b20b6462e8c0f257e202c19593d727b903fe1eb8c710d361eec52c82eb02ce04345f3825918ba303c95f832b01fd059e52c83d718e2274414c86d518be138c0b38c6702964fa47c481772135059e3e7817706b212e43238c0f1e6a2f3208cc6db01b60d8c01ec07d098600f45c440d18156034455c8abd157e2ab42dd81850f76046455d88110aba5a2455383bd2c96543445988ab156624544ab8507151a1f5402886950cfa1c9c55886d928da2ad208cc1850ae616ecafb841b12ae2584559855d115624542ef84df156a57a45538113877a592a068c0ab01a2525a083c67d00a1034605580d10372308a068c0d10156041c0dc88110f7606140ad85db2d122f9c12c83bd072e22cc4308199018a033462f85010db24ccca90811d098615542ce85ad2b6d041e08381b918e5041e0dc8c710d36041c5f38259077a0b64b038375181e0f44824952b214d041e0dc8c710d361eec1ea94c70232041c6078375077212e48708c670d6e287c33e8c452ac2191486f41078226041c633411998e22f341c282e50c8e427c84e8a1f1259044e39e85c123861f3c4ae817711fe0d64986863b0c8a2f3498a80831889041e1ea8ebf07b6080c5708107065a0ca42a8824d049e518c298410b8b8a38ca068c0ab0372087a055c11301a202ac6c6962115b902ae08980d1172a2e7c2b985bd168e02ac1f5830d1736042c56e83d702322c14086825905b2412482383b716664afc405832d06560ca410c90511eee3f2c1c388452c8504664d693ff07ae2e6c7f286d5014e02e45c187c116ee137c9fe846d26dd042e0898d8d01a3044c05580d10232042cb108aca8217042c08c968902ce588456d41678f76060c40885c92a4a0e9c1e883d7158a07e4a8688b311562b4448a89570a0e2a343ea80510d2a19f43938acf0db251b456941198366042e5c9810b2c422b5a085cb410f76060c408968915fe09641de8397115e22cc44d886102165674596410b90a21c6cb098aeb018a03345be85010db25484394872708ee183a068c5c9022602ac0688167032e042c4d48b4317322b6458093ff03061eec2b9811916fe0644459891528da54a45b28cfd16e5064612c8183162a0e640c88b2e823326a49ff96672a0e2cbc08c83b72a1a2dca085c0ab0226042c0688167032e0fcc34d81dd168a26ac56d8b0303364ffc086825905b2159c300904d0bc21ada0eec69b0b9215cc0cd899715962bcc9ff810d05b227ec59c8cfd0d6e2cec853904d016613ac1518f1d216604447ad419b8b921eecafb841b12ae25844558915237a177c26f81dd033607840fc828581ba0c8c2b081a883f32b1458a8ac883c32c9c58a8af883bb1e440cd9667131a2b445678cfd2262540c970895305f9066e0ab8ad316be2db467e93fe832f066c0cb89a916862b649ff81830f761b549ce939f06c62dfc2a885a127c202e40288b730a2629a20cdc5670ae6) (ReplayFast.packedGroup 6 0x443c75587352bd6475c42a83bb030607142968bd113520bcc12c827513de2c040c9812f04660cf414c81e30db5075e2dd929d05862aac2ba95f7083605cc0cb89611812302c525891501ba44c40eb42c3a53a16ec09d81c9038a2d844b08a2b132a27bc5788915247a1b6c8de807d03c63b94592408180a602b4029808103f631f2040c053010211d459a40818b76014c0408ac12bee15d44b0841b032e05cc48a8c5b14c231948de8471233e3132040c7bb00a602040e295db12ae22ac58a96b5160d02063dd85bb07e607240e28a41135e48f4aed895712c222ac48a8b15237a2c1c5b5939d0db63f942c080810ac219b40208464846f2b340298237087e2d5211bc2930f7616ec11b83b1180a20d43c0896912de51948878915185a4e4c617867d0d9a37ac27a82c2846f08dc0e28b22846f1eec2dd87811d8a0eec0e28a9712de519448a853b0ad22dbc11b453b8b7651941dccb4d0a762d2a149cc3d038a2d6a0f0c1e105260ee4250d42119410ee602984a10771162661581b319450a4e0f08053015a16242eb824984920a4a2ebc5730f7616ec20d929d02e657dc4ab896122ce2454a859299237a325464b86bd2baa324a2c4c5891d8a25a488795f70e2631e22c4d4231935078602981e10b1217165a181c5184916262dd84a116921ee45a2877d0ae61a6caf5895712c2459c48a87f1237a177c35e84cf25721b0425ccb3d15e644bc59c44a1852e124480387b90aea16ec3c0869b2bd6255c4b0895d22ce245447f87f10ce6177a248c1c5184d0a5e0e28c2a83c30a5c029881b03c22c8c5978b3507ea594c4f741e1852e014c40d83a103c22e743c083f513de3ee455d41e1ad6a0fd40f089ee88eb071460b443f838a30da14bc05310360e84b5a8297165e57dc0e28957182e58dc5ec4297838a073c14b8a5b148e298452e82d9078a10fa14bc575038a05742dd85d107ea0e9c4f784750f023b140ce896912d625bc2c8910f1136236c75595f72abe108c63c8c5506460dd46528b2b0dd6581c31d82971cf111d663e8adf190110fe1ba960687b7162c2c48e2687a31d8c99442c78096074455d421d86462ad20ffcbbb032e290a0b3cf8d2162147c85c405382ce0e84029880f03fe553cb10838b043a184c1e8832d0cc508761d081ff2c4208741d0805303fe553cb1085c502ce0b1c53883db15722cb457f8ad703ea06bc12c82d3202628e4a4884911eae03345be43db858e29c4029954f0b8a1e14996880f1d3e1e7c12c82d305e3411c0bd81771d1651447bb42c780a6553c2e2880f058e29c417881b30aba216c5558aa71ebe0b4ca4884911eae033455a42f1958a0964a8a42c780a6553c2e284a1038a06e45d58ba706e20964169904683ff07fc23a821d85e219ba0ffc3a100a60b1c21f83a102ce11d42eb879f03fe2ae45ca8b2d17222bac2e481830d360edc10e8735120d07fe25c8a7d0bae1e7c029880f1d3e014453885c10f761a6c10e87350fae255c45581ff0226326210ec053101e175c3cf825926261a842c08d9d07b6050c514896320ca406410e8fd287b7014c40792d718860f6c3e5919489b7110c26d8ab8887f0e84029880f2b360e84029880f1d3e01442db81670c1e11d421f84a1049206e40e282e517562e9c1b883b72c0d18c656c817315a5183e1d085d7a992014a2e9c5a10aa25a122e2c80d0286310a2d1c1f504b240722aac80d1d3d13a627884df09d22d2a29dc1c90bbe28bc26f84e9a3762d3a161ca4f09be46ec618416782ce0e841e882c300a5044e0c2811289c71d942bf896689b7087c5dc43db87b62e545c88e1715fd0f6e3cf825914fa0f6c25cc14518e90f6e34d8e0c87870c8c37443bd8aba0dce2d18359839e071452142f1877206e41ed429395b206cc55d4249837207145dd423d838a30620b3c1670742014c4078785047a34ec5ca8d2118ea0ef467881ad19724e5c1eb960b270d08f611e866f047a092439a880f1d3e01442e087bb2312255c4b088ab11ea0a4c55c8b2d077a0bc2149c80f1d3e01444f68c0f077a07fa11ec2490ec61cd44078e9f00a217043c28e4126e64e5c3db87d312ae258445588f50a4a08f46118135168108f63c2880f272e1edc1eb8e9f00a20a4c09a89a7165a08f4178cb1515fd0a4e1eb8785101e4e5c60783bd2c164e1c5f34249901e3a7c028931306b20ef41b9866f04922ae457f8b2d17222b5c1e18c508493092464c81ad181d09262e081ff12ae577453e41ff8f7622ac0ff8be705e22ee20ffc8ab162a59820b3c3a100a6092439a87550ec611d40b3814183fe05020b3c80f1d3e01442db856905260ee4407918912c224542ef84cf298e12e40b342938b6e15a40e284db121e443c8c4829289b71e144078e410bbe0f2c26784b98cd217ec39444758742260402942498742014c4078e9f00a216dc3c28e4126260d64350863b0cba19941b983bd04920ee421fc1670283050455f43b9955a06cc565416782ce06140d98abb15562a9c1dc88b482cf2b145518ad902ce2b22124c24903ff07140ff42498ad216dc1e58913126e243c12481c5137a306c6128bdb0a7613c434d82d90e150f6e0e28bac879707140dc85df177613c45d84249a21e0714afb8248877b1e14407932507aa055c3244373901e4e6a1b1c78510860d645a584f116a90d6640692de85fb))) (q (q (ReplayFast.packedGroup 6 0xb6417582e514b229e4539813b2546255c9a9943080af015c4e88a5901f608c614c800b001a08c40cbc95712be459c49b8ec515aa303cb188c5e81f704347338be680af04ec5b0895712be459c49b8ec5286205ac3c4917d06be06a47348afd00ae08dc028808101ce0b1407d81c1026a2a5435f8f8e81f728e456a8b7c8103598c57f404987e61a6c0148053032e04ec5b0808112ae2584172916711ea3b1407d8cdb198201240b5878922fa4574028917b046d03eeb4689ff01f501263dc85d515fe058c66d8cc108fe1b4c0b583550f1201f40f18ce508022bf42158048832f0fcc34d802913a248f4005800d032e25a48878231abba16d42e0895100a1065e4e88ec5263e03ec5f3408187e61a6c014813b16c2255c8b38ec50102004424089fe81030fcc014805301f6336c040816b28d245f4028917b01aa254207dc3f32d1a0a6436d80db165a00f601e8fe481030fcc57f8cdb026a05ac3c4966715fa1bac25b8f8e80530204014894100962d62014c081046202040a080530052206c04081ff031203ec5fc8abf0efa08ac0cb8389a2fe5a340bf8bf3045903ee5b096b5045900a604081410102014c0c481ff005203ec0cbc1972055096e1158a3f03922afa0cbd31f0d82096416c83bf16c225a44b69607182a475c440867481f70204014805303fe06241f980fb0aa2065c12d80510eca0e240e2822b13b6164a1c4cabf135a072414c8a3f02963f94020853084b71ef42b485b704b607141158c1513b648f406d87810776130c161c4cf12c9096e2db85690f7a2afc59981c90f020eec51f946512ca036c36d96cb16d1065e086819681f707fc0c48e69034a06a42d080c501f64e7407380e50456055c5c189512d92014207dcfad032d00a602981ff03121e240b583cf1cd245f41af81a90052015c07d823700a107fe64181c5174503ee0b583cf03520314b6480fb032f3a1c1164189985207145a340fb82d60f3c0d4968d01ce08ac5c1408181f6020409b817383a210fa09bc9a316a9020607d85c501f608cc04082492d1a05ac7d689f1079e04dc1df8895010203ec12483cf026e014c40d82330f7216ec0b5917f2d1a596c0bf89f11f5a0bcc19483bf072a22ac4ab95eb1cfa399a07dc173010204dc0c480fb1aad06262dd8189155a06e40e7869b175a2934af594692d1a599c4ab80c517b620b460f41898f7207140d981c9159628b4aed94692d1a599c4ab80c515e620b459e4173810206243c481370f72014c0b983eb00960eb440f81d303a2222c5108ab70ad2106c5598197263e51543fa8aa72bde2ad20cbc5bb12d225bc88789151d5646f439a8927156105ce09b81972bee255c8b381fb04b605cc2ae81fe84b714e42ba927107822a8a0b9c5bb2bee258448a91bd12ae459c98f841b02e6096c0dc83cb174e2ecc8d68bb484b72acc5538ab1235a2ad20fdc5bb2bee258448a91bd12ae459c98f87b90ba206cc0c181c503922b145678a2303f614d429c88b90fe211ac35e86bf25e62b4a0fdc41b0c6246b45684197810206243c48795026e0c340b582c3079e45f40d48e692cb60d7c014805705e60ca411b80510a2615a412d95f7032e05cc4ab9167263e09740fd8a4684bb5a34b338be284b707240e2841b22fe05fc0b583cf03521ee419f85bb0ba257dc5b0817312ae22ac619839904b6097423788a7071206f449f86b70856289c0738a3488570f3c05c8480858702040c48789026e16ec029881f05862abc0e78a4f2d1a2f7498f896912de443c48a8eab237a1cd44938c2c858716ec0e281c9171e28bc2c0968d16962bd4b1c91bc846f27ac4a84189826e014c40d818901f61ee42dd8d57046e1a6caf5895722ce532c949423789222d120c4c053103604dc3dc808107420624b5994592bee15cc4ab841b032e459ca85931f25321c3c3188a232bde2b120c4c137010215d40dc81c5039e08dc02882b703122ef215bc7b92a26256211bc1c50aea106c2dd81b9046e595c0cd42378102014c40d96b283f7039c52a418994ba05ccb338c62826f014c09b8c7d00a607ec09bc053026e012c0c4413780a604dc11b808100a60adc05695f712ae22ac3c487bb02d60f3c1ad82f322fe05fc1cc825905862b0458381c92d1a2902161c1c5039e29849ce8bee856f014c14942378102014c14980ad02d60f3c11b8ac1174207242b98a4102e6599c5c242378aea07140e781a914c203740b98c6481f7012c07d418983a22b02040c34900a602040c48589094216ec0758c03175a1a6c5c583c681d706cc0754189826e17143dc85bb0312300c3c0869b2bd6255c4b09167122a267c88887f1237a307c5ed86bd1836039c22b81e1856e2ab20c4c189038a2c820c4c7810f7216ec09d81c912ae25848b38915133e44443f891bd038a2cf435e8b39145a13fc25c4137985607145a4408183c208dc04081370312092215dd4991775075e0d9945a831304dc94e818905762aaa0c4c1b328b904de0eb8b2f0b763b144b4910f1d561cd4af5896f122a25ac44d865507761e043dd85d10586274c4ea8abb2abe1a5c2ba81cf18aa259452d846500a2144c5e0842306463184a3684af085a10ac62389010e7205fc0c4818710624e7c09b8be90a465adc2008865179d11964eb857f0bc219f491e8c4707e651b43d7893318c10b0e2dd8ec512d2) (ReplayFast.packedGroup 6 0x714072818303660fac3dd85bb061a262c4c48adb0efa15cc0e48a23027601440b68ad3028a2434487891122ce443c469929b2bca57acaaf86bd09661b1c36287370e761a5456889050a0e19f445188c70e4a2b3c31d84d926be48cc223838700ca10220b6c6dd037e127a0a2d52928da2b4433e8ace827715cc2dd85d10a262a344ab896122ce22e448a929b08d6177c24f84b115a503960d981c5158a3efc56d403d805a0f3c0b581a922fa39a401e814505b65a3414c80e501ce05b42dd81cf14ba295415b805123de55dc528965528da04ec529416d8b762af45108ab50ae6138441c85df02762aca0a2c03d22fe05fc0b583cf005a043407b8049028a2362024c3bf04b2596482f877b02ee01220a2d17f0b620f3c8be823506aa16ec5f5825d056e01444388bdf2caa51b409d8be081ef2a9c1468abc807b45fc0bf816b079e39a48be81a9005a00f416d968d0532039407381c50f7616ec0e48a3d146a03dc02891ef2aee28c4b2a946d146604ee48780ab221e579207bc5690a2616ec2e88a3d146a2a344ab896122ce22e448a929b0962177a01ec1c5079e04343dd803d077e30447dc8e6723ae1df416b8969147a5204b338b80807b45fc2d783cf22fa1eec58182690392289c1aa803d00a221c457b965515f210ac2839596807b599c57d857322fe16bc0bf83cf22fa144c546873d14d2258457c842b0e0500b62dd8819122e5acc44580510a2615a453a802d007a06e45d88ba72caa09645d98359174e2064283812320a641ac1698ba525be1cd40bb8732807b1eec2dd85d115622a9c5519655079206140898ab30aba596445991d70a0e151448a8861120225a40cc946d08d61fd40628ab50d7a1322016c569038a06cc40c87bb0b7600b45628c111166475c455891512d2255c2ef87f52bd6133c7fc402d874e5a4a014c029005a34ec014802d050e00a40168b95005200b463a8145005200b401e8d210052014c0168d85077631d40c18ec512d2475c5e88257005200b46be80531b0a31d45b089ef19e208ac014802d14320a6436d80db1fca078c5f8966b098500f6014802d18ea0514014802d18ea35f40298d8516c233c4b46822a805b00a4029802d1a7a014c014802d007a354402bc04b18ed00f6016805300522e5c63b840d005a014c0148b9718ee17246bf87bb0d365774029802918ee255c45581c1153e00f4b5996b51a462c54679403d94360fcc91e80571a462c5401e8cf280af35fc0b5968d2cce3eb467986eb123e12dc5eb402d874200b40148057018729f45c8406f82c2144c0c2856b084a23ecaa5885f096a584a02bc02d005219bc029806f103600b43dc85d50052015c07b8ab9177231cc0ad80c3078206143be857b2a1606d44ab896b12de296422a95dd151a2184629858500a2066433e88fb018a31142118425222e317a07bc0570276255c8b38ec501f603dc64c40fba2ce542ca2c40f7879a04ec4ab91670d3632dc56b929b2572070435e8cb114d6037caf1845724361adc33b406f805a00a4337802d0f7200a402b806f15722ee40ad869b0186255c22a95dd0fa2314c2c285c10e6a01442bf919d12aa19f4622857901ee303c3c08bc10a6e06d42118c5f14b211c427d888681ef0cac1e684e315c208341ab40c3977206141e0815b10ba22ac8b38bd11d8a16e43fa81b504ae303c35e8a59079a03da037c029005a01bc02881830b92015c3dc869b0276255c4b0885d1156459c42c8ec50186060c01483a70782279456b8c9903821e242718a6b01f604bc0a5814915c22bf40c993d902da029c6c940fb8afe1d94b3f85310d6e518c735406f8306015c3dc813b12ae217445591671d8a01bc061cbd10fea1fccb7282570d7a151406183cd088603de16780c501be066465840c3993206b4596406f8276255c8b38ec512be24dc4b088f510b222ac34d81830b92015c3dc85d5074e0f0456b8c9908fe04d44f68789088632ac0c98735018615443d8863b00de1c24172826d1876321a037c6bd0d7e01ba061c789242a596c57e8c8705e60ca4172839904e23d9a02bc05717722f9c74088ad0225015e5b0879e805b0e84014802d172208cc0148c7101865ad46768d370306015c0ce8c8a818700a469b8a1507e648f49dd800b00ae036c7f284c30f3259ac1778d5a80af34dc0c18ced021a09641df8fb9033a417c3bd8b2f02ee05ac024cafd1d1100b6014802d1682308c014813b12be24dc4ab916700a6070454580491a72206c94d96b50d82337a024c0290d361ee402496b519be1b0416c9111255e1fd43848d0b0ef60e9c31d816b01860d6a024c0290d36280402983f3247a012401ec6db01b600f2024ca0107e648f466f86c105b244449578db51a161dec0b5966715fa1bac346807f02e900b601480530092206c34d802d00ae31cc4e88a5901ee27bc5f3819705324e4c3e880ab18a500b61f58195061a03ccb5a80fb03aa2f9c4318869005903ee09d8b6112ae459c7628cef19b64ae4b338ce8809300a402480fb00ae274452c80f713de08c45f340f785d61a6c98f86c104b20efc4b4896d10f2220449b8283056203dc3ec40fb87d6065418680f300ae07544318869205600b634d931f0d8209641df82d912d225b4b038879221e220414182810fa20ab4305802d2c7d015e5b0902a809300a41f9804900ae)) (q (ReplayFast.packedGroup 6 0xf3cb33835522fa307cb4084c1183508d60e2808f0f7216ec5a28af30efa15cc11a8b21078a20d411c896512d225ac267910f11fe57ac33c8695167602ac33e85cb1672161c26c92db24ea2cf457180dd11aa068a11ac3cf2cce0d548be8b3d2d02130459c409f827600a40098d570afe1d94310834b10321e1c108809f28a62f1a09dc2350276004c15f80510026086c1258aac846b04ec1d0801300a200a4047824b155a2d1457982350e7a599c11c83c51641092e0e282b7184d08d63dc8b4515e62cf454682319d8e23ca0f0c1e1043707240e28a2c8277004c014813b183200a40098d330277014440c83f50ad25acc1d389ef02762ab4601883512d225ac887889b2bca5adc39a8621178d04ee40c87b90b7607145908781106a25944b484cf221e5794af586790e6a1a5459d86210d4204ec57142119032222a03ec07d10e5023e1e9808e841b0efc11c409f944a526c04f419183222eaa0eac1bf2a5636eca19821b1e4506fe6968ee91d4500b628387270e52195c3554013802600b402980ac83370f343508e090cae197c17f81010d561c9a03bc8190d421884135807714e1004e1d08013005a00a402983d3011e065e0cb81c5039e29820cbcac103922902009c013074105166ce81079f5a3d7a009c107005a014c0a281c5039e2fbc60b8a6104b20edc0098c8106ea581c0c383f320d654acb0b814308b243c413d8ed2830f043482f4013805220640c3952b2c2e09840a184590246045c009800d0e4614243348088830f00a4029906b06e205dc5ea8f8306724b7a0a2c107005a1eec2dd802900a62cd456089af160e060c0e48259162a0edca868a41116622ac5bc8507122a255c91b87d50e6a1a540a28ba1238a02ac028923d0cfa0fcc5b581230e5651b48298b8504f203747ec94b3023d0516014805310324b7c3508aed027709ac03b4107874200b40148053079e16ec0838575038a073c530966709025a4c6328c810276243c887955f231202ac62d413baa5251b462d8cfd1899041e1e785bb15820724520966709025a4c5c28ba10ae603fc487910f246e557c0558b7881ff54a4a368b7919fa2daa016c02d0741019636591f3290100f628496da805b1eec2dd802900a600b401e806501fe15d40dc8bab0f020eec762896512d225bc1ac84cf221e2454af5955f0d2a2ecc08395fd176a51b40a28bb100a20fb45468bbc820f2eac1dd83e9174e0964b498bbd06ea329482f863b02861c9207fc0650f7616ec5518aab030a0f1c0ce855d12d225bc553910f122a57acaaf8695156657f455a946d15620fb433e80ff157901960e28065036616ec56483bb1d8a25a44b7910f122a57acaaf869515a2072451195fd15a651b456783ed0cfa2b6c5e1805080cb060c0d981c515920674562403d805a00a401e8065020e0f4c0478919039e0f4c5258a5d12ea3b1414c935512d202ac887955f14a5041e014802d007a01942dd8107030e073c09d85bb149629745238ec51ec232944b484cf0c76443c3a4872a82770fcc086813b077e0964733905f05ae292c1ba8a5c830f16ec014805302c605d42ba87bb0b760fd41d389ef04b2061c3c08ec512ca25a426791d7221e048c1c895eb20d60d0c34a817b203a1cac1fb8e94830f09642dd8c131ec24a5426789690246443c829906b2bca57ac169817b0f2e09e45e28e9520f6092c7ec417587e6043409d83bf04b2417c0bd81771d1e3a2401b923c82772f645f583bb1d8a0dd44b4960720be443c13795ea820f019440c8107039e292c5238ec512d225ac887889b2bca5adc39a92df1489041e40c83f5074e27bc12c810701ef09648ff86a125be03dc7d6865704223b14835901d2c3225a2083c8190aea16ec39a87652bca01444b08733122a05dc2ef906b099e048a07bd1ff25be3eb4a8a8bc480cb16ec5558ec512d225bc88789152abe2acc03283d3011e4cd45108ab509c251b46f58107156101965558ec512d2443caaf8ab32bca1cd44b78915130e1eec2dd8aa7033a05fc0328abd0ae63d8454680ab099e014433e82fd15622ad4279847127f64dac5104065954e2aac40c91ff0d424b7c32b8211154a3eb42d1403d805a00a401e81c526f63ee44f78065011e07249bd8fb913de28ac4b98a3d07763b1414c823912d202ac887955f1465023eb5a80db0db60b6c23484c300fa078c0474065a6f63ee44f7806304d22c0c467823924e248f44b480ab221e557c57c403d805a00a440c96b510321eec0e28183007a0724515819d144d018e1dd83bf15e100f60c183f5074e27bc608819d23ae25a43fb94810d7a0ccc594402d805200b401e806501ee0f3409d81b9177a0adc0288359056e16ec0dc89b3136215d40b68bb5028a2434487891122ce443c469929b2bca57acaaf86bd0d8e1b1439b873b0d2a2ecc0cd89050a0e136446387250c7648cc03184092af50516a369529033504ee3dd85bb15462af407d85730aba24344ab816d2bca2a3455a873505fa014207bc065007a00b419f85bb061a03dc0dc8bbd136a26c44d98ba70efa3d841df82592cb24cdc1ac82b7099e061c4b4896b00a2475c88783912bca57acaaf82f32c8a1cb439d86950d2e2ecc0cd888f0b9602ac26088370b0e2ed431186c9084e18fc31594730c7207cc46240f79546061407b4065807a00b419f80e5079a) (q (ReplayFast.packedGroup 6 0x8e2024c03300821ee416d804900a20f4c0b5917d03520a64b4080c501ce015403581c103ce2a4454a855b0cf101ae51c8b7d10722dc202ac14b0bc21054a9d832d0a6501261e982db0b921ee42ea851313c22a342ac8a3912ae258431d91671866235c94d846b0d7a45f41fa829908322df441c8b710a7a2d8c0358aeb03c64c62020c18300661df45f9808080674ed45c9402d80820024009802900de19bc01680f307d61bc4024805518e62ae45dc8c0f0efa542c0ad8185194a0dd44b5896f2c0e226c430834f0066066202ac02d00921ee42e4818300aa03ec4ab955f0faa51640d6950b17862dc4596896900a257f433e91d716fa2d8c5e884250aee09bc97e8e2307e6385202ac1830b9201243dc8cb715ae3264939837512d2581c8eb910f2bda2f42024c3bb07823262016c7b9079a00b46398ab918462ee4a85815b030a0f0407d896912de255c8eb886107ea557c546839517a20664629805105e6095c06285070cfa172ca9d804900aa047a016c519030617241e687b9005a0f0407d89572abe1f5434a81ad28b247145b8927300a225a41f791d717e2095c5e8402d830617241e6816d02ae1ee465b8ad719621df44f0857b00a201dc03e812f065605240a58ae123da4f646438385005a2154a078193064a32aa016c77d129225a43d0929b0c76192c35e8ca9059e142433e8467025600b203ec18300fa2524887955f246e252c655407d8efa1ee4045919d00fa32aa045c57b0efa1cd4198951d263501f62bd85c901661a7c33c846d12c22164471940f091a05dc2008d670f3901de2bd854f0aa254ec2be835f242a0bcc65481f3190e0e14325806d0f42251c4a4894f1156443c43a83990faa09cc121406f80de31cc6118bb917ce1df40c28bf280df14640c1806f0efa2fcc8d4406f897e2e4a020c029011e014c0b18009002601046398ab918462f9c3be8259266e2fcc4b4817f0b16443c8bf955f181e05d46298375082641aa020c029011e014c0b180090f72004c2e4804100de2d0469c8cdf1a1615ec1e2837524e6488cb0389690c760b4c8878cc90cf21f5403e8d2f0d2a48f4283825c80df00a40098009011e014c0b180410f7201bc6778aff19b60b449aa8ec5247a02ac4b48cdd19c901be1df809e8083023c0b583cf28d245fc8bd8fad07ea45f424080d502fe00ec2cd8041168234e409a856c807701248f7803a8093256c9fa93e100dd010602083bf00922f0c5c9404199de278457f403b8a9e54ec1af832d0652010403f803b0a05010603780b902220104299858303ca5224231406faaae212a033cd110096303a01ecc0f0e8e3262018d6a3202d00b6284803d2b1d00261d08077002600a455c800914b200c46078067066e00b440c96b510322f9c16b8c2317ce09646078145179a19a4b1286330e461ca4a958a6d09f2413c3658c5e80cf296455c88190c421a845e6866706e20b8c033808b1d3100c652c8ab90dfa00b60da8bb8801301dc00989d11572308c01488190f72014c09d8bb9030a002401887350eaa1d8c3b280510a2617041228101005a314c0ee895725fe200c235849f18bd00c600980770012303c55c813b177200a440c80530c421a845e6866706e200c4044878102b6308c1e087b9030a18845e6837123ba0bcc40c86a10cce311403685790cbe18ec4e88c5f00de01442bf834b1d2203e419e87830da204bc016867b2906314a037c3c10f72170403740898a0251c406f937d098610dc0444031979a303c1f48be71b3a40ca004c07700262ae409d8bb90052273c4e68c2304224d240288c4502c21cd40048a7517cd00262b785c10a260f040c2815b0f72175408988af116622ac76588611202255c23d85210a4a06643eb80310262031c06680cb001105869a482111572308c3108bcd14ea2f9c12c82d305e2585c130845913e504ee01489d11846206404796b317ce303c12c813b0eaa1d8c19b8145179a19a4b1286330bde00b4b54414586e20b4c7ee90472a563c6a09dcc2317ce096460788190c421a848ff81451799048e35e86cb0666351a037c1610f02144c2ea806f24dd01de1d0813b08ba04ec009802902460d1c0d681950b922cb43c08ec5269a25a439a910f2bd6557c34a8b710a0e01da091c13b032a00a4009866f035a0f040c0819510321ee4b28879f04b23044a868fb91166475c5b8854510c225a428381990fea048c14d905283371cd4310413b802600a41d0813b0886066c1c98b4083371bf440c818328625ad40ce808082770e842e48013005204ec64f8ad70306066c64c83bb1d8a25a442a91d7221e2f443fc95eb2abe09d439a8cab0c22064a0cdc01300520e8409d8c9f03062b5c4f288190b9208449a48cb3195215bc09a8c210e6632ac39a85070c42066c6438c8905a609645f29053123644f42a5413b90321ee41fa96b3074e27bc04f8b411a1620d44b4896b221e226c3fc96b70e6a1884664409f830630440ce91d712d252043fa86a51a31004e04f8013027608d65d681b9155904ee04f801301d5027e04f805300262d2404f805300260a5a04fc3490026027c59b8013047a027e00981e1013e04ec3dc80130b7600a4029808f02c608d46138aad17b61df42b9824b18060dd41e29607244620d44b282d30c7625a42678bc7221e01f4af5923d0d2a09761f9872a8497) (ReplayFast.packedGroup 6 0x2acc97c8ab7181a2ac2014c7bd07560b54360931f12d225b48eb88811c4e0ac40bf9304802700241cd8acd054600a4009802d0082071461e8bdd107a30e460283af006601243ac880907c230c461784d306ea1dfc0ae85750ba237d48318509185a109447d88db11ce227c971926705522caa024c009073600b456682a30052004c02081c5187230141ba8c3d00660ebc41e8bdd20d600241cd8173038a30e4602837505461b3c024405388e213ecabe93c10f31012682f90650ff61a7483386170d861bd461884fb20c50106004839b16b600cc020800907362abc40483e1169a02cc3ac8b4f166e2bd412c8b57133201249448b4b1ce22a4c2e696b10b2a272c495863280932c8c57a8ae52d4e07d417d901480830024019839b16ae2c8c3bf8b3715ea0edc2b98aaf0b7a09643e1813700922d3427485df121a22acb2683910b1e010483c906b0a0a13ec1a28b4b239e2d3a020cb570d9e0102024c4eb08bd010657a82d916461dfc59b83b70ae609644cc84e90bbe2434488887f115623fc1c880410ff601241a187a120ca1bcc8334049855a0aac36180c52bc22d3a020d23d030e002c9f986e480671f0c2ee914503f23eb413080a10fca3d52016c013005200241cd82a3159a00b40e28c3d13864b6435e80330eb22cfc3178555104d00ce004839b00262b341518029005a071461e8785100e07e43e1883d17ba270c3af817305b200ccb3e83d11d221a8461686cd0cba00243af86a10c760e6c823817702f6139c7bb861706561aba019cc0517ba5a9c7af8bc8805b00241cd8b5b15ea2cdc591880703f20964019921d005900ce004839b166e2bd412c92d9100e2c8c55789990ebe04dc019836307a2117c90586a1169a153432e83230cb6071a019cb2315ea00b6b538f5f15c9004e014800907362b343f783e3021a004c01681c5076620f461c8c0506ea417a016c033166d004e004839b159a00a43f783e3021a0a8c0b18013038a0ecc60c8bdd107a301491e800b00824874107802d179101063f781730d820674837817f2a0a1baa009c00907361fbc1f1810d02c62e1c57a8b3700262c8c12c923d243a002c1078ae5005b07d480b402980120e6c1518acd02d6355c7d6917b005200b402081c5187a270c41e88a507ba1b843c8818b15fa29bc9eb8e62808305ac004839b16b62bd45578b572d1e58441ee86e104b216f42b986bd026e06a40f982d9018a03741578b4f285a220a016c02900120e6c1518acd02d645ec6ab87ef0f7a058c0168033038a0ecc5ee883d18724a543be896912da2fcc8eb888102fe0e440d182f3018a037461886cb23be51fc03282b30c2e30b416981f319fa2f24aae88c480672bd45578fbf16ad00b63f78acd1f5a0a8c009882102e607145ee883d18721b043be908517e61bac0bf936a805300241cd8acd005244a4149402980120e6c566816b0f121d7c7d68d5727060a8c3f78163005248740498925244e16840d1915906ba0cac19481db037a05dc57a80d115c900a63f7801302e607141d98bdd107a1b0498f82d912d225b48eb88810e5d004e09b8af516c22aba004c009005a0a1c004802d006600b400480290026023c01dccb91b0e31d2009c009005a004c019c22b1729004e004802d18ea362c0048053005a361469d87bd18ea33c460891d712d200a4019877d0f0236040098d2080670efc3de84bd2ce61af41998d6c805b014c016800903fd00b6016804b001224e2016c009292a00cc0168009292a00240a08029001200ec2ba85d1031208ac0e2822d0f7a0efc60a878102ba010463f929506ea2fcc652896b2c0e162c2c8863b113623ec16989652c1a10f45e981f32a92312a020c0290012071460a8781103209641df81c5266e03dc4b487350eca0cdc32a805103aa23bc22c817720d500ee5a38b33157e2c1403187bd0f022c548eb89692ce612f45c186bd03920ccc51f402d805a0024a4a803380120504014808f0012096a016c009005a00cca4a8009028200240c4877d00760e24115403b957e3ee4582403380122e7c0e28c7e805b00240a0801380521bf41d0400980a6004c00480570012014c00984ef0012014c0098d51006600240298013172e00a4047891f19e600b46c18c770b9234f40c187bb14362784028803b2c9a54344558d6112ae172c91b87d501561a541aa923d0b0e348c1f98261040900ee014808f005a004c029800914360e9c3e3917d247a04340b594692d66002c006803a805b00240298013005a00ce4f38a9e805b00a440c85dd0026014c00496b52d6633cc48f8d23172e00b402885150eca15fc31091ff2a86041c66a402d8012014c0098d3d18ee348c3dd8cf3162a22cc42c88af1d96247c01485c9030604d436989ed281e064c20087351ac2029c22086210572098c7af8cd480130e84009802d09b600b40048013005200cc5a08393184500ce0198c731572274452c804117ce27bc0248c0f26aa3b144b4910f2abe01f4629404998e629640208be713de15ec3be89d10f7217548be917f00ee0a641fa85af18be20e462980550a7a01440b88c4480831df41df82d72cb2581c0bf837522fe303a019c0410066012403b83d300de02fc09e806b28620dd41dd8f2c80ef1b7420c406f87a64cd40ab806f00ee01f6055829880ef4d54a18406f87a62cb414c83bb0156))))) (q (q (q (ReplayFast.packedGroup 6 0xc406d8065011a350c4298c21281e48346a440319aa2349c68883bb0c6a0f8c43b810d04b200c2029c0090736004c4d0804b1aa2022c68887811a4e0eec3de8183140628143e6830d159a2a3c5a9815d00a6353452f93551d8a329404791dd12d218f432082f923ae1d3cb4c839680a7004c004839b0096349c3b4863501b62d4c0c180911a9214bc09780531a8a503c9a9885280a700242978149073617340098b531a4e1ef4503867d1a86014c29b8d4680a713ec02983e502390246004839b0096004c693808f826a15bc2e1851307761ef42ea81830096280c7628bc112d221548eb865511fa503c0c98397072a27b4369846b0cfe02446a280a705f2100430485cf094a0fe4ad8408b80120e6c009804b1a4e35440478d4d0efa022c3de804b159a2a3cb46863518220efc049c123206d023e004839b0026012c6938183140e022c40989170eae47e46a18d451a9230845a9408b80120e6c00989a10096349c6a88acd151e5a345b08634810300243e1956b0dc6055c3c887ff0fc24e0c9dd816b0dc202048f1820b283e022620b8f9a810305ac1ec8afc80fb00244038e9e80bb0024297832b0afe51dc2e6851502d61e244f5888b09c601f457e87db089e034c1ae805d040e3eb41a98479046d01f600485cd0a2a1e24a3b857f00fa138c227814680fb00242e787890a2a14bc2bf888b0cfa0cac0a48afd0fc60d74029835280f71d7c40985cf2d8d018606d85dd28e2127c36e850d02da15342af8553228a0b341ec81ba80bf0e6c566401380120e6c0098acc80af1764afe94710a02127c06f85530b3a16b408e84c32b6d004e004801300be480402b81d103a6012c3e6830d14422ab44c289831582036cb4683ad0f7a2aac8ad897111860184552921d157a01bc55a807b299e2ac203dc7bd22b625bc48a896b11fe25a48eb83ad0ae2072cab186430c7e51b42c580810e5a0e52037c6dd06650186170836a80bf015c0e881d3009617740098009073628845568abb01b65a3455583a900c22b043e186df24f60f7c55e81a9034e15cc2ab85630b420bb4a6c805f154a1b3c87c81e317e10186004805703a2012c556801303a62884b468aab0752036c1cd8aa10f7a1e04762878f157a25a44b5896f12e22a943af91d7122a230ca6a80611562210c04193cd10ca158c08b850522f64a12030c5d10ae253b48de86170b1616141ca834511f6108c212821c80af00241cd82a30012015c00980db2d1a01bc90080090736301461e878118321ef41d88013137e27043e6830d155e15d40ae807b18720dd494a9355244625a44b5896f0bfe18ec8eb884f11362454b06834d03e6189c17c80810bbe01f42678c2d279a047c5e480610442089c0be914910664262040c58b0b6e2f44b4c874e80fb2abc2ba85df28da139461895fd0c2d01ee004839b155e15d400989c30ebe4874409806517920224616806d1862136403b91f90d9901de289886f0896185c31d92e880df00241cd8057186e00241cd805700265a3460280db18322abc2ba806f18721dfc1ba8077185a01ec61e86df0daa0f7c03f8c310352069c26f85a12cea5a0461796290d3a4ff4236935f121e18ec46f8487278501ee5578575194a3b14323896f179224549e693fd0a0a185a03bc3750efe05742ba92cb0c8a13c44a38ca526be30f42c286d5239e30c2037caaf0aea5a346028c1924f630f41d887bd0f021fcc4b7891527fa185c0378c2d2bea17c4ae286cc80df1ef42ba8537237a30c42c2832308462f02035c7bd0585015e0e285bd00120e6c2ee80130546266406d968d1646015c5ad87c30dbe1b5493d83df24022d3c5ab81a9034e04dc2b985570ac616842d784df00be177c87c890f1222237c47f921915ca1ea405380b90ca22d3202bc1c500120e6c00982a32d1a2c8c59b818301b616f45c387bd0f02015c5ab8573252a25944b4896f099e21548eb8915072a0bcc0358137023e04740538193025e04b40378b4b09b213945a795fd169901be4cc95cb00f62d3c3cc84d3169901ae2de946500a9015e0e280090736004c151968d16461e0459b87bd0306036c4cc85bd0ba21d7c02b8137243a01940448b4b169e15c426c91f9169610944098b510a2601ac0d1855102b2158caa5886f0f5611ac4fc8b4c80d716842d891fd0fda2d3434a80b31e090196409861880af00241cd8b230f022cdc3de8b87030616f4a328b8d12d225bc42a891500aa15a45a8852f064e2dba02ad3fd077101260a19052805b191422840298f7a4c7c0c295c6802700241cd8acd0026012c0e88761155a2a9c16a83ab005a2af42b9802915560dbc1f888bb117e2304455916711fe24541ed8a130396177c56080490eb220241f08ab52a522aca024cacd026e18743d684df01c6185a014c00900962af45568aa707560b5442d816b1f5a00a4b088ac10f7a1df45f9817f0346031406e8065156900a60b5800900962ab41d582d5073604dc0148ac107ba4122016c00900962ab442d8aa7073600b45558049243a204c55280550066027202ac04b15562a9c55683e3021a4e1a024c02d0012012c55382d5155a216c1cd81370092201c01990528093012c5558aad154e0eac56083e30f02067447c804182fe5a0a016c00900962ab442d8987154e0e6c0b5878922523eb45608029026e204c3ab91f92bf2) (ReplayFast.packedGroup 6 0xeec3de96d700a102ae58c8b9d275a2d0a054caef160e4eb4579409f86ca342204ecb0f16d62c949d68b38812716f40258b5716b62d5457a85732c7201568de805481232bc45948b270d961502047c3d3273a174c9cf408d96620edc581408b8a3a1efa027c27b009d022600483a481071ef46084073801201ca040c009000d01f62c0843080f7012ca7540778ece0222037c7830ea501b6004884880cf0024184406580120e8a030c0090739017e004839e80430024010405d801245aa02bc8130eb5014e004892e809f39843c5404d8ffa130c91e4041818a039c1bb8a348067486c1019207059100c62698b7e804f4dec3608b45164215cc1e2937909be13ac2788b3d167646ec59c4013945a29045b08a268013009c004801315720e6c61a94a3004e004c55c8031002600241cd80412c22019c0138c3506da48040048013004e308c1cd863504b230d416a80410066411a018c0270012004c55c80410062314c611839b186a2684174869d009a31cc2bd8383009e2f9c1ef805300ce0ea43bf82ed07e22f3445d88bf112e23fc59594f7259607cc31d8c45151e036c04182c904a25184853405380820f7c79a8a76809f00241cd8013004e30d40268c73070615ec4d0803118a61a741748c23139e273418683ab04b20fc445d88bd117e21fc44b88ab10f223fc1c88283050202a4058804f00ce1dfc17681f7242e0bdc2109640809f00240098027184609641cd8c35075601043e186e1024a4aea026c027002600241cd89a1186a0ba402087c31846201c96c927b1b1e050c31a806704b20db482340418012017c009800900820e6c547404180de01040048013004e308c63b839b186a0eb40188c53139e27343e6830d1572013c033878102ba0db40298c73009a284c652935505c225ac4b685ff179a226c474805725122cac1a68c5f188a189c17c886f25c61d3c362958480a7009c004801315720e6c027806702ba31dc3c0804101b601bc0188c53140e1d7c90e881300ca2f340308c4500da317c2bc948300ee319c2e6857f0ce203bc89f404fad1a01060048013004e308c1cd863504b230d416a806f18ee0eb455c804d243a2f34029806707c65adc0fa8899113a475c440804f00820aaa029c0270012004c55c839b186a48745e6837f1026308c31a82590062314c152805d122e319c62292f9080601b4757906112360982018c009073600c402987c310120f8421c95a501ad014e004839b0026009c61a805314b2073455c4053806200242e786ad0b0e01ec2838013004e0e6c61a8a071572014c1708bcd03622ee406d84c30f2612b203dc00900260e6c54780090736004c0138c350c6a0b5455c805380620024009802718460e6c61a8a0700f6013663b83ad18e6284c1c1922c806300c4004839b00262a3a018c00907362b34013800900262ae40378053073630d44d082e918460f7c93d8c73070600c403383a9212d00c6029806f07be57a4004839b0026281c026803080df00241cd8013004e31dc54780090736004c4d08027186a308c0298ab9036e2ee4037968d181d01be1d68ec506da55ba029c0090736004c547800900260e6c4d080270012004c55c839b186a308c31a806f18ee0964566803300a6019c00980090736009c61a836d004e0024009839b186a308c31a825905d2411a038c47109f64f048f5818d0c0d01be12c83ab05d21ef4360931f12d225b44b891d71102230c7138391055a0ac41f8817f030a0d0c0628bb9098a303a027c3bf17a100c6004927b07be176c3c8874302d61b840408300804f00c4004839b0026012c6938183140e2b345478b53004e2024b08920107c218d40198d4504b2013c6a48c211a8618bc9448d4d10ee5a9c52f9014809f0024404839b002615546a68a5f20d5009e00980090736012c5a98a8f159a00c43e18d270306281c4d0802724f60f7c06d82990daa5a346a681a9034e351c68885630b42201435e85bf1a865a04b3a8d491a8a04d426a8856804f00241cd80131342012c5a98d27030618d416c825900de009c6a285c70166032443e8859032604bc09a849d1a91009e03780090736004c0258d270c6a00c45668a8f16a600cc12c80531a2211f433e8d4900fa004c004839b151e020c10c85130876012c0188acd16a6014c68880f3061a398c19c83352cfa353452f8df920d23a347e78741004e2844436882f107e101403886d3009e1c34476407d9a4e18d412c89a105b2332c1b8904680df012c004839b002626840188acd151e00cc5a98d270c6a0964029806f1a9201f46a68a5f05b2411a037c04b00120e6c0098d4316a6349c31a825913420b640c18c211a8a01bc6a68a5f208d01be00485cf0f861d7c40392d90fda482c35086a70a9a3b0c1e1405380120e6c0098a070f220f740b586e1247a2bf408c8a6e8063014c02580090736004c6a8808b1a221e0469383bb03062b345478b5302ba00c46a68a5f011e18d403780db1a8e02344a3885311ba23b40488d490ed617340498d450b8e02cca07812f0a66127420084d10911024e00485cd0736004c50386ad0a0e19f42c384c31a8649d40d192db031612b466540918096170c09a86d3281e064c2008d45014e3cba047c7bd0096024c608403180120e6c009804b1a2205746a88d270776060c503875f00f648746a28ccb06e2)) (q (ReplayFast.packedGroup 6 0xde028802703c215a401880270012116c0e48197147e4eb451583cf0c9e4eec51e877d2332240c476850f22ce10a499b8a268063009c00481d8804f01840139621038a016402a8009004e0f5c02693bb2c760c0c03185150062541c06e85a10b5e06340d485510ac2158c4ce88f7099a4f844ad95588063002401383d72c76013402a805927760c0c03180370b7a055c018806f00fa022c041807f16862d14a0594be80ff0154004802707ae0134b1d85bd030601fc5cc8a7f173501fe2be83d7009a4eecb1d808d173e4ffc1b4877f082201fc9af93610c761cd49e193e327d5023608585350835022e5978b33166210745904037804e0f5c142815700b20154004804d277658ec181806300de1374205857d0a0a053401b8461024e15840d2406f82ae016402a8009004e0f5c026963b0b7a01bc0458b99173629fc5a1408b8012009c1eb963b009a01549dd830300c616f40458b452816367c59c408b80aa002401383d7009a58ec2de808b237a243448888ab11fe02345cf83692b55023602a82f50012009c1eb804d14fe5924047808c81172d9c53f8b6881072cf45c18a7f170101be5978b3316622c84592959123c9018e2de805102a2032c3b9813f01163b2c7d08fa71f3225741a093af23122c8202cc0550012009c1eb804d2c7608042ee85bd2d1a05ac6c78791114a4934b4794692cce16ac031803100de01f402c857d123a495c3024059818a1af42de80590aca159c2ef890d121e239488793a726fe2cf49c98b8280fb2cec5ba8b770ae64d8c8f2406f80a2032c89a8dea806301bc275803080df2dcc26f8b6c80c7599c0ab816b06aa51a406a85af0b564eec2ee87992cea01642b28583082a12ac466868106c2505202ac009004e0154b108b1880ab002402a8b09004e58ec58e83d7009a2c6c2b9899327fe002c9dd82010b7a2c2c20d8b110f32018c0288515082a172c0388b1309be177c486891319fa023c4728937161e2bbc32284252b91018e2b9841b16221dfc39e8ebb0191015600480272c762c741eb804d163615cc4c993ff0b7a2294b4794692cce1af458580c51626106c26f8b110bbe59d44868779161d01364078c8c804f0134013800900aa0714025809316b5015602581c51619009e0e2804d00962cdc5ad87bd004e01f4b468b4f00aa2bd2026c1c50012009c03e81570106018c1e980db2d1a023c02680510a12141c09f809d24f24002031c0830012009c03e8163016200142de80a900c62e8c5a48b350f76060c1db8a7f08a6521c5d0819b15d9018e002806300de2c845a38b450ae6321203ec50100fa15840b282ca80fb03748bd86a880df206405480050b7a031c0318b21168e1e040d587b913d2130459d8051013a141c3338e5d081601bc03e931680c702a406386cb0b7a018c3de8c4f0fee0244599896912de27a4887891500a24624a3687350155031e59493ad167902c60b18083004e00142de96670dfa02c45d18b4917422e141aa857323ca23ac07f40b18dfa599c00280b1018e03345a3940b168a08c4af240cd8dfa0f3c8be80050b7a1ef41df948112d225bc32a910f122a51b406580cd10e20d52066cb6723ca2da2065c5bd00a218040458ae6818f0014b3386fd01620f3c8be85bd160a2c0c57983550f7227a48f2805112c221c448a946d15ed02c657d8b83167a031c5c04083801216f458f80832d1a02c458440c999fa2c3a041c009163e009c57780831612394c58540ab9cba0272041c005163a1ee4b338b0b162601561df948112d2475c0414027838a009c004804b161a2d6c049968d0096009c5ad8009161a0154049cb23275a2cda02ac04b004e02ac6ab816b00962bd45aa8b5b0b7a024c98f878912de245402a91bd0ad22d2c5a895f5104a2d340af8b4e8157017c013c1c500ca009c016c3d315d1009e06680090156033403280090b7a009c59a8b1f01960374064881528be2e84a9f877f038601442e6802d013a44c42be8b79289e4faa064c00900ca033401380cb16922c7c59a80a90192189418282d92871032606e82f5076e00242de8457019202748de890d11560e4415382911eb9032e5a48b1f166a0bd405483b70b7a1bac5c286c309be032440a8ba10ae654fc3bf81c30bbe4d7c9b08051121a191439a889711ca027488c8e5d0a864b3c5bc40c9a1b61d343a591570641009e00480cd0152058c2de85d101920374065937b004e4cdc0c180630f7a25a4a32809d233e10bca8184570b3a169c23585af08ee23f40d186e70a2615442b1862d00a223dc4ad92548197032406e8009019a02a40b185bd16c22c84888896f122a46f404e84ff0b024a048cf950308ae25348a685af00fe4f7a064c009019a02a403285bd01a2032c01393ad1652032459840d18dd602a440a8b610d8216f459e8b2109be06ac3c090ff16761304282809c819b07148bf817f2d1a599c37580650c9e03345ce8b0116863ef45cc40cda8d20314b4681630c9e45fcb3383cf001216f407180d1008a1b0487e83bf0199038e2de8b07163e2e145d086c309be15cc2ef890d121e239432a94f9097646645bc842500a2049c5b540cd968a033459e40d195f62c0c066c4df06ee15cc4bc40cb95de2c2c5898b1b0193137c7b040ab81562cba054c0a915e1031e39f820c81631e041e980db009a133c4c98b0b011e) (q (ReplayFast.packedGroup 6 0x5032034c6b5289a00c2012c025289a01a42fb85ed0d6a004400e801b002e00c61f380ea804b151c034803102ae00442fb801d0be613ec3fe802501961b9c03285cf131d01a61fe8157006251c4428816301e601a404289e3000a089403e8597009a38744f2404d809a2722042c9a707fa055c018947110a2058c147407d8bee17b4a26807b8d7203aa034c3fd02ae00c4a38885102c601ea018c03100d22664025898680d300c40348975009625f2034c1c1006207344e1403187f600442fb801b0bda02ec018808504ca01a42cb94770d6203aa034c0110bda01f40f8839b0bda00c42fb86b30bee006c0428265002201a203ec0f7006217dc2f980850dce006c13282690bda01f435980e7019101f607b8031010a01f42fb85f30dce006c13282690192039c28b83ff0192055c2ec8011003a006c00b80092506035c327817f11a206744de40e78022006c05d8a850d8208ca042c0110036007400b83e70109021e4ba89d72a82271a042c08b006217dc2f680850d66004400e83fb28ee053c0ab881501ce0f4c2fc946903520c2c2a88563244217b400881f1083e0762042c011003601a605d80ea806300c416d808a8063004400d80bb02ae0ffc2fb83fd04ca00c425480e902021332018c5f70036099400880bb010e03ac2fb801b04ca206407b80110be617b400481f100d219a4018930b259901a61348157002217cc00b808504260a2c07f84fd0e3a01a207fc0170be6084c0088085004a39cc42380699bb601a2043c5f70036099407b8011017617cc2f68017079e085c07f81011ce6021ca5d81ed01d6211c7a941018e2e03aa07fc011003602ec0ab85d907fe145c2f6801704be4bc40cf8087297607b40329283109503de0ab85f90bda090407b85fb07160f5c46440f782ae09043c285d90a2e007400d80f72c761f0c8e3818f09525b34288816e81ef006c0ab824104c2004405d85f70bda1acc075c0110bda212c072c00903e1035e02c8006819b11cc34184a2818b01644858064815b329c0d98d4a8157177406b404980923eec1538f4880930aa41508f4a80530194013802900b257cc05591c701c900a603291c7005202ac0564029805202ac11a402980ca02ac0148027291900a612c828901560194014808b28b2001440a82490d820b6402490be80530efc94a896d126e1df4055802900ca022c00282490d820b64066922f018a03ac2c58bf281d70efc94a896f122a15cc7b096cb01ed033616c86c104b24c7c1df91f28157019402296b2805300a41e780ab004e0192055c0091b1100a603291c701d62ffc01483bd000a01141fa83a7046a02b43de824914e25164323857306f6488a014cbff238e0ef400287c9057608d40568a71019a02ac5538aa310b600a2075c05900ca57cc8e38ae9079a039607580e5015903ee8da85072b061cac330916881f309d482940f787962ac2071c69b05d627ea055ce0501562eb2070c0811571037e1bc83651555034e8de93fd187d02a60548c2681a35b1461240cd9c0a06e41bc8ba705ba581a065c0df104503264ee80591435031e5c880131575030e7268e450a3e3712058c719197502ae1e08ee08153304c55e96c51901027651b81ee8127131c26484351b2102467678ec10a3e39b2045c08b0aba117410f8ab8811f0924061408d811a1d1c607408d83660c1a045c37308862ee203fc497028101f6074897a80ab055c06f805480b3072402640558bda224a026c04d00aa06cc0098a67000a019202ac1b300120134028807d01160014046404d80b2002402a8013049201340d98051002601fc045808d238e071456381c3159101360d9804d07aa080440792d7002607140a195d91589023600994a4811715a400981c508b62b1a031c01303ad015602c805500a20024031408387ea01be022806480c706cc037807d00c601fc041818300260714222813f053a1e6c93280a71586133cabc4083802616f40e28445159e1d14b2e407f8026509202ac05500b3004c075405580aa016203ec013038a288a02cc1b300c60164037c0130159018e009945a80b3014402c8013038a2b1c5b093ad158a1f2456440598ad2004c0e287b280ab0e6c00980eb0026050400980ad038a004c0d98ad9002607ea020d277245d00de1e98298804f0114b2840138096009c15181c5002500c696f86692c4a187c0f88fab0016085ca5d4013804e078401b800900260f5c026963b0062009c0e48a3f147a29fc5154037804e07840048013040243b4408879102d6009c018963b07ae013401b85150b7a07241198a3f147a47942b98961122a177c8de84df1462491c51a403780a2032c765895d0392086c2418a3e8027009c0f08031004e018c0e4802700aa28f42b98a410f7a25cc0b5803700b2060c28a85dd22fe16c40378a310afa495c2078013102e132c95380d3146a5a545198da914d1004e0138233006e01642e6816b00120f3c0138a4100aa28f40378a31123a1cd40d493bb12e600c4009829908520104abb8889112204bc070406f82d60f3c0d4877d004e16f403782331f7229ec513406f8f7a46f4a32890d077e010451340598062009c02c806383923da202cc05503920f3c0188027001228fc5208a3d0e7e1eec3be89310472143c1df93bb0852289a02ac0370afe00c401380090392065c9d685e51455) (ReplayFast.packedGroup 6 0x2ce004805f009a46d40438055015e01440258f4d00ca53fc03740af80aa002402f91b51f360192025c0af1e1e012c28f8f6a815f09bc13a89b88143017c00481e9001e07ac2f5805d2b4e01540438073009a135c1848e5501423df2054c08700e602a46ae869d1af502a601481c5015101be043807301c200a4057405580be5a5c004808700de1f0402280391cea02cc7a6828907ea27bc01780548167017c19d8009010e3af473a861f00e601340279598815f400434e80c70491013e05080af0622013c7bb40af9f023c0a050ced904de09d41888f1280df017c04380091cea0cecb4b803900de54bc12a81791cb609ec75440959caa0244188808480f701ec04a90c7063243ba04cc0091cbd025603d831f0622435a048d08f1e4e09b482b408780e6017c026806f21e2021c883833b1d7a3edc18890d8810f0c7c1898fb70f1a4362042ced91efd01ee7da8f9706263e7a035c023211e09dc793405f80be01ca033c1330f8200a40e2836718121a74597405f80ce01ac02f804d0012019417380450612450439887ed0b9a08ec0ed900b063e06f2033c06b00be00ac2fa82e700cd01ae004805f00d6169403d808281034ec4a72407d9b4a368a03dc3cd24b901ae026884a80bf013402f884b00be01340048fcd037a4efc18983112016076c11d893d00ca025404c87dd133637346f0826f1ba101a60348315063651e4139905480d333341398f7b061e3de202fc08300be451402683f300ca1fa43ee807b010201a403582e708b204ac04b82b507a609340c7807d0b6637246ee407d9bae371c1118a7080d7008c0358f7080d301ec8a280f11b3201a403e4081a28a373c6e88edd00fb16cc050962b07a6098203dc07b01e201f4040827d0eba3c52040d08f061e427a03ec2771c2501ee7168edc80d70c4411440699b9e377c6cb405f92ee03c4026805b8c9a082407a80af1e6e0c5c7764055822e022a026c0090d6e01143ef87eb0fce2ffc026868728c244848a2884d0d6a399474b80ef1c1d013635b8bff0fce01149c78009009a0c24aa2800f26da0c82026c05b0d6e2ffc3f3804500be009c0268c2317ce09647be86030181013635b804d17fe1f9c3f5800900a9017e02d804d0d6e2ffc3f387eb001201a402ac0b300be002402a40698012308c55c8c0f05ea0d9c703908880ab4f54301805500a204fc768405f92ee468c034405b8d6e2ffc3f38045001200a402f805b00a201ac30d946127aa180c8da936d0d6a003400780390d0a01ec2ee963b0866030c048928302f605fc5558aad2c9e2b0203dc685031e1f9c02280c31b5a4a0a035c05b00124e3c01483050d6e2ffc3f3806b1c1e2132035c06b00124e3c01483050d6e2ffc3f3806880d7016c004938f00520c1435b8bff0fce08ec4bb40698582036202dc6b70fd61f9c02a8009271e00a4182805a80bf1adc3f38009271e00a418287eb00b2015402dcbff008a030202ac60322a9013602686b70fbe011402a805b1a2e43b4040405b8052004c0d98c9480ab013435b938f00120cfc18280551ab6004c0d98cac80ab2ffc02a82f500b5015602a805b9a5e004c0d98c9c80ab015402d94ff0101016ea958cd719c901565ff87eb0fbe011402c8515275a01542ed94ff018a42b40a98cd719cd015600981b3195d013635b8bff008a4e3c0048c5518a63074014830518120bd4026828929fe316c1dd964f219e06144f78bb2809b3074a958cd717c1012e83a8f088083098c0018fad0bde016c10b40319a0600965fe8013191e06cc5fe401d8b3e4f1200dd0a520d609bc878401799f6012c5fd401180ca151c00889d11c3e26d40348016802300440d9801100262642008c01100ca17342a3898f0101005e4ba81cf130d0046020805f00d62744035807d002e004434d89d6802317dc00d801d0082009400b85ed0d66013440d805504ca17e43b7801100620394805403180820094018404d8bf200942f680410ede441c018c00913e900762fb85ed0082005c359807d00d6004400d801d017616ec012815707f6129c27b89d913ae25d407189c4803b005c00d8011017a17dc2f680410d6601ac043401780fa01ac2f6804102ae00442fb801d07fa006c00b804d00f64cac018407b8bda01040ab801107fe17dc00d808529b6099406480bd00f503260ab83ff010a4bc435e94db04d24b0427e802507f600444ee89d925ea25d429f84a705ae041438a8f22810b2714014805113ba25d406589ba809b01ac0ab83fd01e62144a388163009a261a03ec06b0082276a018c0bd0d7200c2035c04100b228640128a17091601442fc85ed0ede004400e800902aa27dc0f89199027e3b2c7b7854912ba09f43e8404180d6012c02089e300d6010403e406ba94e0106020806b00a20324034808500260202042c011003602ec4e88029137625d404283fb07fe133c276860d138d01a60ab80110bee00741fe801b0bda005c191800500d1032e27980859bd624348b38ec5137901ae5038041004a055c008801d0036005c00989dd13b253744e1877d0ae616dc0e9897501ba058cb4687fd076201ac4de40418022007400d8017010a035ca6e89d1138616dc065802513b215cc0ab83ff07fa074c36a897504d20c8c06e8851233e13344eb80d3138a1af416f804081af58ec065d4a7010b0a7cb1d807d80b2)))) (q (q (ReplayFast.packedGroup 6 0x52025c065005a5a5c00680091cea005c19d87e71d7a013c04a402d805a01940379697001a1a3c52486951fc6005c19d87e100ae01c4680806d048e395c025800680db01bcb4b8fe3007201b2038c06f2d2e00e40068fe304c20ad4036c06d04a501beb4b800d009e5a5c006800924c2099a027c26104ce0a24037402d8d2a00b40048e75002e0cec30f8ebd009d01be3f49697001a1a3c00780090d224ef47ce8e6500c2063c4f78ae880db1fa43f09697001a1a547f1875100ae02d434888a1009a0182034cf1104de3d0a016d697001a002473a80631caa1a3c03e8067005a01943f4953c80cf36847088e3880af015c33486ed0e45018e3f38064805b00248da8e750b4216bc11f802d0fce4484293838f0b1a129438f80170012382a016c0612d2e003c006806304c2063c016806480c7002473a8e548043008405f40598fda14ac2e6823a80ab015418e830f1c6101566f283131ba9014e71f83171bb1012e0258053213e423c1888f8c80a7014c02a83111f1e1bcc7c54055a13a1bcc8504053a1221bcc846404b80961bdc3808fb121a60c44875404ba1d2012c1888faf0df63eca025d0d10df64352024c0ed00a900f624c848e806300242d24017801200c40398016806302840098031001201cc5fa403187d6018200fc0610092007c0048f4c803f01b40188045003e02e4088806500125a5c8da93d50dad007e00f804b009201140328bff007a004c033403d8dd6001c3b88c008063517c01e803102d2030c064886a806300c401f886a8063517c01e81a3006216c400180c5022e126c07280450c3e14ac03240318b5e1684018811f00f24524a58861b0945012e024801f09f6037423883232782024ca2f803d00621584349404987a61254008400380060192022c065008a0182023cf0f217209d479040418186068a01ec0b7031a029200fc507003e00f405b811c807b141c00f80410186047401e81a3076a45244d2403d8a0e047405b803c808300fc01c811a807b517c256401f80da00f400f800f2892062c28d80dd01b6141c2ee914903da03342f386150e4a1cac02580b0803f141c06a80c9019e295c00f403d819e03542838041007a007c0238086807b0104283803d0e4a18540048e9a807b0024283803d008201242d780dd01b6035428391b501f6129c043916902ca179c0d2804b8ff61bba024c507236a128a01ec0cf01aa1a2c344803c8083141c00493d514ae4db201ec5dd275200c600f80c9008e1292012cf2b1dc60c647a340078062001c0148b2f0082009401e8abb01a231f2020c065073600c201ec063000d00c60188c37015a00c461b8013000d00c6163800680434a940108eb70b964432003c0650012001c4d08c71006235fc1eb803c806334dc0038c710062010459791d9172101064d083cf007b178c65a4007934231c47ca8006804f01d45fd400380122ffc01380032292504c8b581eb03d2569ca2284d7013a01dc0258050800700f4002802700062ffc53880411a12023a020c0df06ca0de456481b3165900f6013800317fe298c0ef803d00823f741b2808d032101060018a63004e2ffc171804106ca02345324041808a2ffc0018a6303be400a01ec1df007a0d9404f8fdd05c60b4c52c8a6b153229e4b44806e804f000c0458005009a000c5388009008a0d440148bff004e1e7c020914922d618dc029404185a6077c7ee8379172e2e445a086c1284e050c7f4401589560132001c0410016000c574400b926a0132001c9ef008200248b58003005a02145ff809100161774022806d002a146c0c58edb000a012402c83050e961f1424987ec80930b6416980c7179e07146684015a2d60c0c064827f1dba0b4c16b8080801758ec0048bff0016005440e822f02d20c0c00280b101aa01b424289ef034625dc76e85ab0b621f9c03880690dd60122048c003001245ac10794911b6e57ec40e822f023e121424d8a1c810b00241e7802d1b11000e22c802b012e004436d85ef254a002c069800280832ffc00480412292504c0f581e92b4e511426b8f9b0bd6003c02883090097012c0b38091010a068418c826d1e1d010600480cb005a585c1309469001a00640a6804081a71e9ca348214819701140df408194e6004c522403781023dc2008c011006d01c60088070819300443cc40578022015a062c01127ad030e0089274817b00449ff40bb802247a205ac0111b8102ce00892b48163004491e40af802248aa054c0111245007e008801e8143002405a404980923f1c14a8f50810f00445db405383d217f4029406f816206bc6b48a8a80cf0c34003405f8ec20a8c54740599fda4294187909480ab01546eb8e3d062e38a202ac0551ba6378a02ac30f063a38ba000c0011c4a09b46d5404d80ca002402c8055008a017c02681512c0a01ba02fc0590012101c02f910b04ce017c02c800902a2468c02a808700e646d40268e5506fa019c02294772c0a02a202cc01101420154043807300be0024057805100ca0114574805903fa04e405991690bd217ac314945907ae02a2059c04504a9016603280af00a20154043800900be46d402680b30176012c7a68027165e1a7460480591a2d02ee059806515d2017c026890900de471caeb8b21071a2c9a059c065008a0154043807300be002419f8e93016624247be826f2871) (ReplayFast.packedGroup 5 0x2e03a910322021bdc85a400380c2000c004800b00ca0054006884c802b000c34380170fd61f9c5748049215a283c018805280171f7c03240038006002c00c8015008a005c004806500e63a14011803700a21d2c09f8029004d000e00580190012011400b914500ca000c742859900de4b7c3508151009a199432e80570165002e0048083005617a48b48459008a0064b288031056a451404b868f00ca000c742800b00ee1fa4126824f28de01aa00cc0650006011400483f50066173c023806d005a006401791411dce1fb2017c0170012016c0388022805b019401985cf228a000c02283f500da12ac0048047005e005c3478261005a099c29580310bd217d43ba8529004501b600480650b9e011c8a28045012e00aca1f84590d1e17a42f785f5056a14ac127824d0eea0e0439396712239011e8a291b5114211242554033808a01941fa802f00064514026800b000a00cc03683cd07a60af401887230e4e198432c866b015e142c2ec84cd0aa601e4741804680f3019400b800900b6008c3f48aa880db0194004826324ba582c7a693bd00ed00ce032800b002e002428a85cd00da49747a68d99006501b6032804d000a011403683f480ef005c4bb80450012016402d4075a20a42ec3798701217d01ce00486bb00c901c600c8eb70f6a22a2037c5a12dd101b61e9808a80d70e042514069865e56ba02ac0bd003d012e025807a808f005400b80550132011a020c009159a580c20380408097012c1378f7c80cf00244154049802e0024024405580f6015413d804b80de1132023c015002e395402580468047008c76e405580da3b42029c05500a638aa012cdbb004a09ec1369081002e005488380690086194c033406984f6002400a9107002e09b484081f10bd63fec86c831321e100960348009002e00547a3802503e217ac7fd8f2b06263ce2012c0170086194c012402380d654e4759802304f60c44a72406b84ee09e4799830f00d501be037831f0622424a037cf9106263e12023c047063e3b647bb406d80da3ca41888f3680db0c7c18c8f248097005400b804b00de3b64137806d1e8101be00a804b002e3c3c76b806d863e3952025c01704da09ec186907f00da3dfc88485eb1caa0c4c025905680db0c7c8324067a1b20c647db40139442004c51181b31471004e51c80131441015e033806d00ae365418f8da680db019c6e1831f1c91015e34a827b00ce36f418f8e20809f18548b4403b80fe516439f803a80970cbcaa240338146582c465400d801a4db2016c3cd0065005603287e90fc21f9c025802d2d2e003400491b51cea3f8c00b833b1d7a018404a8057228a)) (q (ReplayFast.packedGroup 4 0x1c0228017020603f475440178022001c0228e5b02123c8a008c0070012017c76d882901160044022801700120c8420f823f22fe51f2008c81d001245a402e803f009e179c00880a92d55001e0038015000e007402280170042008c00d810f006a0074020401b8046007401280ab00350096003801d008a005c010c0890641006e00483a10fbe0082003c0230006011400493d50036008c00493d51cea00b45068003008a005c18f802b004a001c137907a804b002401193d51cea007402280171f260094a1c402b802e008c00493d51cea00b418f8313003a01147db90d9004b0e84094912b00b1001e00b802300124f5473a802d063e0c4c8b485e90bce0074001804504de1c047c1905d074204a489580692c0a02ec00340238046009a00ec025000600240228017003a3ce40158ef7063a0c6c1878f471dc6450c3bb402b804600760018017001200ac73a93d522d217ac00e91471db6101c184804a803b00ac0048e7527aa00b48da80451f56283401a8017022a1cac0268055003a14ac01d402d80060114843910704de4302015c01500c600a602280170642019c0604015800601143d280151075009601280a7004f000c02281be804b029c011c039003300249b6800c802b000c02287a51e0227f2006c003008a009485d80f91e45) (q (ReplayFast.packedGroup 2 0x63cb1d801e8017019400580150fce00a2005c01100ca001402680b90b9e00240228e7527aa45a48da804f00aa166403787ed10ce179c2d485ad011e44ec00540118022009c0228007002e004400c80131cb5006600b8011000e011400d80138032010c009817b2a5d006e0038003008a3a541368ea8802f) (ReplayFast.packedGroup 1 0xc200440038003008a00240328005009a002c00680011b5a045c09081bf0fbe00f49b6809b001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33003 : (runProg 6 (evenMask 217) (s33003,get4 s33003 0) p33003).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6409 := (m.poolC false [20, 27] [40] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6411 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 30] [40] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [27, 33] [40] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h64 h76 h78 h81 h88 h92 h93 h94 h112
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u86 := (R u22 Z1095 22)
  have u30 := (R u94 Z1519 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s33003 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3261,(R Z7451 u92 92),(R u1 Z3 1)⟩,⟨Z960,(R (R Z4536 u93 93) u112 112),Z960,Z960⟩,⟨Z1731,(R Z5126 u78 78),Z1731,Z1731⟩,⟨(R u49 Z2525 49),Z6430,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z183,Z3540,(R Z7629 u64 64),Z183⟩,⟨(R (R u22 Z1117 22) u30 30),(R Z4844 u112 112),(R (R u22 Z1117 22) u30 30),(R (R u22 Z1117 22) u30 30)⟩,⟨Z1955,(R Z5191 u78 78),Z1955,Z1955⟩,⟨(R u113 Z2708 113),Z6798,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z366,Z3722,(R Z7845 u64 64),Z366⟩,⟨Z1296,(R Z4975 u76 76),Z1296,Z1296⟩,⟨Z2085,Z5640,Z2085,Z2085⟩,⟨Z2853,(R Z6959 u88 88),Z2853,Z2853⟩⟩,⟨⟨(R u45 Z622 45),Z4036,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1431,(R Z5039 u76 76),Z1431,Z1431⟩,⟨(R u107 Z2276 107),(R Z5866 u112 112),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u43 Z3018 43),Z7225,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨Z35,(R Z3315 u112 112),(R (R Z7502 u88 88) u92 92),Z35⟩,⟨Z993,(R (R Z4733 u76 76) u78 78),Z993,Z993⟩,⟨Z1782,(R (R Z5142 u78 78) u93 93),Z1782,Z1782⟩,⟨(R u113 Z2558 113),(R Z6486 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3579,(R (R Z7649 u88 88) u92 92),(R u65 Z237 65)⟩,⟨Z1161,Z4898,Z1161,Z1161⟩,⟨Z1989,(R Z5264 u93 93),Z1989,Z1989⟩,⟨Z2755,(R Z6824 u88 88),Z2755,Z2755⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z3774,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1327,(R (R Z4991 u76 76) u93 93),Z1327,Z1327⟩,⟨Z2176,(R Z5700 u112 112),Z2176,Z2176⟩,⟨Z2883,(R Z6980 u88 88),Z2883,Z2883⟩⟩,⟨⟨Z767,(R Z4100 u76 76),Z767,Z767⟩,⟨(R u94 (R (R (R Z1569 u78 78) u86 86) u93 93) 94),(R Z5055 u76 76),(R u94 (R (R (R Z1569 u78 78) u86 86) u93 93) 94),(R u94 (R (R (R Z1569 u78 78) u86 86) u93 93) 94)⟩,⟨(R u109 Z2317 109),(R Z6062 u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3077 u64 64),(R Z7255 u92 92),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3359,(R Z7563 u64 64),(R u65 Z68 65)⟩,⟨Z1009,(R Z4750 u76 76),Z1009,Z1009⟩,⟨Z1850,(R Z5158 u78 78),Z1850,Z1850⟩,⟨Z2639,(R (R Z6568 u64 64) u92 92),Z2639,Z2639⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3618,(R (R Z7687 u64 64) u88 88),(R (R Z298 u78 78) u86 86)⟩,⟨Z1191,(R (R Z4920 u76 76) u78 78),Z1191,Z1191⟩,⟨Z2038,(R Z5335 u112 112),Z2038,Z2038⟩,⟨Z2796,(R Z6868 u64 64),Z2796,Z2796⟩⟩,⟨⟨Z480,Z3847,Z480,Z480⟩,⟨Z1361,(R (R (R Z5007 u76 76) u93 93) u112 112),Z1361,Z1361⟩,⟨(R u43 Z2222 43),Z5754,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2960,Z7032,Z2960,Z2960⟩⟩,⟨⟨(R u16 Z788 16),(R Z4151 u78 78),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1588,(R Z5072 u78 78),Z1588,Z1588⟩,⟨(R u45 Z2335 45),(R Z6196 u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 Z3125 45),Z7405,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩,⟨⟨⟨Z141,Z3465,(R Z7590 u92 92),Z141⟩,⟨(R (R (R Z1089 u81 81) u86 86) u93 93),(R Z4767 u78 78),(R (R (R Z1089 u81 81) u86 86) u93 93),(R (R (R Z1089 u81 81) u86 86) u93 93)⟩,⟨Z1885,(R Z5174 u78 78),Z1885,Z1885⟩,⟨Z2667,Z6750,Z2667,Z2667⟩⟩,⟨⟨Z340,Z3675,(R Z7744 u92 92),Z340⟩,⟨(R u22 Z1212 22),(R Z4938 u76 76),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2058,(R Z5546 u112 112),Z2058,Z2058⟩,⟨Z2831,Z6915,Z2831,Z2831⟩⟩,⟨⟨(R u43 Z531 43),Z3878,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1412,(R Z5023 u76 76),Z1412,Z1412⟩,⟨(R u107 Z2239 107),(R Z5831 u112 112),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2986,(R Z7134 u92 92),Z2986,Z2986⟩⟩,⟨⟨Z907,Z4208,Z907,Z907⟩,⟨(R Z1619 u93 93),(R Z5107 u78 78),(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨(R u49 Z2490 49),Z6336,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u94 Z3197 94),(R Z7427 u88 88),(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3292,Z7483,(R u1 Z18 1)⟩,⟨Z971,(R Z4604 u112 112),Z971,Z971⟩,⟨Z1756,(R Z5130 u78 78),Z1756,Z1756⟩,⟨(R u49 Z2530 49),Z6442,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z191 u76 76),Z3547,(R (R Z7633 u88 88) u92 92),(R Z191 u76 76)⟩,⟨Z1148,(R Z4851 u93 93),Z1148,Z1148⟩,⟨Z1965,(R Z5230 u112 112),Z1965,Z1965⟩,⟨(R u113 Z2718 113),Z6804,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u16 Z370 16),Z3739,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R (R Z1305 u81 81) u93 93),(R Z4979 u76 76),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨Z2094,(R Z5646 u112 112),Z2094,Z2094⟩,⟨(R Z2862 u64 64),Z6964,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u45 Z638 45),(R Z4053 u76 76),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1436,(R Z5043 u76 76),Z1436,Z1436⟩,⟨(R u45 Z2300 45),Z5978,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3035 107),(R Z7232 u88 88),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3319,(R Z7508 u88 88),(R u1 Z39 1)⟩,⟨Z997,(R Z4738 u76 76),Z997,Z997⟩,⟨(R u43 Z1793 43),(R (R Z5146 u78 78) u93 93),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2588 49),(R Z6494 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u22 Z257 22),Z3585,(R Z7664 u88 88),(R u22 Z257 22)⟩,⟨Z1167,(R (R Z4908 u76 76) u78 78),Z1167,Z1167⟩,⟨Z1993,(R Z5280 u112 112),Z1993,Z1993⟩,⟨Z2771,(R (R Z6828 u64 64) u88 88),Z2771,Z2771⟩⟩,⟨⟨(R u65 Z440 65),Z3800,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 Z1338 94),(R Z4995 u76 76),(R u94 Z1338 94),(R u94 Z1338 94)⟩,⟨Z2201,(R Z5718 u93 93),Z2201,Z2201⟩,⟨(R Z2891 u88 88),Z6990,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R Z775 u80 80),(R Z4108 u76 76),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1573,(R Z5060 u78 78),Z1573,Z1573⟩,⟨(R u109 Z2323 109),(R Z6097 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3092,Z7272,Z3092,Z3092⟩⟩⟩,⟨⟨⟨Z87,Z3415,(R Z7570 u88 88),Z87⟩,⟨Z1025,(R Z4755 u78 78),Z1025,Z1025⟩,⟨Z1859,(R Z5162 u78 78),Z1859,Z1859⟩,⟨Z2647,Z6694,Z2647,Z2647⟩⟩,⟨⟨Z316,Z3637,(R Z7695 u92 92),Z316⟩,⟨(R Z1195 u88 88),(R Z4925 u76 76),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2046,(R (R Z5368 u93 93) u112 112),Z2046,Z2046⟩,⟨Z2805,Z6872,Z2805,Z2805⟩⟩,⟨⟨Z495,Z3859,Z495,Z495⟩,⟨Z1381,(R (R Z5011 u76 76) u93 93),Z1381,Z1381⟩,⟨(R u107 Z2226 107),(R Z5774 u112 112),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2965,Z7068,Z2965,Z2965⟩⟩,⟨⟨(R u16 Z792 16),(R Z4164 u78 78),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1592,(R Z5078 u78 78),Z1592,Z1592⟩,⟨(R u45 Z2339 45),Z6296,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 Z3143 109),(R Z7410 u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨Z159,Z3491,(R Z7595 u92 92),Z159⟩,⟨(R (R Z1094 u81 81) u93 93),Z4774,(R (R Z1094 u81 81) u93 93),(R (R Z1094 u81 81) u93 93)⟩,⟨Z1889,(R Z5179 u78 78),Z1889,Z1889⟩,⟨Z2672,Z6758,Z2672,Z2672⟩⟩,⟨⟨Z347,Z3684,(R Z7759 u92 92),Z347⟩,⟨(R u22 Z1216 22),(R Z4946 u76 76),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2062,(R Z5567 u112 112),Z2062,Z2062⟩,⟨Z2836,(R Z6934 u88 88),Z2836,Z2836⟩⟩,⟨⟨(R u107 Z556 107),Z3882,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1417,(R Z5027 u76 76),Z1417,Z1417⟩,⟨(R u43 Z2243 43),(R Z5843 u112 112),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2990,Z7191,Z2990,Z2990⟩⟩,⟨⟨(R (R Z930 u81 81) u86 86),(R Z4296 u112 112),(R (R Z930 u81 81) u86 86),(R (R Z930 u81 81) u86 86)⟩,⟨(R Z1624 u93 93),(R Z5111 u78 78),(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨(R u113 Z2507 113),Z6352,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u94 Z3203 94),(R Z7431 u88 88),(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3299,(R Z7488 u64 64),(R u65 Z23 65)⟩,⟨(R Z984 u81 81),Z4684,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1772,(R Z5134 u78 78),Z1772,Z1772⟩,⟨(R u113 Z2550 113),(R (R Z6454 u88 88) u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3563,(R Z7640 u88 88),(R u1 Z213 1)⟩,⟨Z1152,(R Z4871 u112 112),Z1152,Z1152⟩,⟨Z1975,Z5246,Z1975,Z1975⟩,⟨(R u113 Z2726 113),Z6812,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z383,Z3760,Z383,Z383⟩,⟨Z1310,(R Z4983 u76 76),Z1310,Z1310⟩,⟨(R Z2101 u112 112),(R Z5667 u112 112),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨(R Z2866 u64 64),(R Z6970 u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u16 Z682 16),(R Z4068 u76 76),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R Z1487 u30 30),(R (R Z5047 u76 76) u112 112),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u45 Z2308 45),Z6008,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u107 Z3044 107),(R Z7236 u88 88),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3325,(R Z7512 u92 92),(R u1 Z44 1)⟩,⟨Z1001,(R Z4742 u76 76),Z1001,Z1001⟩,⟨(R u107 Z1818 107),(R Z5150 u78 78),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2613 113),Z6528,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u22 Z266 22),Z3594,(R Z7669 u88 88),(R u22 Z266 22)⟩,⟨Z1172,(R (R Z4912 u76 76) u78 78),Z1172,Z1172⟩,⟨Z1999,(R Z5293 u112 112),Z1999,Z1999⟩,⟨Z2781,(R Z6842 u92 92),Z2781,Z2781⟩⟩,⟨⟨Z463,Z3823,Z463,Z463⟩,⟨Z1342,(R Z4999 u76 76),Z1342,Z1342⟩,⟨Z2205,(R (R Z5733 u93 93) u112 112),Z2205,Z2205⟩,⟨(R u113 Z2937 113),(R Z6995 u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u16 Z780 16),(R Z4121 u78 78),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1579,(R Z5064 u78 78),Z1579,Z1579⟩,⟨(R u109 Z2327 109),Z6118,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3102 u92 92),Z7284,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3436,(R Z7576 u88 88),(R u1 Z100 1)⟩,⟨(R Z1038 u88 88),(R Z4759 u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1869,(R Z5166 u78 78),Z1869,Z1869⟩,⟨Z2652,Z6717,Z2652,Z2652⟩⟩,⟨⟨Z329,Z3653,Z7723,Z329⟩,⟨(R Z1199 u88 88),(R Z4929 u76 76),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2050,(R Z5408 u112 112),Z2050,Z2050⟩,⟨Z2817,(R Z6889 u88 88),Z2817,Z2817⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z3863,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1397,(R Z5015 u76 76),Z1397,Z1397⟩,⟨(R u107 Z2230 107),(R Z5782 u112 112),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2973,Z7079,Z2973,Z2973⟩⟩,⟨⟨(R u16 Z796 16),(R (R Z4172 u78 78) u112 112),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1605,(R Z5085 u78 78),Z1605,Z1605⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6304 u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7415,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Z164,Z3498,Z7610,Z164⟩,⟨(R u22 Z1101 22),Z4790,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u109 Z1918 109),(R (R Z5183 u78 78) u112 112),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2676,(R Z6781 u88 88),Z2676,Z2676⟩⟩,⟨⟨Z352,Z3710,(R (R Z7765 u64 64) u92 92),Z352⟩,⟨Z1226,(R Z4967 u76 76),Z1226,Z1226⟩,⟨Z2066,(R Z5579 u112 112),Z2066,Z2066⟩,⟨Z2840,Z6942,Z2840,Z2840⟩⟩,⟨⟨Z568,Z3886,Z568,Z568⟩,⟨Z1421,(R (R Z5031 u76 76) u112 112),Z1421,Z1421⟩,⟨(R u43 Z2247 43),(R Z5853 u112 112),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2994,(R Z7201 u64 64),Z2994,Z2994⟩⟩,⟨⟨(R (R Z934 u81 81) u86 86),(R Z4404 u112 112),(R (R Z934 u81 81) u86 86),(R (R Z934 u81 81) u86 86)⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z5115 u78 78),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u113 Z2512 113),(R Z6404 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3232 u64 64),Z7440,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3308,Z7497,(R u65 Z28 65)⟩,⟨Z989,(R Z4704 u112 112),Z989,Z989⟩,⟨Z1778,(R (R Z5138 u78 78) u93 93),Z1778,Z1778⟩,⟨(R u113 Z2554 113),(R Z6466 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3574,(R (R Z7645 u88 88) u92 92),(R u65 Z227 65)⟩,⟨Z1157,(R Z4894 u112 112),Z1157,Z1157⟩,⟨Z1983,(R Z5253 u112 112),Z1983,Z1983⟩,⟨Z2748,(R (R Z6819 u88 88) u92 92),Z2748,Z2748⟩⟩,⟨⟨(R Z401 u80 80),Z3765,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1317,(R Z4987 u76 76),Z1317,Z1317⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5688 u112 112),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2872,(R Z6975 u88 88),Z2872,Z2872⟩⟩,⟨⟨Z750,(R Z4084 u76 76),Z750,Z750⟩,⟨(R Z1491 u30 30),(R Z5051 u76 76),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2313 109),Z6044,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3073 u64 64),Z7246,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3337,(R Z7526 u92 92),(R u65 Z64 65)⟩,⟨Z1005,(R (R Z4746 u76 76) u112 112),Z1005,Z1005⟩,⟨Z1833,(R Z5154 u78 78),Z1833,Z1833⟩,⟨Z2626,(R Z6554 u92 92),Z2626,Z2626⟩⟩,⟨⟨Z286,Z3613,(R Z7683 u88 88),Z286⟩,⟨Z1187,(R (R (R Z4916 u76 76) u78 78) u112 112),Z1187,Z1187⟩,⟨Z2018,(R Z5305 u112 112),Z2018,Z2018⟩,⟨(R Z2785 u86 86),(R (R Z6847 u64 64) u92 92),(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨Z475,Z3830,Z475,Z475⟩,⟨(R u94 Z1352 94),(R (R Z5003 u76 76) u93 93),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u43 Z2213 43),(R (R Z5744 u93 93) u112 112),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2952,(R (R Z7000 u64 64) u92 92),Z2952,Z2952⟩⟩,⟨⟨(R u16 Z784 16),(R Z4136 u78 78),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1584,(R (R Z5068 u78 78) u112 112),Z1584,Z1584⟩,⟨(R u45 Z2331 45),Z6176,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u45 Z3108 45),(R Z7292 u64 64),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3456,Z7585,(R u65 Z127 65)⟩,⟨(R u22 Z1044 22),(R (R Z4763 u78 78) u112 112),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1879,(R Z5170 u78 78),Z1879,Z1879⟩,⟨Z2661,Z6727,Z2661,Z2661⟩⟩,⟨⟨Z333,Z3665,(R Z7729 u64 64),Z333⟩,⟨(R u22 Z1205 22),(R Z4933 u76 76),(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨Z2054,(R Z5516 u112 112),Z2054,Z2054⟩,⟨Z2821,(R Z6905 u88 88),Z2821,Z2821⟩⟩,⟨⟨Z512,Z3874,Z512,Z512⟩,⟨(R Z1408 u92 92),(R Z5019 u76 76),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2235 107),(R Z5823 u112 112),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2979,(R Z7113 u88 88),Z2979,Z2979⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4180 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1615,(R Z5103 u78 78),Z1615,Z1615⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6312 u92 92),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7422 u64 64),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Z173,Z3528,(R Z7622 u64 64),Z173⟩,⟨(R u22 Z1108 22),(R Z4821 u112 112),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u109 Z1931 109),(R Z5187 u78 78),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2680,Z6793,Z2680,Z2680⟩⟩,⟨⟨(R u16 Z361 16),Z3716,(R Z7814 u64 64),(R u16 Z361 16)⟩,⟨Z1267,(R Z4971 u76 76),Z1267,Z1267⟩,⟨Z2078,(R (R Z5603 u93 93) u112 112),Z2078,Z2078⟩,⟨Z2846,(R Z6947 u88 88),Z2846,Z2846⟩⟩,⟨⟨Z579,Z3988,Z579,Z579⟩,⟨Z1427,(R Z5035 u76 76),Z1427,Z1427⟩,⟨(R u43 Z2251 43),Z5862,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2998,Z7216,Z2998,Z2998⟩⟩,⟨⟨Z954,Z4460,Z954,Z954⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5121 u78 78),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2518 113),(R Z6411 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3237,(R Z7447 u92 92),Z3237,Z3237⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3262,(R (R Z7452 u64 64) u92 92),(R u1 Z5 1)⟩,⟨Z967,(R Z4569 u112 112),Z967,Z967⟩,⟨Z1742,(R (R Z5127 u78 78) u93 93),Z1742,Z1742⟩,⟨(R u49 Z2526 49),Z6434,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z186,Z3542,Z7630,Z186⟩,⟨(R (R u22 Z1119 22) u30 30),Z4845,(R (R u22 Z1119 22) u30 30),(R (R u22 Z1119 22) u30 30)⟩,⟨Z1959,(R Z5192 u78 78),Z1959,Z1959⟩,⟨(R u113 Z2712 113),Z6799,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u16 Z367 16),Z3733,(R Z7847 u64 64),(R u16 Z367 16)⟩,⟨(R (R Z1301 u81 81) u93 93),(R Z4976 u76 76),(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,⟨Z2087,(R Z5643 u112 112),Z2087,Z2087⟩,⟨Z2856,Z6960,Z2856,Z2856⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z4049 u76 76) u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1432,(R Z5040 u76 76),Z1432,Z1432⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z5867 u112 112),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨(R u107 Z3028 107),(R Z7226 u64 64),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3316 u112 112),(R Z7505 u88 88),(R u1 Z36 1)⟩,⟨Z994,(R Z4734 u76 76),Z994,Z994⟩,⟨Z1784,(R (R (R Z5143 u78 78) u93 93) u112 112),Z1784,Z1784⟩,⟨Z2575,(R (R Z6489 u64 64) u88 88),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z239 65),Z3581,(R (R Z7650 u88 88) u92 92),(R u65 Z239 65)⟩,⟨Z1162,(R (R Z4904 u76 76) u78 78),Z1162,Z1162⟩,⟨Z1990,(R Z5267 u93 93),Z1990,Z1990⟩,⟨Z2762,(R Z6825 u88 88),Z2762,Z2762⟩⟩,⟨⟨(R u1 Z414 1),Z3787,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1328 u30 30),(R Z4992 u76 76),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨Z2177,(R Z5701 u112 112),Z2177,Z2177⟩,⟨(R Z2888 u88 88),(R (R Z6981 u64 64) u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4101 u76 76) u112 112),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u94 (R (R (R Z1570 u78 78) u86 86) u93 93) 94),(R Z5056 u76 76),(R u94 (R (R (R Z1570 u78 78) u86 86) u93 93) 94),(R u94 (R (R (R Z1570 u78 78) u86 86) u93 93) 94)⟩,⟨(R u109 Z2319 109),(R Z6064 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3078 u64 64),(R (R Z7256 u64 64) u92 92),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3373,(R Z7565 u64 64),(R u65 Z69 65)⟩,⟨Z1013,(R Z4751 u78 78),Z1013,Z1013⟩,⟨Z1853,(R Z5159 u78 78),Z1853,Z1853⟩,⟨Z2642,Z6648,Z2642,Z2642⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z3619,(R Z7689 u92 92),(R (R Z299 u78 78) u86 86)⟩,⟨Z1192,(R Z4921 u76 76),Z1192,Z1192⟩,⟨Z2041,(R Z5347 u112 112),Z2041,Z2041⟩,⟨Z2797,Z6869,Z2797,Z2797⟩⟩,⟨⟨Z483,Z3848,Z483,Z483⟩,⟨Z1362,(R (R Z5008 u76 76) u93 93),Z1362,Z1362⟩,⟨(R u43 Z2223 43),(R Z5756 u112 112),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2961,(R Z7033 u64 64),Z2961,Z2961⟩⟩,⟨⟨(R u16 Z789 16),(R Z4152 u78 78),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1589,(R Z5074 u78 78),Z1589,Z1589⟩,⟨(R u45 Z2336 45),Z6218,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 Z3134 109),Z7406,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨Z156,Z3471,(R Z7591 u92 92),Z156⟩,⟨(R (R (R Z1090 u81 81) u86 86) u93 93),Z4768,(R (R (R Z1090 u81 81) u86 86) u93 93),(R (R (R Z1090 u81 81) u86 86) u93 93)⟩,⟨Z1886,(R Z5175 u78 78),Z1886,Z1886⟩,⟨Z2668,Z6751,Z2668,Z2668⟩⟩,⟨⟨Z341,Z3677,(R Z7745 u92 92),Z341⟩,⟨(R u22 Z1213 22),(R (R Z4941 u76 76) u93 93),(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨Z2059,(R Z5554 u112 112),Z2059,Z2059⟩,⟨Z2833,(R Z6916 u64 64),Z2833,Z2833⟩⟩,⟨⟨(R u43 Z532 43),Z3879,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1414,(R (R Z5024 u76 76) u112 112),Z1414,Z1414⟩,⟨(R u107 Z2240 107),Z5834,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2987,(R Z7171 u64 64),Z2987,Z2987⟩⟩,⟨⟨Z923,Z4216,Z923,Z923⟩,⟨(R Z1620 u93 93),(R Z5108 u78 78),(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R u49 Z2496 49),Z6342,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u94 Z3199 94),(R Z7428 u88 88),(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3294,Z7484,(R u65 Z19 65)⟩,⟨Z979,(R Z4632 u112 112),Z979,Z979⟩,⟨Z1768,(R Z5131 u78 78),Z1768,Z1768⟩,⟨(R u49 Z2531 49),(R Z6446 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z192 u76 76),Z3551,(R Z7635 u88 88),(R Z192 u76 76)⟩,⟨Z1149,(R (R Z4854 u93 93) u112 112),Z1149,Z1149⟩,⟨Z1967,Z5231,Z1967,Z1967⟩,⟨(R u113 Z2719 113),(R Z6806 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z372,Z3756,Z372,Z372⟩,⟨(R (R Z1306 u81 81) u93 93),(R (R Z4980 u76 76) u93 93),(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨(R Z2097 u112 112),(R (R Z5658 u93 93) u112 112),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2863,Z6967,Z2863,Z2863⟩⟩,⟨⟨(R u109 Z657 109),(R Z4055 u76 76),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1439,(R Z5044 u76 76),Z1439,Z1439⟩,⟨(R u45 Z2301 45),(R Z5984 u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3037 107),(R Z7233 u88 88),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3320,(R Z7509 u88 88),(R u1 Z40 1)⟩,⟨Z998,(R Z4739 u76 76),Z998,Z998⟩,⟨(R u43 Z1801 43),(R (R Z5147 u78 78) u93 93),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2600,(R Z6496 u92 92),Z2600,Z2600⟩⟩,⟨⟨(R u22 Z261 22),Z3589,(R Z7665 u88 88),(R u22 Z261 22)⟩,⟨Z1169,(R (R Z4909 u76 76) u78 78),Z1169,Z1169⟩,⟨Z1994,(R Z5287 u112 112),Z1994,Z1994⟩,⟨Z2772,Z6833,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z449 65),Z3810,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u94 Z1339 94),(R Z4996 u76 76),(R u94 Z1339 94),(R u94 Z1339 94)⟩,⟨Z2202,(R (R Z5720 u93 93) u112 112),Z2202,Z2202⟩,⟨(R Z2892 u88 88),(R Z6991 u64 64),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z776,(R Z4112 u76 76),Z776,Z776⟩,⟨Z1574,(R Z5061 u78 78),Z1574,Z1574⟩,⟨(R u109 Z2324 109),(R Z6098 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3099,Z7280,Z3099,Z3099⟩⟩⟩,⟨⟨⟨Z88,Z3417,(R Z7571 u88 88),Z88⟩,⟨Z1031,(R Z4756 u78 78),Z1031,Z1031⟩,⟨Z1862,(R Z5163 u78 78),Z1862,Z1862⟩,⟨Z2648,Z6696,Z2648,Z2648⟩⟩,⟨⟨Z317,Z3639,(R (R Z7696 u64 64) u92 92),Z317⟩,⟨(R Z1196 u88 88),(R (R Z4926 u76 76) u93 93),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2047,(R Z5377 u112 112),Z2047,Z2047⟩,⟨Z2807,(R Z6873 u64 64),Z2807,Z2807⟩⟩,⟨⟨Z505,Z3860,Z505,Z505⟩,⟨Z1382,(R Z5012 u76 76),Z1382,Z1382⟩,⟨(R u107 Z2227 107),(R Z5779 u112 112),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2968,Z7069,Z2968,Z2968⟩⟩,⟨⟨(R u16 Z793 16),(R Z4168 u78 78),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1597,(R Z5082 u78 78),Z1597,Z1597⟩,⟨(R u109 Z2360 109),Z6298,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 Z3145 109),(R Z7411 u88 88),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨Z160,Z3493,(R (R Z7596 u64 64) u92 92),Z160⟩,⟨(R u22 Z1096 22),(R Z4779 u112 112),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1890,(R Z5180 u78 78),Z1890,Z1890⟩,⟨Z2673,Z6760,Z2673,Z2673⟩⟩,⟨⟨Z349,Z3686,(R Z7760 u92 92),Z349⟩,⟨(R u22 Z1217 22),(R (R Z4947 u76 76) u112 112),(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨Z2063,(R Z5572 u112 112),Z2063,Z2063⟩,⟨Z2837,Z6935,Z2837,Z2837⟩⟩,⟨⟨(R u107 Z557 107),Z3883,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1418,(R Z5028 u76 76),Z1418,Z1418⟩,⟨(R u43 Z2244 43),(R Z5844 u112 112),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2991,(R Z7192 u92 92),Z2991,Z2991⟩⟩,⟨⟨(R (R Z931 u81 81) u86 86),Z4400,(R (R Z931 u81 81) u86 86),(R (R Z931 u81 81) u86 86)⟩,⟨Z1625,(R Z5112 u78 78),Z1625,Z1625⟩,⟨(R u113 Z2508 113),(R Z6356 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u94 Z3204 94),(R Z7432 u88 88),(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3301,(R Z7489 u88 88),(R u65 Z24 65)⟩,⟨(R Z985 u81 81),Z4688,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1774,(R Z5135 u78 78),Z1774,Z1774⟩,⟨(R u113 Z2551 113),(R (R Z6456 u88 88) u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3564,(R Z7641 u88 88),(R u65 Z221 65)⟩,⟨Z1153,(R Z4878 u112 112),Z1153,Z1153⟩,⟨Z1979,Z5249,Z1979,Z1979⟩,⟨Z2731,Z6815,Z2731,Z2731⟩⟩,⟨⟨Z386,Z3761,Z386,Z386⟩,⟨Z1311,(R Z4984 u76 76),Z1311,Z1311⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5672,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2867,(R Z6971 u88 88),Z2867,Z2867⟩⟩,⟨⟨(R Z696 u30 30),(R Z4072 u76 76),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1488 u30 30),(R (R Z5048 u76 76) u112 112),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u45 Z2309 45),Z6032,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3045 107),(R (R Z7237 u64 64) u88 88),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3326,(R Z7523 u92 92),(R u1 Z45 1)⟩,⟨Z1002,(R Z4743 u76 76),Z1002,Z1002⟩,⟨(R u107 Z1819 107),(R Z5151 u78 78),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2614 113),(R Z6540 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u22 Z267 22),Z3595,(R Z7674 u88 88),(R u22 Z267 22)⟩,⟨Z1174,(R (R Z4913 u76 76) u78 78),Z1174,Z1174⟩,⟨Z2008,(R Z5298 u112 112),Z2008,Z2008⟩,⟨(R Z2782 u86 86),(R Z6843 u92 92),(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨Z471,Z3826,Z471,Z471⟩,⟨Z1343,(R Z5000 u76 76),Z1343,Z1343⟩,⟨Z2206,(R Z5734 u93 93),Z2206,Z2206⟩,⟨Z2942,(R Z6997 u92 92),Z2942,Z2942⟩⟩,⟨⟨(R u16 Z781 16),(R Z4123 u78 78),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1581,(R Z5065 u78 78),Z1581,Z1581⟩,⟨(R u109 Z2328 109),Z6120,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3103 u92 92),Z7287,(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3451,(R (R Z7577 u64 64) u88 88),(R u65 Z115 65)⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z4760 u78 78),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1875,(R (R Z5167 u78 78) u112 112),Z1875,Z1875⟩,⟨Z2653,(R Z6719 u88 88),Z2653,Z2653⟩⟩,⟨⟨Z330,Z3654,Z7724,Z330⟩,⟨(R u22 Z1202 22),(R Z4930 u76 76),(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨Z2051,(R Z5409 u112 112),Z2051,Z2051⟩,⟨Z2818,(R Z6891 u92 92),Z2818,Z2818⟩⟩,⟨⟨(R Z509 u76 76),Z3866,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1403,(R (R Z5016 u76 76) u112 112),Z1403,Z1403⟩,⟨(R u107 Z2232 107),Z5796,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2975,Z7092,Z2975,Z2975⟩⟩,⟨⟨(R u16 Z797 16),(R Z4173 u78 78),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1606,(R Z5086 u78 78),Z1606,Z1606⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6306,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R (R Z3181 u30 30) u64 64),Z7419,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Z165,Z3500,(R Z7611 u64 64),Z165⟩,⟨(R u22 Z1102 22),(R Z4794 u112 112),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u109 Z1924 109),(R (R Z5184 u78 78) u112 112),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2677,Z6788,Z2677,Z2677⟩⟩,⟨⟨Z353,Z3712,(R (R Z7767 u64 64) u92 92),Z353⟩,⟨Z1254,(R (R Z4968 u76 76) u93 93),Z1254,Z1254⟩,⟨Z2067,(R Z5580 u112 112),Z2067,Z2067⟩,⟨Z2841,Z6943,Z2841,Z2841⟩⟩,⟨⟨Z573,(R Z3976 u76 76),Z573,Z573⟩,⟨Z1422,(R Z5032 u76 76),Z1422,Z1422⟩,⟨(R u43 Z2248 43),(R Z5854 u112 112),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2995,(R Z7203 u88 88),Z2995,Z2995⟩⟩,⟨⟨Z936,Z4408,Z936,Z936⟩,⟨(R u94 Z1655 94),(R (R Z5116 u78 78) u93 93),(R u94 Z1655 94),(R u94 Z1655 94)⟩,⟨(R u113 Z2513 113),Z6406,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3234 u64 64),Z7442,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3311 u112 112),Z7498,(R u65 Z30 65)⟩,⟨Z990,(R Z4708 u112 112),Z990,Z990⟩,⟨Z1779,(R (R Z5139 u78 78) u93 93),Z1779,Z1779⟩,⟨(R u113 Z2555 113),(R Z6476 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3575,(R (R Z7646 u88 88) u92 92),(R u65 Z231 65)⟩,⟨Z1158,(R Z4895 u112 112),Z1158,Z1158⟩,⟨Z1985,Z5255,Z1985,Z1985⟩,⟨(R u22 Z2749 22),(R Z6821 u88 88),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨(R Z402 u88 88),Z3769,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1321,(R Z4988 u76 76),Z1321,Z1321⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5693 u112 112),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2877,(R Z6976 u88 88),Z2877,Z2877⟩⟩,⟨⟨Z761,(R Z4088 u76 76),Z761,Z761⟩,⟨(R u94 Z1558 94),(R Z5052 u76 76),(R u94 Z1558 94),(R u94 Z1558 94)⟩,⟨(R u109 Z2314 109),Z6050,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3074 u64 64),(R Z7247 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3351,(R Z7527 u92 92),(R u65 Z65 65)⟩,⟨Z1006,(R Z4747 u76 76),Z1006,Z1006⟩,⟨Z1837,(R Z5155 u78 78),Z1837,Z1837⟩,⟨Z2628,(R Z6556 u92 92),Z2628,Z2628⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3614,(R (R Z7684 u64 64) u88 88),(R (R Z294 u78 78) u86 86)⟩,⟨Z1188,(R (R Z4917 u76 76) u78 78),Z1188,Z1188⟩,⟨Z2020,(R Z5306 u112 112),Z2020,Z2020⟩,⟨(R Z2786 u86 86),Z6857,(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨Z476,Z3842,Z476,Z476⟩,⟨Z1353,(R (R Z5004 u76 76) u93 93),Z1353,Z1353⟩,⟨(R u43 Z2214 43),(R (R Z5745 u93 93) u112 112),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2957,(R Z7015 u64 64),Z2957,Z2957⟩⟩,⟨⟨(R u16 Z785 16),(R Z4144 u78 78),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1585,(R Z5069 u78 78),Z1585,Z1585⟩,⟨(R u45 Z2332 45),Z6182,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 Z3115 45),Z7398,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3458,Z7586,(R u65 Z128 65)⟩,⟨(R u22 Z1050 22),(R Z4764 u78 78),(R u22 Z1050 22),(R u22 Z1050 22)⟩,⟨Z1880,(R Z5171 u78 78),Z1880,Z1880⟩,⟨Z2662,(R Z6730 u64 64),Z2662,Z2662⟩⟩,⟨⟨Z334,Z3670,(R Z7731 u64 64),Z334⟩,⟨Z1206,(R Z4934 u76 76),Z1206,Z1206⟩,⟨Z2055,(R Z5527 u112 112),Z2055,Z2055⟩,⟨Z2822,Z6906,Z2822,Z2822⟩⟩,⟨⟨(R u43 Z519 43),Z3875,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1409 u92 92),(R Z5020 u76 76),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2236 107),(R Z5828 u112 112),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2983,(R Z7114 u88 88),Z2983,Z2983⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4184 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1616,(R (R Z5104 u78 78) u93 93),Z1616,Z1616⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6320,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u94 Z3188 94),(R Z7423 u88 88),(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩⟩,⟨⟨⟨Z174,Z3531,(R Z7626 u64 64),Z174⟩,⟨(R u22 Z1111 22),Z4822,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1939,(R Z5188 u78 78),Z1939,Z1939⟩,⟨Z2681,(R Z6794 u88 88),Z2681,Z2681⟩⟩,⟨⟨Z363,Z3718,Z7815,Z363⟩,⟨Z1278,(R Z4972 u76 76),Z1278,Z1278⟩,⟨Z2079,(R Z5612 u112 112),Z2079,Z2079⟩,⟨Z2847,(R Z6949 u92 92),Z2847,Z2847⟩⟩,⟨⟨(R u16 Z582 16),Z4004,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1428,(R Z5036 u76 76),Z1428,Z1428⟩,⟨(R u43 Z2252 43),(R Z5863 u112 112),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z2999,(R Z7217 u92 92),Z2999,Z2999⟩⟩,⟨⟨Z957,Z4464,Z957,Z957⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5122 u78 78) u112 112),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 (R Z2521 u81 81) 113),Z6418,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,⟨Z3246,(R Z7448 u92 92),Z3246,Z3246⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3263,Z7464,(R u1 Z6 1)⟩,⟨Z968,(R Z4571 u112 112),Z968,Z968⟩,⟨Z1754,(R Z5128 u78 78),Z1754,Z1754⟩,⟨(R u49 Z2527 49),Z6438,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z188 u76 76),Z3545,(R Z7631 u64 64),(R Z188 u76 76)⟩,⟨(R (R u22 Z1120 22) u30 30),Z4846,(R (R u22 Z1120 22) u30 30),(R (R u22 Z1120 22) u30 30)⟩,⟨Z1962,Z5194,Z1962,Z1962⟩,⟨(R u113 Z2713 113),Z6800,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u16 Z368 16),Z3735,(R Z7850 u64 64),(R u16 Z368 16)⟩,⟨(R (R Z1302 u81 81) u93 93),(R Z4977 u76 76),(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨Z2088,(R Z5644 u112 112),Z2088,Z2088⟩,⟨Z2859,(R Z6961 u92 92),Z2859,Z2859⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4051 u76 76) u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1433,(R Z5041 u76 76),Z1433,Z1433⟩,⟨(R u45 Z2298 45),(R Z5868 u112 112),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u107 Z3031 107),(R Z7227 u88 88),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3317,(R Z7506 u88 88),(R u1 Z37 1)⟩,⟨Z995,(R Z4735 u76 76),Z995,Z995⟩,⟨(R u43 Z1789 43),(R (R Z5144 u78 78) u93 93),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2576 49),(R (R Z6490 u64 64) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z244,Z3582,(R (R (R Z7651 u64 64) u88 88) u92 92),Z244⟩,⟨Z1163,(R (R Z4905 u76 76) u78 78),Z1163,Z1163⟩,⟨Z1991,(R Z5272 u112 112),Z1991,Z1991⟩,⟨Z2763,(R Z6826 u88 88),Z2763,Z2763⟩⟩,⟨⟨(R u65 Z434 65),Z3794,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1330 u30 30),(R Z4993 u76 76),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2178,Z5707,Z2178,Z2178⟩,⟨(R Z2889 u88 88),(R Z6982 u92 92),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4103 u76 76) u112 112),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u94 (R (R Z1571 u78 78) u86 86) 94),(R Z5057 u78 78),(R u94 (R (R Z1571 u78 78) u86 86) 94),(R u94 (R (R Z1571 u78 78) u86 86) 94)⟩,⟨(R u109 Z2320 109),Z6088,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3083,Z7269,Z3083,Z3083⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3375,(R Z7567 u88 88),(R u65 Z70 65)⟩,⟨Z1018,(R Z4752 u78 78),Z1018,Z1018⟩,⟨Z1856,(R (R Z5160 u78 78) u112 112),Z1856,Z1856⟩,⟨Z2645,(R Z6650 u64 64),Z2645,Z2645⟩⟩,⟨⟨Z300,Z3620,(R Z7690 u92 92),Z300⟩,⟨Z1193,(R Z4923 u76 76),Z1193,Z1193⟩,⟨Z2043,(R Z5352 u93 93),Z2043,Z2043⟩,⟨Z2801,Z6870,Z2801,Z2801⟩⟩,⟨⟨Z484,Z3854,Z484,Z484⟩,⟨Z1363,(R (R Z5009 u76 76) u93 93),Z1363,Z1363⟩,⟨(R u43 Z2224 43),(R Z5763 u112 112),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2962,(R Z7035 u64 64),Z2962,Z2962⟩⟩,⟨⟨(R u16 Z790 16),(R Z4156 u78 78),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1590,(R Z5076 u78 78),Z1590,Z1590⟩,⟨(R u45 Z2337 45),(R Z6230 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 Z3137 109),Z7407,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨Z157,Z3488,(R Z7593 u92 92),Z157⟩,⟨(R (R Z1091 u81 81) u86 86),Z4772,(R (R Z1091 u81 81) u86 86),(R (R Z1091 u81 81) u86 86)⟩,⟨Z1887,(R Z5177 u78 78),Z1887,Z1887⟩,⟨Z2669,(R Z6752 u88 88),Z2669,Z2669⟩⟩,⟨⟨Z343,Z3680,(R (R Z7753 u64 64) u92 92),Z343⟩,⟨(R u22 Z1214 22),(R Z4942 u76 76),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2060,(R Z5561 u112 112),Z2060,Z2060⟩,⟨Z2834,Z6932,Z2834,Z2834⟩⟩,⟨⟨(R u107 Z551 107),Z3880,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1415,(R Z5025 u76 76),Z1415,Z1415⟩,⟨(R u107 Z2241 107),(R Z5838 u112 112),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2988,Z7189,Z2988,Z2988⟩⟩,⟨⟨Z924,(R Z4236 u112 112),Z924,Z924⟩,⟨(R Z1621 u93 93),(R Z5109 u78 78),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u49 Z2505 49),Z6344,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u94 Z3200 94),(R Z7429 u88 88),(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3295,(R Z7485 u64 64),(R u65 Z20 65)⟩,⟨Z980,(R Z4656 u112 112),Z980,Z980⟩,⟨Z1770,(R Z5132 u78 78),Z1770,Z1770⟩,⟨(R u49 Z2532 49),(R Z6448 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z193 u76 76),Z3553,(R Z7638 u88 88),(R Z193 u76 76)⟩,⟨Z1150,(R Z4855 u93 93),Z1150,Z1150⟩,⟨Z1968,(R Z5242 u112 112),Z1968,Z1968⟩,⟨(R u113 Z2720 113),(R Z6808 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u16 Z373 16),Z3758,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1307,(R Z4981 u76 76),Z1307,Z1307⟩,⟨(R Z2099 u112 112),(R Z5660 u93 93),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨(R Z2864 u64 64),Z6968,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4056 u76 76),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1477,(R Z5045 u76 76),Z1477,Z1477⟩,⟨(R u45 Z2306 45),(R Z5992 u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 Z3041 107),(R Z7234 u88 88),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3322,(R Z7510 u88 88),(R u1 Z41 1)⟩,⟨Z999,(R (R Z4740 u76 76) u93 93),Z999,Z999⟩,⟨(R u43 Z1802 43),(R Z5148 u78 78),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2602 113),Z6520,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u22 Z263 22),Z3591,(R (R Z7666 u64 64) u88 88),(R u22 Z263 22)⟩,⟨Z1170,(R (R (R Z4910 u76 76) u78 78) u93 93),Z1170,Z1170⟩,⟨Z1995,Z5288,Z1995,Z1995⟩,⟨Z2774,(R Z6840 u92 92),Z2774,Z2774⟩⟩,⟨⟨Z455,Z3811,Z455,Z455⟩,⟨(R u94 Z1340 94),(R (R Z4997 u76 76) u112 112),(R u94 Z1340 94),(R u94 Z1340 94)⟩,⟨Z2203,(R Z5721 u93 93),Z2203,Z2203⟩,⟨(R u49 Z2902 49),(R Z6993 u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u16 Z778 16),(R Z4116 u76 76),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1576,(R (R Z5062 u78 78) u93 93),Z1576,Z1576⟩,⟨(R u109 Z2325 109),(R Z6100 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3100 u92 92),Z7281,(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3418,(R Z7574 u88 88),(R u1 Z91 1)⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R Z4757 u78 78) u93 93),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1863,(R Z5164 u78 78),Z1863,Z1863⟩,⟨Z2650,(R Z6710 u64 64),Z2650,Z2650⟩⟩,⟨⟨Z320,Z3641,Z7708,Z320⟩,⟨(R Z1197 u88 88),(R Z4927 u76 76),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2048,(R Z5385 u112 112),Z2048,Z2048⟩,⟨Z2815,Z6874,Z2815,Z2815⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3861,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1383,(R Z5013 u76 76),Z1383,Z1383⟩,⟨(R u107 Z2228 107),(R Z5780 u112 112),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2970,(R Z7070 u88 88),Z2970,Z2970⟩⟩,⟨⟨(R u16 Z794 16),(R (R Z4169 u78 78) u112 112),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1603,(R (R Z5083 u78 78) u112 112),Z1603,Z1603⟩,⟨(R u109 Z2361 109),Z6300,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3158,Z7412,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z161,Z3495,Z7608,Z161⟩,⟨(R u22 Z1098 22),Z4787,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R u45 Z1892 45),(R Z5181 u78 78),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2674,(R Z6763 u64 64),Z2674,Z2674⟩⟩,⟨⟨Z350,Z3707,(R Z7763 u92 92),Z350⟩,⟨Z1219,(R Z4951 u76 76),Z1219,Z1219⟩,⟨Z2064,(R Z5577 u112 112),Z2064,Z2064⟩,⟨Z2838,(R Z6936 u92 92),Z2838,Z2838⟩⟩,⟨⟨(R u107 Z558 107),Z3884,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1419,(R Z5029 u76 76),Z1419,Z1419⟩,⟨(R u43 Z2245 43),(R Z5845 u112 112),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2992,Z7198,Z2992,Z2992⟩⟩,⟨⟨(R (R Z932 u81 81) u86 86),(R Z4401 u112 112),(R (R Z932 u81 81) u86 86),(R (R Z932 u81 81) u86 86)⟩,⟨(R u16 Z1631 16),(R Z5113 u78 78),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2509 113),(R Z6364 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3205,(R (R Z7433 u64 64) u88 88),Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3303,(R Z7491 u92 92),(R u65 Z25 65)⟩,⟨(R Z986 u81 81),(R Z4696 u112 112),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1775,(R Z5136 u78 78),Z1775,Z1775⟩,⟨(R u113 Z2552 113),(R Z6461 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3569,(R (R Z7642 u64 64) u88 88),(R u65 Z225 65)⟩,⟨Z1154,(R Z4884 u112 112),Z1154,Z1154⟩,⟨Z1981,Z5250,Z1981,Z1981⟩,⟨Z2734,(R Z6817 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z392,Z3762,Z392,Z392⟩,⟨Z1315,(R Z4985 u76 76),Z1315,Z1315⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5675 u112 112),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2868,(R (R Z6972 u88 88) u92 92),Z2868,Z2868⟩⟩,⟨⟨Z724,(R Z4076 u76 76),Z724,Z724⟩,⟨(R Z1489 u30 30),(R (R Z5049 u76 76) u112 112),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2311 45),Z6034,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3052,(R Z7238 u92 92),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3327,(R Z7524 u92 92),(R u65 Z62 65)⟩,⟨Z1003,(R Z4744 u76 76),Z1003,Z1003⟩,⟨(R u107 Z1827 107),(R (R Z5152 u78 78) u112 112),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2616 113),(R Z6541 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z269,Z3596,(R (R Z7681 u64 64) u88 88),Z269⟩,⟨Z1185,(R (R Z4914 u76 76) u78 78),Z1185,Z1185⟩,⟨Z2012,(R Z5303 u112 112),Z2012,Z2012⟩,⟨(R Z2783 u86 86),(R Z6844 u92 92),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨Z472,Z3827,Z472,Z472⟩,⟨(R u94 Z1350 94),(R Z5001 u76 76),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u43 Z2210 43),(R (R Z5738 u93 93) u112 112),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2946,(R Z6998 u92 92),Z2946,Z2946⟩⟩,⟨⟨(R u16 Z782 16),(R Z4124 u78 78),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1582,(R Z5066 u78 78),Z1582,Z1582⟩,⟨Z2329,(R Z6124 u88 88),Z2329,Z2329⟩,⟨(R Z3104 u92 92),Z7288,(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3452,(R Z7578 u92 92),(R u65 Z117 65)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z4761 u78 78),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1876,(R Z5168 u78 78),Z1876,Z1876⟩,⟨Z2654,(R Z6721 u92 92),Z2654,Z2654⟩⟩,⟨⟨Z331,Z3656,Z7727,Z331⟩,⟨(R u22 Z1203 22),(R Z4931 u76 76),(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨Z2052,(R Z5411 u112 112),Z2052,Z2052⟩,⟨Z2819,Z6902,Z2819,Z2819⟩⟩,⟨⟨(R Z510 u78 78),Z3868,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1404,(R Z5017 u76 76),Z1404,Z1404⟩,⟨(R u107 Z2233 107),(R Z5802 u112 112),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2976,(R Z7094 u64 64),Z2976,Z2976⟩⟩,⟨⟨(R u16 Z801 16),(R Z4175 u78 78),(R u16 Z801 16),(R u16 Z801 16)⟩,⟨Z1607,(R Z5087 u78 78),Z1607,Z1607⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6308,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7420,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Z166,Z3512,Z7614,Z166⟩,⟨(R u22 Z1105 22),Z4795,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R u109 Z1925 109),(R (R Z5185 u78 78) u112 112),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2678,Z6789,Z2678,Z2678⟩⟩,⟨⟨Z356,Z3713,(R (R Z7768 u64 64) u92 92),Z356⟩,⟨Z1255,(R Z4969 u76 76),Z1255,Z1255⟩,⟨Z2069,(R Z5593 u112 112),Z2069,Z2069⟩,⟨Z2843,Z6944,Z2843,Z2843⟩⟩,⟨⟨(R u16 Z576 16),(R Z3980 u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1423,(R Z5033 u76 76),Z1423,Z1423⟩,⟨(R u43 Z2249 43),(R Z5855 u112 112),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2996,(R Z7205 u92 92),Z2996,Z2996⟩⟩,⟨⟨Z941,Z4448,Z941,Z941⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),(R Z5117 u78 78),(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨(R u113 Z2515 113),(R Z6409 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3235 u64 64),(R Z7443 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3313 u112 112),(R Z7500 u64 64),(R u65 Z32 65)⟩,⟨Z991,Z4712,Z991,Z991⟩,⟨Z1780,(R (R Z5140 u78 78) u93 93),Z1780,Z1780⟩,⟨(R u113 Z2556 113),(R Z6480 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3577,(R (R Z7647 u88 88) u92 92),(R u65 Z232 65)⟩,⟨Z1159,(R Z4896 u112 112),Z1159,Z1159⟩,⟨Z1986,(R Z5260 u93 93),Z1986,Z1986⟩,⟨(R u22 Z2750 22),(R Z6822 u88 88),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z3771,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1322,(R Z4989 u76 76),Z1322,Z1322⟩,⟨Z2155,(R Z5698 u112 112),Z2155,Z2155⟩,⟨Z2878,(R Z6978 u88 88),Z2878,Z2878⟩⟩,⟨⟨Z762,(R Z4092 u76 76),Z762,Z762⟩,⟨(R u94 (R (R (R Z1566 u78 78) u86 86) u93 93) 94),(R Z5053 u76 76),(R u94 (R (R (R Z1566 u78 78) u86 86) u93 93) 94),(R u94 (R (R (R Z1566 u78 78) u86 86) u93 93) 94)⟩,⟨(R u109 Z2315 109),Z6052,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3075 u64 64),(R Z7251 u92 92),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3352,(R Z7529 u92 92),(R u65 Z66 65)⟩,⟨Z1007,(R Z4748 u76 76),Z1007,Z1007⟩,⟨Z1843,(R Z5156 u78 78),Z1843,Z1843⟩,⟨Z2633,(R Z6562 u92 92),Z2633,Z2633⟩⟩,⟨⟨(R Z296 u86 86),Z3615,(R Z7685 u88 88),(R Z296 u86 86)⟩,⟨Z1189,(R (R Z4918 u76 76) u78 78),Z1189,Z1189⟩,⟨Z2021,Z5307,Z2021,Z2021⟩,⟨Z2787,Z6860,Z2787,Z2787⟩⟩,⟨⟨Z477,Z3843,Z477,Z477⟩,⟨(R Z1357 u92 92),(R (R Z5005 u76 76) u93 93),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u43 Z2216 43),(R (R Z5746 u93 93) u112 112),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2958,Z7023,Z2958,Z2958⟩⟩,⟨⟨(R u16 Z786 16),(R (R Z4148 u78 78) u93 93),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1586,(R Z5070 u78 78),Z1586,Z1586⟩,⟨(R u45 Z2333 45),(R Z6186 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u45 Z3121 45),(R Z7399 u88 88),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3460,(R Z7587 u64 64),(R u65 Z130 65)⟩,⟨(R u22 Z1051 22),(R Z4765 u78 78),(R u22 Z1051 22),(R u22 Z1051 22)⟩,⟨Z1882,(R Z5172 u78 78),Z1882,Z1882⟩,⟨Z2663,Z6742,Z2663,Z2663⟩⟩,⟨⟨Z335,Z3671,(R Z7732 u64 64),Z335⟩,⟨Z1208,(R Z4935 u76 76),Z1208,Z1208⟩,⟨Z2056,Z5529,Z2056,Z2056⟩,⟨Z2823,(R Z6907 u92 92),Z2823,Z2823⟩⟩,⟨⟨(R u43 Z522 43),Z3876,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1410 u92 92),(R Z5021 u76 76),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2237 107),(R Z5829 u112 112),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2984,(R (R Z7117 u64 64) u88 88),Z2984,Z2984⟩⟩,⟨⟨Z883,(R Z4188 u78 78),Z883,Z883⟩,⟨Z1617,(R Z5105 u78 78),Z1617,Z1617⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6332,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u94 Z3191 94),(R (R Z7424 u88 88) u92 92),(R u94 Z3191 94),(R u94 Z3191 94)⟩⟩⟩,⟨⟨⟨Z179,Z3533,Z7627,Z179⟩,⟨(R u22 Z1114 22),(R Z4833 u112 112),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1943,(R Z5189 u78 78),Z1943,Z1943⟩,⟨(R u49 Z2688 49),Z6795,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u16 Z364 16),Z3719,(R Z7816 u64 64),(R u16 Z364 16)⟩,⟨Z1283,(R Z4973 u76 76),Z1283,Z1283⟩,⟨Z2081,Z5626,Z2081,Z2081⟩,⟨Z2850,Z6955,Z2850,Z2850⟩⟩,⟨⟨Z589,Z4012,Z589,Z589⟩,⟨Z1429,(R (R Z5037 u76 76) u112 112),Z1429,Z1429⟩,⟨(R u107 Z2270 107),(R Z5864 u112 112),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u43 Z3005 43),Z7219,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z958,(R Z4472 u93 93),Z958,Z958⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5123 u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2522,Z6422,Z2522,Z2522⟩,⟨Z3258,(R Z7449 u92 92),Z3258,Z3258⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3291,(R Z7467 u64 64),(R u1 Z9 1)⟩,⟨Z970,(R Z4572 u112 112),Z970,Z970⟩,⟨Z1755,(R Z5129 u78 78),Z1755,Z1755⟩,⟨(R u49 Z2529 49),Z6440,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3546,(R Z7632 u64 64),(R Z189 u76 76)⟩,⟨(R (R u22 Z1121 22) u30 30),(R Z4849 u93 93),(R (R u22 Z1121 22) u30 30),(R (R u22 Z1121 22) u30 30)⟩,⟨Z1964,(R Z5203 u112 112),Z1964,Z1964⟩,⟨(R u113 Z2714 113),Z6801,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z369,Z3737,(R Z7851 u64 64),Z369⟩,⟨(R Z1304 u81 81),(R Z4978 u76 76),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2091,(R Z5645 u112 112),Z2091,Z2091⟩,⟨(R Z2861 u64 64),Z6963,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u45 Z637 45),(R (R Z4052 u76 76) u78 78),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1434,(R (R Z5042 u76 76) u112 112),Z1434,Z1434⟩,⟨(R u45 Z2299 45),Z5972,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3033 107),(R (R Z7228 u88 88) u92 92),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3318,(R Z7507 u88 88),(R u1 Z38 1)⟩,⟨Z996,(R Z4737 u76 76),Z996,Z996⟩,⟨(R u43 Z1792 43),(R (R Z5145 u78 78) u93 93),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2579 49),(R (R Z6492 u64 64) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z247,Z3583,(R Z7663 u88 88),Z247⟩,⟨Z1164,(R (R Z4907 u76 76) u78 78),Z1164,Z1164⟩,⟨Z1992,Z5273,Z1992,Z1992⟩,⟨Z2768,(R Z6827 u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z437 65),Z3795,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1333 u30 30),(R Z4994 u76 76),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨Z2195,(R (R Z5712 u93 93) u112 112),Z2195,Z2195⟩,⟨(R Z2890 u88 88),Z6988,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4104 u76 76) u112 112),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1572,(R Z5059 u78 78),Z1572,Z1572⟩,⟨(R u109 Z2322 109),Z6094,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3089,Z7270,Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3413,(R (R Z7568 u88 88) u92 92),(R u65 Z71 65)⟩,⟨Z1019,(R Z4754 u78 78),Z1019,Z1019⟩,⟨Z1858,(R Z5161 u78 78),Z1858,Z1858⟩,⟨Z2646,Z6677,Z2646,Z2646⟩⟩,⟨⟨Z314,Z3632,(R Z7693 u92 92),Z314⟩,⟨Z1194,(R Z4924 u76 76),Z1194,Z1194⟩,⟨Z2044,Z5357,Z2044,Z2044⟩,⟨Z2804,Z6871,Z2804,Z2804⟩⟩,⟨⟨Z485,Z3858,Z485,Z485⟩,⟨Z1365,(R (R Z5010 u76 76) u93 93),Z1365,Z1365⟩,⟨(R u43 Z2225 43),(R Z5769 u112 112),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2963,(R Z7036 u64 64),Z2963,Z2963⟩⟩,⟨⟨(R u16 Z791 16),(R Z4160 u78 78),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1591,(R (R Z5077 u78 78) u93 93),Z1591,Z1591⟩,⟨(R u45 Z2338 45),Z6294,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u109 Z3139 109),Z7408,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨Z158,Z3489,(R Z7594 u92 92),Z158⟩,⟨(R (R (R Z1093 u81 81) u86 86) u93 93),(R Z4773 u93 93),(R (R (R Z1093 u81 81) u86 86) u93 93),(R (R (R Z1093 u81 81) u86 86) u93 93)⟩,⟨Z1888,(R (R Z5178 u78 78) u112 112),Z1888,Z1888⟩,⟨Z2671,(R Z6754 u92 92),Z2671,Z2671⟩⟩,⟨⟨Z346,Z3683,(R Z7757 u92 92),Z346⟩,⟨(R u22 Z1215 22),(R Z4943 u76 76),(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨Z2061,Z5563,Z2061,Z2061⟩,⟨Z2835,Z6933,Z2835,Z2835⟩⟩,⟨⟨(R u107 Z554 107),Z3881,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1416,(R Z5026 u76 76),Z1416,Z1416⟩,⟨Z2242,Z5839,Z2242,Z2242⟩,⟨Z2989,(R Z7190 u88 88),Z2989,Z2989⟩⟩,⟨⟨Z929,Z4280,Z929,Z929⟩,⟨(R Z1622 u93 93),(R (R Z5110 u78 78) u112 112),(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨(R u113 Z2506 113),Z6350,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u94 Z3202 94),(R Z7430 u88 88),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3297,(R Z7487 u64 64),(R u65 Z21 65)⟩,⟨(R Z983 u81 81),(R Z4676 u112 112),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1771,(R (R Z5133 u78 78) u112 112),Z1771,Z1771⟩,⟨(R u113 Z2549 113),(R Z6452 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z194,Z3561,(R Z7639 u88 88),Z194⟩,⟨Z1151,(R Z4863 u112 112),Z1151,Z1151⟩,⟨Z1972,Z5243,Z1972,Z1972⟩,⟨(R u113 Z2725 113),Z6810,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z380,Z3759,Z380,Z380⟩,⟨Z1309,(R Z4982 u76 76),Z1309,Z1309⟩,⟨(R Z2100 u112 112),(R Z5661 u93 93),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨(R Z2865 u64 64),Z6969,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z4060 u76 76),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1484,(R Z5046 u76 76),Z1484,Z1484⟩,⟨(R u45 Z2307 45),Z6006,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u107 Z3042 107),(R Z7235 u88 88),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3324,(R (R Z7511 u64 64) u88 88),(R u1 Z43 1)⟩,⟨Z1000,(R Z4741 u76 76),Z1000,Z1000⟩,⟨(R u107 Z1815 107),(R Z5149 u78 78),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2605 113),Z6526,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u22 Z264 22),Z3593,(R Z7668 u88 88),(R u22 Z264 22)⟩,⟨Z1171,(R (R Z4911 u76 76) u78 78),Z1171,Z1171⟩,⟨Z1997,Z5291,Z1997,Z1997⟩,⟨Z2777,(R Z6841 u92 92),Z2777,Z2777⟩⟩,⟨⟨Z459,Z3813,Z459,Z459⟩,⟨Z1341,(R Z4998 u76 76),Z1341,Z1341⟩,⟨Z2204,(R (R Z5727 u93 93) u112 112),Z2204,Z2204⟩,⟨(R u113 Z2928 113),(R Z6994 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z779 16),(R Z4120 u76 76),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1577,(R Z5063 u78 78),Z1577,Z1577⟩,⟨(R u109 Z2326 109),Z6112,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3101 u92 92),Z7283,(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3434,(R Z7575 u88 88),(R u1 Z92 1)⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z4758 u78 78),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1866,(R Z5165 u78 78),Z1866,Z1866⟩,⟨Z2651,Z6716,Z2651,Z2651⟩⟩,⟨⟨Z328,Z3652,(R Z7711 u64 64),Z328⟩,⟨(R Z1198 u88 88),(R Z4928 u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2049,(R Z5403 u112 112),Z2049,Z2049⟩,⟨Z2816,(R Z6883 u64 64),Z2816,Z2816⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z3862,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1385,(R Z5014 u76 76),Z1385,Z1385⟩,⟨(R u107 Z2229 107),(R Z5781 u112 112),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2971,(R Z7072 u92 92),Z2971,Z2971⟩⟩,⟨⟨(R u16 Z795 16),(R (R Z4171 u78 78) u112 112),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1604,(R Z5084 u78 78),Z1604,Z1604⟩,⟨(R u109 Z2363 109),(R Z6302 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3179 u64 64),(R Z7413 u92 92),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨Z162,Z3496,Z7609,Z162⟩,⟨(R u22 Z1099 22),(R Z4788 u93 93),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1913,(R Z5182 u78 78),Z1913,Z1913⟩,⟨Z2675,Z6779,Z2675,Z2675⟩⟩,⟨⟨Z351,Z3708,(R Z7764 u92 92),Z351⟩,⟨Z1220,(R Z4966 u76 76),Z1220,Z1220⟩,⟨Z2065,(R Z5578 u112 112),Z2065,Z2065⟩,⟨Z2839,Z6940,Z2839,Z2839⟩⟩,⟨⟨(R Z559 u76 76),Z3885,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1420,(R Z5030 u76 76),Z1420,Z1420⟩,⟨(R u43 Z2246 43),(R Z5846 u112 112),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2993,Z7200,Z2993,Z2993⟩⟩,⟨⟨(R Z933 u81 81),(R Z4403 u112 112),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u16 Z1642 16),(R Z5114 u78 78),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 Z2511 113),(R Z6402 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3211,(R Z7434 u92 92),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3305,Z7493,(R u65 Z27 65)⟩,⟨(R Z988 u81 81),(R Z4700 u112 112),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1777,(R Z5137 u78 78),Z1777,Z1777⟩,⟨(R u113 Z2553 113),(R Z6464 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3572,(R (R Z7644 u88 88) u92 92),(R u65 Z226 65)⟩,⟨Z1155,(R Z4889 u112 112),Z1155,Z1155⟩,⟨Z1982,Z5251,Z1982,Z1982⟩,⟨(R u22 Z2743 22),(R Z6818 u88 88),(R u22 Z2743 22),(R u22 Z2743 22)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3763,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1316,(R (R Z4986 u76 76) u112 112),Z1316,Z1316⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5682 u112 112),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2869,(R Z6974 u88 88),Z2869,Z2869⟩⟩,⟨⟨(R u16 Z732 16),(R (R Z4080 u76 76) u93 93),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R Z1490 u30 30),(R (R Z5050 u76 76) u112 112),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2312 45),Z6042,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3067,Z7244,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3328,(R Z7525 u92 92),(R u65 Z63 65)⟩,⟨Z1004,(R Z4745 u76 76),Z1004,Z1004⟩,⟨(R u107 Z1828 107),(R Z5153 u78 78),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2617 113),(R Z6552 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z277,Z3606,(R Z7682 u88 88),Z277⟩,⟨Z1186,(R (R Z4915 u76 76) u78 78),Z1186,Z1186⟩,⟨Z2017,(R Z5304 u112 112),Z2017,Z2017⟩,⟨(R Z2784 u86 86),(R Z6846 u92 92),(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨Z474,Z3829,Z474,Z474⟩,⟨(R u94 Z1351 94),(R (R Z5002 u76 76) u93 93),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u43 Z2212 43),(R (R Z5743 u93 93) u112 112),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2947,(R Z6999 u92 92),Z2947,Z2947⟩⟩,⟨⟨(R u16 Z783 16),(R Z4128 u78 78),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1583,(R Z5067 u78 78),Z1583,Z1583⟩,⟨(R u45 Z2330 45),Z6160,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3105,(R Z7289 u64 64),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3455,Z7584,(R u65 Z126 65)⟩,⟨Z1042,(R Z4762 u78 78),Z1042,Z1042⟩,⟨Z1877,(R Z5169 u78 78),Z1877,Z1877⟩,⟨Z2659,Z6725,Z2659,Z2659⟩⟩,⟨⟨Z332,Z3658,Z7728,Z332⟩,⟨(R u22 Z1204 22),(R (R Z4932 u76 76) u112 112),(R u22 Z1204 22),(R u22 Z1204 22)⟩,⟨Z2053,Z5412,Z2053,Z2053⟩,⟨Z2820,Z6904,Z2820,Z2820⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z3873,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R Z1407 u92 92),(R Z5018 u76 76),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2234 107),Z5803,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2978,(R Z7095 u88 88),Z2978,Z2978⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4176 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1608,(R Z5102 u78 78),Z1608,Z1608⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6310 u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3183 u30 30),Z7421,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨Z167,Z3527,(R Z7617 u64 64),Z167⟩,⟨(R u22 Z1107 22),Z4798,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R u109 Z1930 109),(R (R Z5186 u78 78) u112 112),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2679,(R Z6792 u64 64),Z2679,Z2679⟩⟩,⟨⟨Z357,Z3715,Z7813,Z357⟩,⟨Z1266,(R Z4970 u76 76),Z1266,Z1266⟩,⟨Z2076,Z5597,Z2076,Z2076⟩,⟨Z2844,(R Z6945 u64 64),Z2844,Z2844⟩⟩,⟨⟨(R u16 Z577 16),Z3984,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1426,(R Z5034 u76 76),Z1426,Z1426⟩,⟨(R u43 Z2250 43),(R Z5856 u112 112),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2997,(R Z7215 u88 88),Z2997,Z2997⟩⟩,⟨⟨Z953,(R Z4452 u112 112),Z953,Z953⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5119 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2516 113),(R Z6410 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3236 u64 64),(R Z7445 u92 92),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z3314 u112 112),(R Z7501 u88 88),(R (R u65 Z34 65) u81 81)⟩,⟨Z992,Z4724,Z992,Z992⟩,⟨Z1781,(R (R Z5141 u78 78) u93 93),Z1781,Z1781⟩,⟨(R u113 Z2557 113),(R Z6484 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3578,(R (R Z7648 u88 88) u92 92),(R u65 Z233 65)⟩,⟨Z1160,(R Z4897 u112 112),Z1160,Z1160⟩,⟨Z1988,(R (R Z5263 u93 93) u112 112),Z1988,Z1988⟩,⟨(R u22 Z2754 22),(R Z6823 u88 88),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3773,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1323,(R Z4990 u76 76),Z1323,Z1323⟩,⟨Z2175,(R Z5699 u112 112),Z2175,Z2175⟩,⟨Z2880,(R Z6979 u88 88),Z2880,Z2880⟩⟩,⟨⟨Z764,(R Z4096 u76 76),Z764,Z764⟩,⟨(R u94 (R (R Z1568 u78 78) u93 93) 94),(R Z5054 u76 76),(R u94 (R (R Z1568 u78 78) u93 93) 94),(R u94 (R (R Z1568 u78 78) u93 93) 94)⟩,⟨(R u109 Z2316 109),(R Z6056 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3076,(R Z7253 u92 92),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3357,(R (R Z7530 u64 64) u92 92),(R u65 Z67 65)⟩,⟨Z1008,(R Z4749 u76 76),Z1008,Z1008⟩,⟨Z1849,(R Z5157 u78 78),Z1849,Z1849⟩,⟨Z2636,(R Z6564 u92 92),Z2636,Z2636⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z3616,(R (R Z7686 u64 64) u88 88),(R (R Z297 u78 78) u86 86)⟩,⟨Z1190,(R (R Z4919 u76 76) u78 78),Z1190,Z1190⟩,⟨Z2032,Z5328,Z2032,Z2032⟩,⟨Z2795,Z6863,Z2795,Z2795⟩⟩,⟨⟨Z478,Z3845,Z478,Z478⟩,⟨Z1360,(R (R Z5006 u76 76) u93 93),Z1360,Z1360⟩,⟨(R u43 Z2219 43),(R Z5747 u93 93),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨Z2959,Z7031,Z2959,Z2959⟩⟩,⟨⟨(R u16 Z787 16),(R Z4149 u78 78),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1587,(R Z5071 u78 78),Z1587,Z1587⟩,⟨(R u45 Z2334 45),(R Z6188 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 Z3124 45),(R Z7401 u92 92),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩⟩,⟨⟨⟨Z139,Z3463,(R Z7589 u92 92),Z139⟩,⟨Z1056,(R Z4766 u78 78),Z1056,Z1056⟩,⟨Z1884,(R (R Z5173 u78 78) u112 112),Z1884,Z1884⟩,⟨Z2665,(R Z6747 u64 64),Z2665,Z2665⟩⟩,⟨⟨Z336,Z3672,(R Z7743 u92 92),Z336⟩,⟨Z1210,(R Z4936 u76 76),Z1210,Z1210⟩,⟨Z2057,(R (R Z5537 u93 93) u112 112),Z2057,Z2057⟩,⟨Z2828,Z6913,Z2828,Z2828⟩⟩,⟨⟨(R u43 Z528 43),Z3877,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R Z1411 u92 92),(R Z5022 u76 76),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2238 107),(R Z5830 u112 112),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2985,Z7125,Z2985,Z2985⟩⟩,⟨⟨(R u22 Z894 22),Z4200,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1618,(R Z5106 u78 78),Z1618,Z1618⟩,⟨(R Z2456 u64 64),Z6334,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u94 Z3193 94),(R Z7426 u88 88),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩⟩,⟨⟨⟨Z180,Z3536,Z7628,Z180⟩,⟨(R (R u22 Z1116 22) u30 30),Z4834,(R (R u22 Z1116 22) u30 30),(R (R u22 Z1116 22) u30 30)⟩,⟨Z1950,(R Z5190 u78 78),Z1950,Z1950⟩,⟨(R u49 Z2700 49),(R Z6796 u92 92),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z365,Z3721,(R Z7841 u64 64),Z365⟩,⟨Z1284,(R (R Z4974 u76 76) u112 112),Z1284,Z1284⟩,⟨Z2082,(R Z5638 u112 112),Z2082,Z2082⟩,⟨Z2852,(R Z6958 u64 64),Z2852,Z2852⟩⟩,⟨⟨Z618,(R Z4032 u112 112),Z618,Z618⟩,⟨Z1430,(R Z5038 u76 76),Z1430,Z1430⟩,⟨(R u107 Z2271 107),(R Z5865 u112 112),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u43 Z3009 43),Z7223,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z959,(R Z4496 u112 112),Z959,Z959⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5124 u78 78),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2524 49),Z6426,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3260,(R Z7450 u92 92),Z3260,Z3260⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33003 ok33003)
