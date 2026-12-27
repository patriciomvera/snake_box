import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1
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
private def s21767 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878285499884830736) (lf 57349) (lf 57349)) (node (lf 6641602578041397330052) (lf 1080962878159061044) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 100949364644900102929465358) (lf 1153029266679037972) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 132507057873069)) (node (node (lf 92918464454789) (lf 131952938975299) (lf 92918464454789) (lf 92918464454789)) (node (lf 130853293572238) (lf 139651667968076) (lf 130853293572238) (lf 130853293572238)) (node (lf 134704470204565) (lf 1153052359242137662) (lf 134704470204565) (lf 134704470204565)) (lf 16443547829)) (node (node (lf 10035389090457605734408) (lf 7600815242275805528080) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1384601) (lf 122606687879206) (lf 1384601) (lf 1384601)) (lf 9224371956932425629850) (lf 3244301)) (node (node (lf 1261056275853246472) (lf 12080021532) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 8412670170696942895236) (lf 1152998479547695112) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7852564517) (lf 3457353))) (node (node (node (lf 1597575) (lf 837759151089598488) (lf 1597575) (lf 1597575)) (node (lf 26940786663461) (lf 7600878312461798129716) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535523123217) (lf 1071961175657136190) (lf 44535523123217) (lf 44535523123217)) (lf 140203907735787)) (node (node (lf 9597722763) (lf 1008906383028650038) (lf 9597722763) (lf 9597722763)) (node (lf 102816619585683) (lf 1004392885984198664) (lf 102816619585683) (lf 102816619585683)) (lf 1777815) (lf 16577896681)) (node (node (lf 1204243) (lf 113259361976336) (lf 1204243) (lf 1204243)) (node (lf 3959857181) (lf 1044957720103157796) (lf 3959857181) (lf 3959857181)) (lf 778271) (lf 3522841)) (node (node (lf 12550627467) (lf 16107044892) (lf 12550627467) (lf 12550627467)) (node (lf 99135164195684672269221896) (lf 8560036922513145774088) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 7449927719) (lf 3359067))) (node (node (node (lf 10000343173) (lf 107214866432028) (lf 10000343173) (lf 10000343173)) (node (lf 1044928033423917192) (lf 9371783759039157452854) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 132505178595533) (lf 1153012775078117412) (lf 132505178595533) (lf 132505178595533)) (lf 62129856913457)) (node (node (lf 112711552835717) (lf 1008916278633300040) (lf 112711552835717) (lf 112711552835717)) (node (lf 64324987297813) (lf 122606285062156) (lf 64324987297813) (lf 64324987297813)) (lf 5973286937) (lf 16846250171)) (node (node (lf 83417800140907063963435012) (lf 6863008534118911098904) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 140200551866551) (lf 1044957720505810986) (lf 140200551866551) (lf 140200551866551)) (lf 9445746397716005191840) (lf 3227943)) (node (node (lf 8191210140627843072142) (lf 102265185058846) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 15772262603) (lf 9002947931467330224136) (lf 15772262603) (lf 15772262603)) (lf 16175145191) (lf 3342691))) (node (node (node (lf 10134610055) (lf 10940039198) (lf 10134610055) (lf 10134610055)) (node (lf 1062944631225090188) (lf 9371873833230728282170) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132505178546321) (lf 1153055656166457382) (lf 132505178546321) (lf 132505178546321)) (lf 1085498367919587536)) (node (node (lf 113810124972175) (lf 16107044899) (lf 113810124972175) (lf 113810124972175)) (node (lf 12282388647) (lf 1004410478573158414) (lf 12282388647) (lf 12282388647)) (lf 679963) (lf 17249067233)) (node (node (lf 3691192343) (lf 10603446300) (lf 3691192343) (lf 3691192343)) (node (lf 1663171) (lf 1004417078864248894) (lf 1663171) (lf 1663171)) (lf 1892547) (lf 3244349)) (node (node (lf 1351843) (lf 100066832859176) (lf 1351843) (lf 1351843)) (node (lf 130306960662733) (lf 720657313769357326) (lf 130306960662733) (lf 130306960662733)) (lf 8255299691) (lf 3228021)))) (node (node (node (node (lf 155655) (lf 878304191582781456) (lf 155655) (lf 155655)) (node (lf 8412526040113556504708) (lf 12215222326) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8781650092566125297862) (lf 1153055654958497812) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 132507057627309)) (node (node (lf 6198790635083801870468) (lf 139651064365182) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7583703081) (lf 123159530176596) (lf 7583703081) (lf 7583703081)) (node (lf 9002984002601856041108) (lf 8781695128555888640080) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 8523800691)) (node (node (lf 88520417992841) (lf 810742500590780432) (lf 88520417992841) (lf 88520417992841)) (node (lf 4228341803) (lf 122608298491966) (lf 4228341803) (lf 4228341803)) (lf 6510321693) (lf 3375377)) (node (node (lf 10805780617) (lf 954863182198259740) (lf 10805780617) (lf 10805780617)) (node (lf 5302181895) (lf 7674512142180183867400) (lf 5302181895) (lf 5302181895)) (lf 15638241477) (lf 3457357))) (node (node (node (lf 1335443) (lf 954870333587488792) (lf 1335443) (lf 1335443)) (node (lf 57727649128487) (lf 102266661453876) (lf 57727649128487) (lf 57727649128487)) (node (lf 53331750395977) (lf 1044949473497514064) (lf 53331750395977) (lf 53331750395977)) (lf 16175194343)) (node (node (lf 7453250302387237781643) (lf 900827140340645946) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8929043885775664726162) (lf 1004407179635572744) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1827015) (lf 2105577)) (node (node (lf 3422773267) (lf 139647641436176) (lf 3422773267) (lf 3422773267)) (node (lf 4228341815) (lf 122606686961702) (lf 4228341815) (lf 4228341815)) (lf 1826975) (lf 3440927)) (node (node (lf 10551960965571011592206) (lf 92369580261406) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 114912455598217) (lf 1153014972222357512) (lf 114912455598217) (lf 114912455598217)) (lf 15638257863) (lf 3318163))) (node (node (node (lf 11074117765) (lf 116561319460892) (lf 11074117765) (lf 11074117765)) (node (lf 10994736881380117200906) (lf 113261912113206) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 114912858284177) (lf 1153019372147982372) (lf 114912858284177) (lf 114912858284177)) (lf 13577312605488510795824)) (node (node (lf 918828891447050372) (lf 1144024269602144328) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702322573477) (lf 122604942131212) (lf 134702322573477) (lf 134702322573477)) (lf 14564368537) (lf 14093884496544365527102)) (node (node (lf 117108257235091) (lf 102264782405656) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819292319) (lf 122608297689136) (lf 12819292319) (lf 12819292319)) (lf 876645) (lf 3244331)) (node (node (lf 123705863954577) (lf 113260301500446) (lf 123705863954577) (lf 123705863954577)) (node (lf 1679437) (lf 1153055654153191432) (lf 1679437) (lf 1679437)) (lf 16175145189) (lf 3342697))) (node (node (node (lf 13356032135) (lf 900827139132686376) (lf 13356032135) (lf 13356032135)) (node (lf 12819194023) (lf 131953878499386) (lf 12819194023) (lf 12819194023)) (node (lf 8855378520966094717072) (lf 1153049059365027882) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 8255348851)) (node (node (lf 10671480967) (lf 17046986878) (lf 10671480967) (lf 10671480967)) (node (lf 12282290327) (lf 1071979316391034894) (lf 12282290327) (lf 12282290327)) (lf 104576584825608356753915930) (lf 3187075)) (node (node (lf 10671562903) (lf 918826688060915740) (lf 10671562903) (lf 10671562903)) (node (lf 97926681079912863791333380) (lf 140752455188542) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1925283) (lf 3440961)) (node (node (lf 55528894308389) (lf 102265856147496) (lf 55528894308389) (lf 55528894308389)) (node (lf 8707854109071898132676) (lf 140747018207246) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16846266603) (lf 3449251)))) (node (node (node (node (lf 1106053) (lf 1080971122617221136) (lf 1106053) (lf 1106053)) (node (lf 10847144904496058220550) (lf 1080976072298594380) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8781650092016033906830) (lf 104464342564912) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1080994217999302828)) (node (node (lf 7379454317793767399558) (lf 12080144436) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 63225610018867) (lf 131956428636256) (lf 63225610018867) (lf 63225610018867)) (node (lf 729111) (lf 1153052362060709992) (lf 729111) (lf 729111)) (lf 2023655)) (node (node (lf 114909770817677) (lf 8855247882485865283600) (lf 114909770817677) (lf 114909770817677)) (node (lf 855786745484361882) (lf 129757338665068) (lf 855786745484361882) (lf 855786745484361882)) (lf 15101305045) (lf 3178773)) (node (node (lf 2080612379) (lf 918844280247222300) (lf 2080612379) (lf 2080612379)) (node (lf 13490512007) (lf 6125057697579801018376) (lf 13490512007) (lf 13490512007)) (lf 15906676901) (lf 3539279))) (node (node (node (lf 872488965) (lf 13087473688) (lf 872488965) (lf 872488965)) (node (lf 57727112224777) (lf 113261777895476) (lf 57727112224777) (lf 57727112224777)) (node (lf 53331750395921) (lf 1071984265401319528) (lf 53331750395921) (lf 53331750395921)) (lf 17114718443)) (node (node (lf 9887797105876965343236) (lf 12482723875) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3557187621) (lf 1004417075240370184) (lf 3557187621) (lf 3557187621)) (lf 1630359) (lf 2056315)) (node (node (lf 12013756563) (lf 6715326495137909162008) (lf 12013756563) (lf 12013756563)) (node (lf 8523341879) (lf 1044957720237375526) (lf 8523341879) (lf 8523341879)) (lf 1585320401457348696) (lf 3178789)) (node (node (lf 86441664369572064459407374) (lf 11544018974) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8560262142083443769540) (lf 7674647250169005228040) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16577781927) (lf 3473761))) (node (node (node (lf 13221798021) (lf 548892) (lf 13221798021) (lf 13221798021)) (node (lf 15772115115) (lf 123157516910646) (lf 15772115115) (lf 15772115115)) (node (lf 123709085556937) (lf 1153049058962374692) (lf 123709085556937) (lf 123709085556937)) (lf 132507192107217)) (node (node (lf 43432789794827) (lf 13691805772) (lf 43432789794827) (lf 43432789794827)) (node (lf 16443154581) (lf 1099000914021089292) (lf 16443154581) (lf 16443154581)) (lf 1777865) (lf 141304358985967)) (node (node (lf 117110136283269) (lf 112160387203096) (lf 117110136283269) (lf 117110136283269)) (node (lf 1144019321196298398) (lf 127558314950704) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 876611) (lf 3211569)) (node (node (lf 123156108132504) (lf 131951999451166) (lf 123156108132504) (lf 123156108132504)) (node (lf 59928551661581) (lf 87970325856268) (lf 59928551661581) (lf 59928551661581)) (lf 16175145161) (lf 3162479))) (node (node (node (lf 22541666230281) (lf 11274838056) (lf 22541666230281) (lf 22541666230281)) (node (lf 16040583339) (lf 8265069196502723313736) (lf 16040583339) (lf 16040583339)) (node (lf 1745107) (lf 1044949469739221040) (lf 1745107) (lf 1745107)) (lf 16846315699)) (node (node (lf 9346855575561) (lf 6715299469142098378768) (lf 9346855575561) (lf 9346855575561)) (node (lf 12282405017) (lf 1004396185324437524) (lf 12282405017) (lf 12282405017)) (lf 2056413) (lf 3293443)) (node (node (lf 12282224791) (lf 11274616860) (lf 12282224791) (lf 12282224791)) (node (lf 112713432342661) (lf 1071979320820219984) (lf 112713432342661) (lf 112713432342661)) (lf 7315726437) (lf 3547567)) (node (node (lf 10773348921001831055364) (lf 112161460944936) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8707854107422429315212) (lf 936836693356052500) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16040943819) (lf 3359103)))) (node (node (node (node (lf 1597573) (lf 13087408144) (lf 1597573) (lf 1597573)) (node (lf 15503532199) (lf 15033794656) (lf 15503532199) (lf 15503532199)) (node (lf 62127843434573) (lf 130852622024752) (lf 62127843434573) (lf 62127843434573)) (lf 69826438291535)) (node (node (lf 2885787659) (lf 878304194132918326) (lf 2885787659) (lf 2885787659)) (node (lf 102816619602099) (lf 1004379691844468744) (lf 102816619602099) (lf 102816619602099)) (lf 974871) (lf 17114783975)) (node (node (lf 936828446616682632) (lf 9371765723749927010320) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1126002723126591642) (lf 1004393987374891044) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1826911) (lf 3375385)) (node (node (lf 10671579283) (lf 13690830876) (lf 10671579283) (lf 10671579283)) (node (lf 1646665) (lf 8781388844198808289288) (lf 1646665) (lf 1646665)) (lf 1892455) (lf 3539285))) (node (node (node (lf 2483134469) (lf 13087637532) (lf 2483134469) (lf 2483134469)) (node (lf 11342749833) (lf 131953475846196) (lf 11342749833) (lf 11342749833)) (node (lf 62127843385361) (lf 140753461575790) (lf 62127843385361) (lf 62127843385361)) (lf 1974385)) (node (node (lf 112711552835723) (lf 1144021520219095098) (lf 112711552835723) (lf 112711552835723)) (node (lf 64324987412501) (lf 1099000913752653832) (lf 64324987412501) (lf 64324987412501)) (lf 5973385289) (lf 17114816755)) (node (node (lf 29139004497941) (lf 92369177608216) (lf 29139004497941) (lf 29139004497941)) (node (lf 69823216705567) (lf 122606955397162) (lf 69823216705567) (lf 69823216705567)) (lf 141302345474257) (lf 3309861)) (node (node (lf 105014031999119) (lf 7600878300367170224158) (lf 105014031999119) (lf 105014031999119)) (node (lf 8560262142083443769480) (lf 1153029265873731592) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 13282160193960349040680) (lf 3162467))) (node (node (node (lf 2617319431) (lf 900827138461597726) (lf 2617319431) (lf 2617319431)) (node (lf 130303739125901) (lf 109963645616186) (lf 130303739125901) (lf 130303739125901)) (node (lf 123709085556881) (lf 140748628820006) (lf 123709085556881) (lf 123709085556881)) (lf 141303419347153)) (node (node (lf 113809185431691) (lf 14228676692) (lf 113809185431691) (lf 113809185431691)) (node (lf 11437512784544503578646) (lf 1004392886386851854) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1007709) (lf 9445881521099197104318)) (node (node (lf 954862087049461892) (lf 131951596797976) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 565315) (lf 17181696048) (lf 565315) (lf 565315)) (lf 1990885) (lf 3227955)) (node (node (lf 303139) (lf 7600869298665473605672) (lf 303139) (lf 303139)) (node (lf 130306155323595) (lf 1153019370537369612) (lf 130306155323595) (lf 130306155323595)) (lf 8855486620552901755048) (lf 3457393))) (node (node (node (lf 79790579942186610048679940) (lf 109964250415176) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 16040386703) (lf 8265069198701746569292) (lf 16040386703) (lf 16040386703)) (node (lf 1744981) (lf 1153055656971763762) (lf 1744981) (lf 1744981)) (lf 13724904574675183108148)) (node (node (lf 26939175837705) (lf 1143993478645252112) (lf 26939175837705) (lf 26939175837705)) (node (lf 1499289) (lf 1044957719029415956) (lf 1499289) (lf 1499289)) (lf 2056403) (lf 3547567)) (node (node (lf 1261021641035644936) (lf 112161729380380) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 117111747289221) (lf 140753059438696) (lf 117111747289221) (lf 117111747289221)) (lf 7852630117) (lf 3342663)) (node (node (lf 95119098552453) (lf 131952670539816) (lf 95119098552453) (lf 95119098552453)) (node (lf 61028197556239) (lf 1153014973027663892) (lf 61028197556239) (lf 61028197556239)) (lf 1639371844329750628) (lf 3506559))))) (node (node (node (node (node (lf 90117) (lf 107212047613968) (lf 90117) (lf 90117)) (node (lf 8412526040113757855906) (lf 12081004596) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 100949364644900102929432590) (lf 8781587009179482718228) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 130307900154029)) (node (node (lf 110511187435657) (lf 131954482970736) (lf 110511187435657) (lf 110511187435657)) (node (lf 130854635782286) (lf 116562057658446) (lf 130854635782286) (lf 130854635782286)) (node (lf 9003002018649834406084) (lf 1153035866970128452) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16443416757)) (node (node (lf 79724190736521) (lf 8264898028930557345808) (lf 79724190736521) (lf 79724190736521)) (node (lf 100067639099544) (lf 122606956314666) (lf 100067639099544) (lf 100067639099544)) (lf 1810525) (lf 3293453)) (node (node (lf 10805780631) (lf 900819985864507420) (lf 10805780631) (lf 10805780631)) (node (lf 8412670172895966150788) (lf 7674485120582419595272) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 6778560549) (lf 3539273))) (node (node (node (lf 1204363) (lf 878304192119652376) (lf 1204363) (lf 1204363)) (node (lf 22542605918217) (lf 100067638165556) (lf 22542605918217) (lf 22542605918217)) (node (lf 62128917192783) (lf 140750240350270) (lf 62128917192783) (lf 62128917192783)) (lf 16175194347)) (node (node (lf 11476770955) (lf 12215148598) (lf 11476770955) (lf 11476770955)) (node (lf 133603213631667) (lf 1004393985495842824) (lf 133603213631667) (lf 133603213631667)) (lf 1728711) (lf 17248985321)) (node (node (lf 1543675923) (lf 116557896908816) (lf 1543675923) (lf 1543675923)) (node (lf 434205) (lf 1071979317867429924) (lf 434205) (lf 434205)) (lf 1843423) (lf 3391773)) (node (node (lf 1946329101) (lf 17046683676) (lf 1946329101) (lf 1946329101)) (node (lf 99135754527527676485877768) (lf 8781397851398063046664) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 6912794663) (lf 3391835))) (node (node (node (lf 11074084997) (lf 109964249595932) (lf 11074084997) (lf 11074084997)) (node (lf 1342104577679573002) (lf 109963377180726) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 114912858316945) (lf 1153014974101405732) (lf 114912858316945) (lf 114912858316945)) (lf 62129856716849)) (node (node (lf 774698310208405636) (lf 1080973874818842696) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12148170917) (lf 1004392886252634124) (lf 12148170917) (lf 12148170917)) (lf 15101272277) (lf 2089087)) (node (node (lf 83418980840616371454885892) (lf 7600878297068635340824) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12819325087) (lf 1071979318270083114) (lf 12819325087) (lf 12819325087)) (lf 9445746397716005126304) (lf 3326247)) (node (node (lf 8191210140077751713934) (lf 9371783745845017919518) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13758980235) (lf 1153035862943596552) (lf 13758980235) (lf 13758980235)) (lf 132506789404873) (lf 3178857))) (node (node (node (lf 11208351879) (lf 10603749406) (lf 11208351879) (lf 11208351879)) (node (lf 129753983303820) (lf 116560715481146) (lf 129753983303820) (lf 129753983303820)) (node (lf 132506252353681) (lf 140748897255466) (lf 132506252353681) (lf 132506252353681)) (lf 1153054011731804368)) (node (node (lf 13892722831) (lf 16107044931) (lf 13892722831) (lf 13892722831)) (node (lf 12282388631) (lf 1004417075643023374) (lf 12282388631) (lf 12282388631)) (lf 1007691) (lf 141304358904033)) (node (node (lf 2080563207) (lf 819747494782369820) (lf 2080563207) (lf 2080563207)) (node (lf 1613893) (lf 1044957721847988286) (lf 1613893) (lf 1613893)) (lf 1892515) (lf 3277117)) (node (node (lf 1368227) (lf 7600896320263237877800) (lf 1368227) (lf 1368227)) (node (lf 130306155323533) (lf 882793497424855054) (lf 130306155323533) (lf 130306155323533)) (lf 7449960523) (lf 3277173)))) (node (node (node (node (lf 548871) (lf 900827137522073616) (lf 548871) (lf 548871)) (node (lf 1368103) (lf 12483657786) (lf 1368103) (lf 1368103)) (node (lf 8191291231262545068174) (lf 140748495519780) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1080994218402152652)) (node (node (lf 7379382255801213173892) (lf 1080962874132160564) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7583703057) (lf 9371954912317672259668) (lf 7583703057) (lf 7583703057)) (node (lf 9003002017000365523092) (lf 1153052360450097232) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8523800631)) (node (node (lf 114909770817679) (lf 819749699845537808) (lf 114909770817679) (lf 114909770817679)) (node (lf 3959840811) (lf 122608701145156) (lf 3959840811) (lf 3959840811)) (lf 6241820749) (lf 3440913)) (node (node (lf 14563942553) (lf 12214255644) (lf 14563942553) (lf 14563942553)) (node (lf 98531217785703672605851654) (lf 1153002877594271752) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15638241445) (lf 3359055))) (node (node (node (lf 1597587) (lf 1008895936929988632) (lf 1597587) (lf 1597587)) (node (lf 57727112241161) (lf 9371783757939645825076) (lf 57727112241161) (lf 57727112241161)) (node (lf 62127843418185) (lf 1062963872007028816) (lf 62127843418185) (lf 62127843418185)) (lf 140203907735759)) (node (node (lf 1155085) (lf 918841538850160698) (lf 1155085) (lf 1155085)) (node (lf 8929061900174174208146) (lf 936823494854443016) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 2023647) (lf 2105561)) (node (node (lf 10134659219) (lf 756688302966538264) (lf 10134659219) (lf 10134659219)) (node (lf 4228341791) (lf 1004407181648838694) (lf 4228341791) (lf 4228341791)) (lf 1843297) (lf 3473695)) (node (node (lf 10551960982613777399830) (lf 9371702681051725103134) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 128107668906181) (lf 936823494652854280) (lf 128107668906181) (lf 128107668906181)) (lf 15638257831) (lf 3375457))) (node (node (node (lf 13221601413) (lf 131954482479132) (lf 13221601413) (lf 13221601413)) (node (lf 12550774955) (lf 9371873831031705026614) (lf 12550774955) (lf 12550774955)) (node (lf 132506252353743) (lf 1153029267752779812) (lf 132506252353743) (lf 132506252353743)) (lf 13577312605488242360368)) (node (node (lf 918828891648401540) (lf 927853686511222860) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 134702322573461) (lf 1004410478438940684) (lf 134702322573461) (lf 134702322573461)) (lf 15101272265) (lf 14093884494345342271550)) (node (node (lf 117110136283283) (lf 9371783742546483036184) (lf 117110136283283) (lf 117110136283283)) (node (lf 17114325175) (lf 116011630624816) (lf 17114325175) (lf 17114325175)) (lf 942181) (lf 3309867)) (node (node (lf 123705863905425) (lf 9371873817837565493278) (lf 123705863905425) (lf 123705863905425)) (node (lf 42336231399437) (lf 1152999579327774732) (lf 42336231399437) (lf 42336231399437)) (lf 132506789388489) (lf 3178861))) (node (node (node (lf 7305658333200028598407) (lf 918841537642201128) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11476983951) (lf 139650460008506) (lf 11476983951) (lf 11476983951)) (node (lf 8855446076609906966672) (lf 140749434142768) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 7852679219)) (node (node (lf 13892837519) (lf 17047249022) (lf 13892837519) (lf 13892837519)) (node (lf 105015642841255) (lf 1099000914155307022) (lf 105015642841255) (lf 105015642841255)) (lf 1827037) (lf 3195139)) (node (node (lf 12282175639) (lf 927833887449874460) (lf 12282175639) (lf 12282175639)) (node (lf 97926681115941660810297348) (lf 1062972120760156228) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1990851) (lf 3473729)) (node (node (lf 55528088969221) (lf 9371783751342576058408) (lf 55528088969221) (lf 55528088969221)) (node (lf 8117504253868195217548) (lf 1153035863346249742) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 15906726091) (lf 3187075)))) (node (node (node (node (lf 1138821) (lf 9663963152) (lf 1138821) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 13691617356) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1712209) (lf 114359947362352) (lf 1712209) (lf 1712209)) (lf 1957999)) (node (node (lf 7379454317793767399556) (lf 13087703092) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 92484965266054652776169490) (lf 139653010145376) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 778263) (lf 2023607)) (node (node (lf 114909770817673) (lf 98965710602256) (lf 114909770817673) (lf 114909770817673)) (node (lf 1126004372998078634) (lf 130856850292846) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 15101305037) (lf 3227925)) (node (node (lf 2080595987) (lf 13422362652) (lf 2080595987) (lf 2080595987)) (node (lf 15503843527) (lf 738665108900970504) (lf 15503843527) (lf 15503843527)) (lf 16443547845) (lf 3375445))) (node (node (node (lf 1409359877) (lf 1144021517937393688) (lf 1409359877) (lf 1409359877)) (node (lf 57727649128457) (lf 116560312827956) (lf 57727649128457) (lf 57727649128457)) (node (lf 62127843418129) (lf 140753058922600) (lf 62127843418129) (lf 62127843418129)) (lf 17114718439)) (node (node (lf 9887797112474035109892) (lf 12483584058) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 3557187605) (lf 1044957718224109576) (lf 3557187605) (lf 3557187605)) (lf 2023575) (lf 8523833459)) (node (node (lf 7748434236364146507923) (lf 6862900447727854010392) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8523341855) (lf 1062972118746890278) (lf 8523341855) (lf 8523341855)) (lf 1585320401457348688) (lf 3195173)) (node (node (lf 105014166282395) (lf 1144008873956327454) (lf 105014166282395) (lf 105014166282395)) (node (lf 7969930299079227113608) (lf 1153019370268934152) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15503777959) (lf 3490145))) (node (node (node (lf 7231862348606289805445) (lf 1597468) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8633913990596238000266) (lf 9371954895824997842998) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 132505178579145) (lf 1153052357497307172) (lf 132505178579145) (lf 132505178579145)) (lf 132507192074449)) (node (node (lf 43432789794823) (lf 1144026468625399884) (lf 43432789794823) (lf 43432789794823)) (node (lf 134702322458773) (lf 140752454778892) (lf 134702322458773) (lf 134702322458773)) (lf 14564270233) (lf 140204310388927)) (node (node (lf 810731505810817156) (lf 113259898847256) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 516145) (lf 129757338239024) (lf 516145) (lf 516145)) (lf 106994141370981130044981282) (lf 3244337)) (node (node (lf 123156108132496) (lf 139648580960286) (lf 123156108132496) (lf 123156108132496)) (node (lf 100344827939109294114947140) (lf 936836692819181580) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16175145129) (lf 3211631))) (node (node (node (lf 40133852274697) (lf 13087604776) (lf 40133852274697) (lf 40133852274697)) (node (lf 16040419471) (lf 116561655005256) (lf 16040419471) (lf 16040419471)) (node (lf 1728707) (lf 140751447654448) (lf 1728707) (lf 1728707)) (lf 9224480056519836713138)) (node (node (lf 26939175854093) (lf 83572547584016) (lf 26939175854093) (lf 26939175854093)) (node (lf 1499317) (lf 122605479002132) (lf 1499317) (lf 1499317)) (lf 1810587) (lf 3318163)) (node (node (lf 12282159239) (lf 1144006672784883740) (lf 12282159239) (lf 12282159239)) (node (lf 125908377215173) (lf 1062977070374420584) (lf 125908377215173) (lf 125908377215173)) (lf 7852597349) (lf 3178821)) (node (node (lf 88255274414891845003001860) (lf 8265069178910537269288) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8707854109071898083468) (lf 140748226986004) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16040943787) (lf 3383707)))) (node (node (node (node (lf 1138823) (lf 107212584484888) (lf 1138823) (lf 1138823)) (node (lf 12282290311) (lf 16107536496) (lf 12282290311) (lf 12282290311)) (node (lf 44535523155985) (lf 17181179952) (lf 44535523155985) (lf 44535523155985)) (lf 13503584177088541573222)) (node (node (lf 2885804043) (lf 900827140072210486) (lf 2885804043) (lf 2885804043)) (node (lf 133602945179827) (lf 1004380791356112904) (lf 133602945179827) (lf 133602945179827)) (lf 103367511432038938879508502) (lf 17114783927)) (node (node (lf 936836693155233932) (lf 102264245534736) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 9224227823600260169882) (lf 1004396186398179364) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 794719) (lf 3408153)) (node (node (lf 10671579275) (lf 13825064988) (lf 10671579275) (lf 10671579275)) (node (lf 44535120437257) (lf 1153011673687425032) (lf 44535120437257) (lf 44535120437257)) (lf 7449944167) (lf 3359063))) (node (node (node (lf 2483200005) (lf 107214463729692) (lf 2483200005) (lf 2483200005)) (node (lf 15637749925) (lf 139650057355316) (lf 15637749925) (lf 15637749925)) (node (lf 62128917192721) (lf 747687701318516772) (lf 62128917192721) (lf 62128917192721)) (lf 62129856946281)) (node (node (lf 95117487743109) (lf 918844288233209928) (lf 95117487743109) (lf 95117487743109)) (node (lf 3557072917) (lf 140752454746120) (lf 3557072917) (lf 3557072917)) (lf 5973385241) (lf 17114816747)) (node (node (lf 46731190542357) (lf 11543969816) (lf 46731190542357) (lf 46731190542357)) (node (lf 69823216672799) (lf 1004407181917274154) (lf 69823216672799) (lf 69823216672799)) (lf 141302345375905) (lf 3326245)) (node (node (lf 8191075032088930599054) (lf 100066161770526) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8560262142083443753096) (lf 8560226073697495678984) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 108807456308923179341512744) (lf 3195235))) (node (node (node (lf 2617368583) (lf 918841536971112478) (lf 2617368583) (lf 2617368583)) (node (lf 130303739076749) (lf 112162668904506) (lf 130303739076749) (lf 130303739076749)) (node (lf 132505178579089) (lf 1153029267886997542) (lf 132505178579089) (lf 132505178579089)) (lf 141303419314385)) (node (node (lf 9731956871) (lf 1144030866671910996) (lf 9731956871) (lf 9731956871)) (node (lf 11437512780695877238806) (lf 1004393985898496014) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 761883) (lf 9445881518900173848766)) (node (node (lf 954862087250813060) (lf 139648178307096) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 581699) (lf 1004410480989077554) (lf 581699) (lf 581699)) (lf 1876163) (lf 3359031)) (node (node (lf 319523) (lf 8855247895680004816936) (lf 319523) (lf 319523)) (node (lf 130305886871749) (lf 1153029266142167052) (lf 130305886871749) (lf 130305886871749)) (lf 1925227) (lf 3482023))) (node (node (node (lf 79791760605864921497911300) (lf 112161730093132) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16040583311) (lf 113263388508236) (lf 16040583311) (lf 16040583311)) (node (lf 64327135043605) (lf 8560226103384309628990) (lf 64327135043605) (lf 64327135043605)) (lf 16443662549)) (node (node (lf 44533509398537) (lf 86871082516496) (lf 44533509398537) (lf 44533509398537)) (node (lf 12148088985) (lf 1062972117538930708) (lf 12148088985) (lf 12148088985)) (lf 2056395) (lf 3178761)) (node (node (lf 10330573011789929414664) (lf 131952938975260) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 8412670172896167502018) (lf 1099008066416705644) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7315693637) (lf 3375433)) (node (node (lf 125905692598437) (lf 139649252048936) (lf 125905692598437) (lf 125905692598437)) (node (lf 61028197523471) (lf 936830091722620948) (lf 61028197523471) (lf 61028197523471)) (lf 13429734148749317144652) (lf 3539327))))) (node (node (node (node (node (lf 155653) (lf 94567664214032) (lf 155653) (lf 155653)) (node (lf 8412490009117514285188) (lf 1144013272942362676) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 100949364644899552838074382) (lf 1153035863748902932) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 132507057823949)) (node (node (lf 110512261177481) (lf 1409187) (lf 110512261177481) (lf 110512261177481)) (node (lf 130854635749518) (lf 8855446074954330406990) (lf 130854635749518) (lf 130854635749518)) (node (lf 8117540287063797563540) (lf 1153052359644790852) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1103514964915290292)) (node (node (lf 88520417992845) (lf 8855193839290336739344) (lf 88520417992845) (lf 88520417992845)) (node (lf 1531963) (lf 14966587440) (lf 1531963) (lf 1531963)) (lf 6510321749) (lf 3211535)) (node (node (lf 10805780629) (lf 918834384642424860) (lf 10805780629) (lf 10805780629)) (node (lf 1630279) (lf 1152999579059339272) (lf 1630279) (lf 1630279)) (lf 15906709733) (lf 3375437))) (node (node (node (lf 1335435) (lf 900827138058944536) (lf 1335435) (lf 1335435)) (node (lf 57727112241189) (lf 9371765743541136310324) (lf 57727112241189) (lf 57727112241189)) (node (lf 53331750412305) (lf 936856485370658884) (lf 53331750412305) (lf 53331750412305)) (lf 140203907735783)) (node (node (lf 10403045515) (lf 13087719478) (lf 10403045515) (lf 10403045515)) (node (lf 6863008549520194945170) (lf 1004396184519131144) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 2023635) (lf 2105589)) (node (node (lf 1812111379) (lf 123154966773776) (lf 1812111379) (lf 1812111379)) (node (lf 173726729928732) (lf 140752454975524) (lf 173726729928732) (lf 173726729928732)) (lf 1827023) (lf 3359007)) (node (node (lf 10478164980977407000588) (lf 6715371534432717832222) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 128106595147973) (lf 1153012773199069192) (lf 128106595147973) (lf 128106595147973)) (lf 16040927463) (lf 3440987))) (node (node (node (lf 13221568645) (lf 112163272884252) (lf 13221568645) (lf 13221568645)) (node (lf 1342130966965346338) (lf 7600977392753112088630) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 123709085573321) (lf 1044925280483147812) (lf 123709085573321) (lf 123709085573321)) (lf 62129722695729)) (node (node (lf 918813498284261508) (lf 13423108168) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12148170901) (lf 1004393985764278284) (lf 12148170901) (lf 12148170901)) (lf 14564368585) (lf 14093884496544902529118)) (node (node (lf 83418980840616371656237060) (lf 100065759117336) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 17114325179) (lf 1099000916034355242) (lf 17114325179) (lf 17114325179)) (lf 9445746397715736690848) (lf 3162411)) (node (node (lf 88521357598865) (lf 109961766567966) (lf 88521357598865) (lf 88521357598865)) (node (lf 13893197963) (lf 8781695088973470040072) (lf 13893197963) (lf 13893197963)) (lf 15638257865) (lf 3211625))) (node (node (node (lf 13355835527) (lf 13087522846) (lf 13355835527) (lf 13355835527)) (node (lf 1062944631225090188) (lf 123157785346106) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8855446076609906966728) (lf 1153029268155433002) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 1153054011597586640)) (node (node (lf 10671480971) (lf 16107724912) (lf 10671480971) (lf 10671480971)) (node (lf 16577388723) (lf 1044957718626762766) (lf 16577388723) (lf 16577388723)) (lf 614427) (lf 17248952545)) (node (node (lf 3691241495) (lf 837761893560287260) (lf 3691241495) (lf 3691241495)) (node (lf 46734412161093) (lf 1071979319612260414) (lf 46734412161093) (lf 46734412161093)) (lf 1990891) (lf 3350935)) (node (node (lf 1400995) (lf 7822257249148155150376) (lf 1400995) (lf 1400995)) (node (lf 130306960629957) (lf 1098966279539032078) (lf 130306960629957) (lf 130306960629957)) (lf 7449960491) (lf 3309941)))) (node (node (node (node (lf 155659) (lf 918841536031588368) (lf 155659) (lf 155659)) (node (lf 10846928731713944436742) (lf 1144016571477246010) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 8781650092566125297806) (lf 140748629737510) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1080994218401956012)) (node (node (lf 7379454313395251101828) (lf 12080021539) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1369155862660448272) (lf 131955623329876) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 729159) (lf 1153055658985029712) (lf 729159) (lf 729159)) (lf 2023667)) (node (node (lf 88520417976457) (lf 918828891647868944) (lf 88520417976457) (lf 88520417976457)) (node (lf 8254873643) (lf 122609506451536) (lf 8254873643) (lf 8254873643)) (lf 6241820701) (lf 3457297)) (node (node (lf 7969714099905612644488) (lf 900822184887795740) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 13893181639) (lf 936836692550746120) (lf 13893181639) (lf 13893181639)) (lf 16443613413) (lf 3440975))) (node (node (node (lf 7158066364012550996100) (lf 1080971123154092056) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786647049) (lf 109963242962996) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388905489) (lf 1071971071261786192) (lf 44535388905489) (lf 44535388905489)) (lf 17114734831)) (node (node (lf 42333143965709) (lf 954870335869190202) (lf 42333143965709) (lf 42333143965709)) (node (lf 8929061901273685835922) (lf 950373879711924232) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 1826967) (lf 1908953)) (node (node (lf 12013707411) (lf 900803493189877784) (lf 12013707411) (lf 12013707411)) (node (lf 8523341883) (lf 1004410480183771174) (lf 8523341883) (lf 8523341883)) (lf 12986944728738600517712) (lf 3490079)) (node (node (lf 10551960982613777399822) (lf 810742501530304542) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 128106595131529) (lf 1044909887320358920) (lf 128106595131529) (lf 128106595131529)) (lf 16040911047) (lf 3408225))) (node (node (node (lf 11074183301) (lf 286748) (lf 11074183301) (lf 11074183301)) (node (lf 11611234443) (lf 116560447045686) (lf 11611234443) (lf 11611234443)) (node (lf 123709085573265) (lf 1153035864822644772) (lf 123709085573265) (lf 123709085573265)) (lf 132507192107241)) (node (node (lf 1171471) (lf 954875284275494988) (lf 1171471) (lf 1171471)) (node (lf 12148056213) (lf 1044957718492545036) (lf 12148056213) (lf 12148056213)) (lf 1843417) (lf 115457101795695841518534718)) (node (node (lf 117108257235077) (lf 109961363914776) (lf 117108257235077) (lf 117108257235077)) (node (lf 140200551833759) (lf 122608700391472) (lf 140200551833759) (lf 140200551833759)) (lf 876647) (lf 3326251)) (node (node (lf 88521290481808) (lf 116558836432926) (lf 88521290481808) (lf 88521290481808)) (node (lf 44535388872717) (lf 7231790286609372577804) (lf 44535388872717) (lf 44535388872717)) (lf 15638241481) (lf 3244397))) (node (node (node (lf 1122313) (lf 954870334661230632) (lf 1122313) (lf 1122313)) (node (lf 16040419495) (lf 7600977402648716738632) (lf 16040419495) (lf 16040419495)) (node (lf 8855446076609906933904) (lf 140750239547440) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 16443662515)) (node (node (lf 7600770206283894702214) (lf 684626310076760080) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 9076653868811560468630) (lf 140752454795278) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1810643) (lf 3219847)) (node (node (lf 10671546515) (lf 954855485616750620) (lf 10671546515) (lf 10671546515)) (node (lf 97926681115943859833552900) (lf 1099000917779185732) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 8929278100447367282850) (lf 3506497)) (node (node (lf 10773132748219717271556) (lf 109962437656616) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 8707800064226900869260) (lf 87970862727188) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 15906726059) (lf 3219847)))) (node (node (node (node (lf 1204357) (lf 10939924496) (lf 1204357) (lf 1204357)) (node (lf 12282306727) (lf 13825835086) (lf 12282306727) (lf 12282306727)) (node (lf 44535523156041) (lf 127554087092272) (lf 44535523156041) (lf 44535523156041)) (lf 69826572574799)) (node (node (lf 1138699) (lf 1144021519816441908) (lf 1138699) (lf 1138699)) (node (lf 92487031319406406334308386) (lf 139654083887216) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (lf 974919) (lf 17114783987)) (node (node (lf 720655664502898824) (lf 6863008529720864587792) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1126004372998078618) (lf 134155385176180) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 14832804045) (lf 3277077)) (node (node (lf 2080595979) (lf 927853678659469340) (lf 2080595979) (lf 2080595979)) (node (lf 13893165191) (lf 7674584199774221926408) (lf 13893165191) (lf 13893165191)) (lf 16443547813) (lf 3391829))) (node (node (node (lf 2483101701) (lf 107212987154460) (lf 2483101701) (lf 2483101701)) (node (lf 11342766245) (lf 123157382692916) (lf 11342766245) (lf 11342766245)) (node (lf 62128917192777) (lf 1071986464424575084) (lf 62128917192777) (lf 62128917192777)) (lf 17114718415)) (node (node (lf 95117487743115) (lf 12482797626) (lf 95117487743115) (lf 95117487743115)) (node (lf 7852171315) (lf 1062972116733624328) (lf 7852171315) (lf 7852171315)) (lf 9076798002143725928598) (lf 8523833451)) (node (node (lf 1220629) (lf 86871619387416) (lf 1220629) (lf 1220629)) (node (lf 34638576148511) (lf 1071979318001647654) (lf 34638576148511) (lf 34638576148511)) (lf 1585320401457315920) (lf 3227941)) (node (node (lf 88521357582479) (lf 98966650126366) (lf 88521357582479) (lf 88521357582479)) (node (lf 8560226109437932765320) (lf 7674701293364533772296) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1908841) (lf 3514795))) (node (node (node (lf 1105927) (lf 139651063988252) (lf 1105927) (lf 1105927)) (node (lf 95119232770189) (lf 131953610063926) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724066449) (lf 1153055656032239652) (lf 114912724066449) (lf 114912724066449)) (lf 141303419347177)) (node (node (lf 9961593089371192508422) (lf 13826023502) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1499191) (lf 1004384090293698574) (lf 1499191) (lf 1499191)) (lf 1777817) (lf 9445881521099734106334)) (node (node (lf 954846693886673028) (lf 116558433779736) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 21475344432) (lf 130856849883184) (lf 21475344432) (lf 21475344432)) (lf 1892581) (lf 3162419)) (node (node (lf 1008894837821472912) (lf 918828893258481704) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 100344237589254090412032012) (lf 140748226920460) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 132506789159081) (lf 3285391))) (node (node (node (lf 40134926016521) (lf 1144021519011135528) (lf 40134926016521) (lf 40134926016521)) (node (lf 12819161231) (lf 123158724870216) (lf 12819161231) (lf 12819161231)) (node (lf 1990867) (lf 140753326932016) (lf 1990867) (lf 1990867)) (lf 2007157)) (node (node (lf 26939175854089) (lf 756683904920027152) (lf 26939175854089) (lf 26939175854089)) (node (lf 12282306713) (lf 1004407180440879124) (lf 12282306713) (lf 12282306713)) (lf 2056415) (lf 3350935)) (node (node (lf 6715326495144419672198) (lf 98967589650460) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 117111478853765) (lf 1071984269629177960) (lf 117111478853765) (lf 117111478853765)) (lf 7047258181) (lf 3227973)) (node (node (lf 10773348927598900822020) (lf 113260972589096) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1695823) (lf 1153011674492731412) (lf 1695823) (lf 1695823)) (lf 15772246187) (lf 3441023)))) (node (node (node (node (lf 1204359) (lf 107213927677976) (lf 1204359) (lf 1204359)) (node (lf 8486322021408760414342) (lf 1144046258291196016) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 53331750412361) (lf 936853186835775550) (lf 53331750412361) (lf 53331750412361)) (lf 13503521126143666995278)) (node (node (lf 2885902347) (lf 918841538581725238) (lf 2885902347) (lf 2885902347)) (node (lf 102816485367955) (lf 1004384089891045384) (lf 102816485367955) (lf 102816485367955)) (lf 1827033) (lf 16577781943)) (node (node (lf 936836693155233928) (lf 9371783738148436525072) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 483381) (lf 122606552743972) (lf 483381) (lf 483381)) (lf 778319) (lf 3424537)) (node (node (lf 12550660251) (lf 14227767324) (lf 12550660251) (lf 12550660251)) (node (lf 57729259970569) (lf 747672308155727880) (lf 57729259970569) (lf 57729259970569)) (lf 7047274535) (lf 3424599))) (node (node (node (lf 4630814725) (lf 100066497314844) (lf 4630814725) (lf 4630814725)) (node (lf 128104447385737) (lf 7600896327959819272246) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912858317001) (lf 8560036937906308562980) (lf 114912858317001) (lf 114912858317001)) (lf 62129856946257)) (node (node (lf 112709673787525) (lf 927851487487967304) (lf 112709673787525) (lf 112709673787525)) (node (lf 7852171301) (lf 1004380791624548364) (lf 7852171301) (lf 7852171301)) (lf 6510288969) (lf 17114816699)) (node (node (lf 46732801155093) (lf 1144008873553674264) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819325111) (lf 1004410480452206634) (lf 12819325111) (lf 12819325111)) (lf 9445746397716005191888) (lf 3162407)) (node (node (lf 8191210140627843104918) (lf 9371765731446508404766) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5302231115) (lf 8707800026287440527368) (lf 5302231115) (lf 5302231115)) (lf 13282160193960348811304) (lf 3228003))) (node (node (node (lf 9597689991) (lf 954870333990141982) (lf 9597689991) (lf 9597689991)) (node (lf 95119165653132) (lf 8265069188806141919290) (lf 95119165653132) (lf 95119165653132)) (node (lf 132506252353737) (lf 8781695105466144456742) (lf 132506252353737) (lf 132506252353737)) (lf 9445818464107210014928)) (node (node (lf 113809185431687) (lf 15033720928) (lf 113809185431687) (lf 113809185431687)) (node (lf 11437512784544503480342) (lf 122605076348942) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 680011) (lf 9408965512754617893054)) (node (node (lf 1237015) (lf 756691601501437980) (lf 1237015) (lf 1237015)) (node (lf 1614019) (lf 1071979318806954034) (lf 1614019) (lf 1614019)) (lf 1876131) (lf 3424567)) (node (node (lf 352291) (lf 98967321215016) (lf 352291) (lf 352291)) (node (lf 130306155323589) (lf 1153035863212032012) (lf 130306155323589) (lf 130306155323589)) (lf 7449976939) (lf 3506545))) (node (node (node (lf 92918464454791) (lf 112163273670732) (lf 92918464454791) (lf 92918464454791)) (node (lf 104465014505614) (lf 116561923440716) (lf 104465014505614) (lf 104465014505614)) (node (lf 102762089264516544363790356) (lf 8781587032269226901566) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16443662517)) (node (node (lf 10035389090457605750796) (lf 6862945479326081286160) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1482921) (lf 140751649538068) (lf 1482921) (lf 1482921)) (lf 1663131) (lf 3293449)) (node (node (lf 1261056275853262868) (lf 1409052) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 7822338331541218279556) (lf 140753462091886) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7315693605) (lf 3408201)) (node (node (lf 99517413499013) (lf 819754099771097140) (lf 99517413499013) (lf 99517413499013)) (node (lf 100949364644900102929465414) (lf 140747420860436) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1639370194860933196) (lf 107213658325027))))) (node (node (node (node (node (lf 90119) (lf 878301992559493136) (lf 90119) (lf 90119)) (node (lf 8412526037914533249156) (lf 918834391085056054) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 131405666967695) (lf 1153052356423565332) (lf 131405666967695) (lf 131405666967695)) (lf 132507057823917)) (node (node (lf 110512261243017) (lf 1597612) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288670225) (lf 139651802185806) (lf 3288670225) (lf 3288670225)) (node (lf 9003002018649834406036) (lf 8707908152260916215888) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2023543)) (node (node (lf 114908697059469) (lf 92368640737296) (lf 114908697059469) (lf 114908697059469)) (node (lf 4228341811) (lf 122607493185586) (lf 4228341811) (lf 4228341811)) (lf 6510321741) (lf 3293455)) (node (node (lf 10268876937) (lf 927841584031383580) (lf 10268876937) (lf 10268876937)) (node (lf 5302198343) (lf 720657313366704136) (lf 5302198343) (lf 5302198343)) (lf 16443580645) (lf 3391821))) (node (node (node (lf 1597579) (lf 918841536568459288) (lf 1597579) (lf 1597579)) (node (lf 26940786663433) (lf 8855274923874838855732) (lf 26940786663433) (lf 26940786663433)) (node (lf 62127843434513) (lf 140750643003460) (lf 62127843434513) (lf 62127843434513)) (lf 132507192058063)) (node (node (lf 13624500363) (lf 1144021519950659638) (lf 13624500363) (lf 13624500363)) (node (lf 8929061901273753084066) (lf 122604673695752) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 1728663) (lf 2007273)) (node (node (lf 3422724115) (lf 131951059927056) (lf 3422724115) (lf 3422724115)) (node (lf 1564735) (lf 1004396186532397094) (lf 1564735) (lf 1564735)) (lf 2089183) (lf 3408159)) (node (node (lf 1302559) (lf 6862945487022662680606) (lf 1302559) (lf 1302559)) (node (lf 128107132035269) (lf 7674611221371986198536) (lf 128107132035269) (lf 128107132035269)) (lf 16577798375) (lf 3539291))) (node (node (node (lf 10000375941) (lf 116559171977244) (lf 10000375941) (lf 10000375941)) (node (lf 1342130965958639626) (lf 112162400469046) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 132505178595529) (lf 140748494602276) (lf 132505178595529) (lf 132505178595529)) (lf 62129454063665)) (node (node (lf 918828891648401546) (lf 13423370312) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16443154611) (lf 1004396184787566604) (lf 16443154611) (lf 16443154611)) (lf 1777877) (lf 14093884496544902398014)) (node (node (lf 99516071190675) (lf 8264979098121896673304) (lf 99516071190675) (lf 99516071190675)) (node (lf 140200551866527) (lf 122607492284464) (lf 140200551866527) (lf 140200551866527)) (lf 843877) (lf 3195179)) (node (node (lf 123705863954585) (lf 112160789856286) (lf 123705863954585) (lf 123705863954585)) (node (lf 8634004080183119200394) (lf 1153052355618258952) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 15638257833) (lf 3228009))) (node (node (node (lf 11208417415) (lf 878304193193394216) (lf 11208417415) (lf 11208417415)) (node (lf 129753983254668) (lf 9371954898024021098554) (lf 129753983254668) (lf 129753983254668)) (node (lf 8265082710607389065360) (lf 1153035865225297962) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 1990771)) (node (node (lf 13892706443) (lf 1144046259834699888) (lf 13892706443) (lf 13892706443)) (node (lf 12819292327) (lf 1062972117136277518) (lf 12819292327) (lf 12819292327)) (lf 1007643) (lf 141304291786976)) (node (node (lf 10268893331) (lf 900812289282998300) (lf 10268893331) (lf 10268893331)) (node (lf 55530505183301) (lf 1099000917376532542) (lf 55530505183301) (lf 55530505183301)) (lf 1925315) (lf 3375425)) (node (node (lf 1466531) (lf 8264979106917989695528) (lf 1466531) (lf 1466531)) (node (lf 130305886822541) (lf 140748226936846) (lf 130305886822541) (lf 130305886822541)) (lf 16040960235) (lf 3252619)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008895936393117712) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144912192706764834) (lf 13423181896) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 8781650092566125265038) (lf 140748898172970) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1067481769849749676)) (node (node (lf 7379454317793297612932) (lf 12080930868) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1466419) (lf 139652204838996) (lf 1466419) (lf 1466419)) (node (lf 974937) (lf 1153051262549065832) (lf 974937) (lf 974937)) (lf 2089207)) (node (node (lf 114908697043081) (lf 11543904272) (lf 114908697043081) (lf 114908697043081)) (node (lf 105015911276715) (lf 127558315409512) (lf 105015911276715) (lf 105015911276715)) (lf 6241755165) (lf 3522833)) (node (node (lf 1269787) (lf 12482723868) (lf 1269787) (lf 1269787)) (node (lf 15503794375) (lf 140748226887688) (lf 15503794375) (lf 15503794375)) (lf 15906676933) (lf 3457359))) (node (node (node (lf 1089541) (lf 10939990040) (lf 1089541) (lf 1089541)) (node (lf 57727649128485) (lf 112162266251316) (lf 57727649128485) (lf 57727649128485)) (node (lf 62128917192781) (lf 1062977066146562152) (lf 62128917192781) (lf 62128917192781)) (lf 16175194319)) (node (node (lf 9887580933094851559428) (lf 1080971125435793466) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1482805) (lf 936823495659749384) (lf 1482805) (lf 1482805)) (lf 2023623) (lf 1153056760913527000)) (node (node (lf 12013723795) (lf 10200776728) (lf 12013723795) (lf 12013723795)) (node (lf 4228309023) (lf 1004417077253636134) (lf 4228309023) (lf 4228309023)) (lf 12986944728738600517712) (lf 3522847)) (node (node (lf 10551960982613777367054) (lf 837764099294576670) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 128107132035209) (lf 140746615554056) (lf 128107132035209) (lf 128107132035209)) (lf 16040911015) (lf 3440993))) (node (node (node (lf 13221666949) (lf 1335324) (lf 13221666949) (lf 13221666949)) (node (lf 12550758539) (lf 9371900852629469298742) (lf 12550758539) (lf 12550758539)) (node (lf 132505178595473) (lf 8781695104366632828964) (lf 132505178595473) (lf 132505178595473)) (lf 141303419363565)) (node (node (lf 43432789811215) (lf 1080976073842098252) (lf 43432789811215) (lf 43432789811215)) (node (lf 16443154597) (lf 1071979316256817164) (lf 16443154597) (lf 16443154597)) (lf 15101272217) (lf 141304358985975)) (node (node (lf 117110136316053) (lf 8855355973274968883224) (lf 117110136316053) (lf 117110136316053)) (node (lf 17114325151) (lf 122609505796144) (lf 17114325151) (lf 17114325151)) (lf 942187) (lf 3178801)) (node (node (lf 1008894837821472912) (lf 123155906297886) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 51132458639373) (lf 1153002877862707212) (lf 51132458639373) (lf 51132458639373)) (lf 15638241449) (lf 3342701))) (node (node (node (lf 40133852209157) (lf 11275624488) (lf 40133852209157) (lf 40133852209157)) (node (lf 12819193999) (lf 8265060189303468556360) (lf 12819193999) (lf 12819193999)) (node (lf 696403) (lf 140750642249776) (lf 696403) (lf 696403)) (lf 16577880243)) (node (node (lf 1187857) (lf 5829855753602429288464) (lf 1187857) (lf 1187857)) (node (lf 12282405033) (lf 122606285127700) (lf 12282405033) (lf 12282405033)) (lf 1810635) (lf 3252619)) (node (node (lf 10671546503) (lf 1008898681950502940) (lf 10671546503) (lf 10671546503)) (node (lf 117111747322053) (lf 1062972121565462608) (lf 117111747322053) (lf 117111747322053)) (lf 1876069) (lf 3522881)) (node (node (lf 10773348927599102173218) (lf 8265060171711282511912) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 8707854109071898132620) (lf 855771900063236116) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16846282987) (lf 3416479)))) (node (node (node (node (lf 1335429) (lf 9664225296) (lf 1335429) (lf 1335429)) (node (lf 11342766215) (lf 14228488276) (lf 11342766215) (lf 11342766215)) (node (lf 53331750412365) (lf 129753110380592) (lf 53331750412365) (lf 53331750412365)) (lf 69826438324303)) (node (node (lf 1006739467) (lf 837769597188259894) (lf 1006739467) (lf 1006739467)) (node (lf 92487031319405306755432466) (lf 630578720192692232) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 581655) (lf 16577880247)) (node (node (lf 7674566190327676371080) (lf 100065222246416) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1126004372998013082) (lf 17181696160) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 123160135106764) (lf 3293461)) (node (node (lf 3959676955) (lf 954875276826345500) (lf 3959676955) (lf 3959676955)) (node (lf 8486430125394151096454) (lf 8560027915313891016712) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15369543845) (lf 3473749))) (node (node (node (lf 1409392645) (lf 107213658325020) (lf 1409392645) (lf 1409392645)) (node (lf 128104447402121) (lf 9371954894725486215220) (lf 128104447402121) (lf 128104447402121)) (node (lf 53331750363153) (lf 140753327358060) (lf 53331750363153) (lf 53331750363153)) (lf 9372026984762366017742)) (node (node (lf 112709673787531) (lf 13087752250) (lf 112709673787531) (lf 112709673787531)) (node (lf 64324987412517) (lf 1071979315988381704) (lf 64324987412517) (lf 64324987412517)) (lf 6510288981) (lf 8523833403)) (node (node (lf 15944596496403) (lf 6862945483724127797272) (lf 15944596496403) (lf 15944596496403)) (node (lf 69823216705591) (lf 140752454991910) (lf 69823216705591) (lf 69823216705591)) (lf 123709890961569) (lf 3260709)) (node (node (lf 105014166282383) (lf 6863008537417445982238) (lf 105014166282383) (lf 105014166282383)) (node (lf 8560262138234951729288) (lf 7674728314962298044424) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 62129453998121) (lf 3539297))) (node (node (node (lf 1006706695) (lf 756694358199435294) (lf 1006706695) (lf 1006706695)) (node (lf 130303739125925) (lf 139650191573046) (lf 130303739125925) (lf 130303739125925)) (node (lf 132506252353741) (lf 1044926379994775590) (lf 132506252353741) (lf 132506252353741)) (lf 132507057856721)) (node (node (lf 9731956875) (lf 1080980471888609364) (lf 9731956875) (lf 9731956875)) (node (lf 34638307680295) (lf 122606285078542) (lf 34638307680295) (lf 34638307680295)) (lf 761931) (lf 9445881521099733975230)) (node (node (lf 954862087250813074) (lf 123155503644696) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1597507) (lf 134155384815664) (lf 1597507) (lf 1597507)) (lf 1925349) (lf 3195187)) (node (node (lf 123156108083344) (lf 11544100904) (lf 123156108083344) (lf 123156108083344)) (node (lf 100344827939109294114947084) (lf 140746883989516) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 15638012073) (lf 3375473))) (node (node (node (lf 40134926082057) (lf 107214598930486) (lf 40134926082057) (lf 40134926082057)) (node (lf 16040583335) (lf 139651399532616) (lf 16040583335) (lf 16040583335)) (node (lf 1728659) (lf 140753863868464) (lf 1728659) (lf 1728659)) (lf 1675403390463279156)) (node (node (lf 44533509398543) (lf 9663905808) (lf 44533509398543) (lf 44533509398543)) (node (lf 1499305) (lf 1004410478975811604) (lf 1499305) (lf 1499305)) (lf 1826971) (lf 3449251)) (node (node (lf 1253401) (lf 100067101294620) (lf 1253401) (lf 1253401)) (node (lf 125908377247941) (lf 1099005867393450088) (lf 125908377247941) (lf 125908377247941)) (lf 7047258149) (lf 3293509)) (node (node (lf 99517413531813) (lf 123156577386536) (lf 99517413531813) (lf 99517413531813)) (node (lf 61028331806735) (lf 1153012774004375572) (lf 61028331806735) (lf 61028331806735)) (lf 1941613) (lf 3473791)))) (node (node (node (node (lf 1335431) (lf 878301993096364056) (lf 1335431) (lf 1335431)) (node (lf 1384489) (lf 17047060606) (lf 1384489) (lf 1384489)) (node (lf 62127843434569) (lf 1044939577892864062) (lf 62127843434569) (lf 62127843434569)) (lf 13503584177088541573198)) (node (node (lf 5033517067) (lf 954870335600754742) (lf 5033517067) (lf 5033517067)) (node (lf 133603213615283) (lf 122606285029384) (lf 133603213615283) (lf 133603213615283)) (lf 1777863) (lf 17249001717)) (node (node (lf 936836693155217544) (lf 112159850332176) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 483357) (lf 1004407181514620964) (lf 483357) (lf 483357)) (lf 1040479) (lf 3473689)) (node (node (lf 12550627475) (lf 15033171996) (lf 12550627475) (lf 12550627475)) (node (lf 99135754527527676485877828) (lf 7674593206973476683784) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 7449927751) (lf 3490135))) (node (node (node (lf 9463472261) (lf 107214597963804) (lf 9463472261) (lf 9463472261)) (node (lf 15637749897) (lf 102266795671606) (lf 15637749897) (lf 15637749897)) (node (lf 123709085573325) (lf 8781397866791225835556) (lf 123709085573325) (lf 123709085573325)) (lf 62129856946225)) (node (node (lf 112711552868493) (lf 954873085252239432) (lf 112711552868493) (lf 112711552868493)) (node (lf 7852171285) (lf 1004384090159480844) (lf 7852171285) (lf 7852171285)) (lf 6510288921) (lf 16846315707)) (node (node (lf 46732801187861) (lf 98966247473176) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015911309471) (lf 1004417077522071594) (lf 105015911309471) (lf 105015911309471)) (lf 8302034753247350751392) (lf 3211559)) (node (node (lf 8191210140627843104910) (lf 8855274911780210950174) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13893214411) (lf 8781587002582412951560) (lf 13893214411) (lf 13893214411)) (lf 13282160193960214593576) (lf 3309923))) (node (node (node (lf 11208302727) (lf 10603487262) (lf 11208302727) (lf 11208302727)) (node (lf 129753983303844) (lf 113262180548666) (lf 129753983303844) (lf 129753983303844)) (node (lf 123709085524113) (lf 1153049059096592422) (lf 123709085524113) (lf 123709085524113)) (lf 1153054011731837160)) (node (node (lf 10671497359) (lf 15033983072) (lf 10671497359) (lf 10671497359)) (node (lf 12819292339) (lf 1004400582968360974) (lf 12819292339) (lf 12819292339)) (lf 1007699) (lf 17249067249)) (node (node (lf 2080579607) (lf 94568603435036) (lf 2080579607) (lf 2080579607)) (node (lf 1630403) (lf 1004410481794383934) (lf 1630403) (lf 1630403)) (lf 1990887) (lf 3506487)) (node (node (lf 417827) (lf 6863008542915004121128) (lf 417827) (lf 417827)) (node (lf 114912724033677) (lf 1153055654421626892) (lf 114912724033677) (lf 114912724033677)) (lf 7315742763) (lf 3178869))) (node (node (node (lf 110510650499207) (lf 116561320181844) (lf 110510650499207) (lf 110510650499207)) (node (lf 130854635782310) (lf 123158993305676) (lf 130854635782310) (lf 130854635782310)) (node (lf 102762974726248130400632852) (lf 1153035866567475262) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16443547861)) (node (node (lf 10035389090457605750792) (lf 7527028265980833103888) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1482905) (lf 122606553661476) (lf 1482905) (lf 1482905)) (lf 2056347) (lf 3178765)) (node (node (lf 1261056275853262856) (lf 918833285130780700) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 8412634141899923931268) (lf 7674476113383164837896) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7852564549) (lf 3424585)) (node (node (lf 125906229502117) (lf 918833291573428276) (lf 125906229502117) (lf 125906229502117)) (node (lf 100948774286038799349235726) (lf 1153019371074240532) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1639371844329701452) (lf 1597475))))))
set_option maxRecDepth 524288 in
private def p21767 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19e4091812509820f3c1e5866909d21e9c0bf85ff8df21c822bccbc30bfe15e2355c67902861bcc3f245ff921a2e246758bc1000207842c88205040e095c1618ba717620774185866b024e0a5c67387590fce1d222bcc90d171233ac5e0800117562ef42bc87c10d522eec32286ab11c6286c47088e5058607fc5d8866b024e21c45df894f0eaa1ba43e587df0bfe1bfe33c83c90dfd253e00082970616253a438c5dd0b3617e42a987cb0fd61ee23e0c90d0f821aa45dd47c1977a2eac2da86610d560b0c5d8813f19d62f0433585791756077c1388277174e2e7c18582290b3a21c43e0494f860e2e9c1388bb48d572e246758bc100022ab42bd8bb708f628cc3558488921b00045d581e1059a081c2c585911776243433089dd04522e7c1a98248921b2ef45d58645059a00044ed8229173e0b345d58353176a2e34173818506051dce13a8b828dff11e423d8383176d1bd603284b48c9f0d741c1456b80d212d2155c5a50bb10a463ea87e2849309dc5da420383c2334a059c6f50f9d0006059831d000108063f5873c8167076c5cf823503ba2e9c15781e10166164412b820281670a4410082ab1781000615780010af62edc5d581e101661644101820704b6095c00a8019005e01345bf8ba71712026415f82b317822ec433682a905aa0b846738b9f0e8a1d1c37486ed0e7e338c1148cf881670abc000857b176e0d640f08bbd05222f042bc856b04020aac5d3864f040e00bc024804d16fe2e2404c83d10166336c124464f80020a445e0820105562e9c5de85791756162c5dd864519561f2c374874519cd15ee0f080510b2e081a100cbbd055e2eac0f089d5040608045db858b00922eec5bf83ed0c8a0f44508890d0dfe09e4330456b85222f045de82af175607842ee85df177e2e9c15589d504022edc0248b7f07da09cc1e8890c85570abc0f082b5057e2ec45c4804d025a081c2ac824b05550a465de82af03c216541018207002a00bc0248051009a2dfc5db83ed171215ac14885df174e0acc5d8824b13fd15ae5de8cfb17550a465de857b07a20d6415781e10bf61f34377877506da04f41598bb10cda0aa435386a505f219944a740018ad62ec4679800104ae2eac11d8bbb177a19142b88235173e167410f8291041e176e678873c85232eac11d8bbb177a19142b88235173e167410f82d7176a33bc374873d04de084402d8b82800333cc11d8bbb046a2e7c2ce856b1762087c5d38ce919ce0a443a386ed0e7e08440058001177a15c43e04001846a2e7c11d8bbb0b3a087c6798ba719ce1d1c376873f0422002c00087490dde1ef43a286e90ad62ec4674829103f207ec15782b3056a2e245e085db176e1204180815a8bb71dcc15785750aa6176c2f28bbf0c9e33dc1b68479171a06140ad4cf78792182a327c64f178533ce2b58bb119e601341598b8899e715ac5d882af03c208242ca82b517811d06377874090f707841048597176e16445de8bab16fe0fb41e8887b12191f0667a85df0e9a154c37a87c099db17ec1e483d10be22eda2b5c2af03c233b45c4804d0ad608242ac8c95025a0abc6794cf58bbe09122b5cced171204b4026821f055e078467a8ba719ee08d411d8ce9173e2eec16a8ce70b3a32543a387490ad6199c33686bf0dda1bbc5e0873f0f7a15cc1088cd1001601545c18553005a17940d08bbf04f60c5a67ec60b0bd717a42f5850099f7191467ccbbb0d462f0a67bccf519da2e2409682af03c20a9416a8ce9974e087c6744cf599da2e24096804d055e078412582a519e70bd40a94cf18dd233be3e185b899db0afc5e08ceb8d4a2f0a674c23504762e7c5dd859d041e1cfc376874719cf33941228b7f0bbe096c5de4ce58132090a671c359041e151c2cc85a1016615b45df83d10bce2ef2670c1270525337e1ae80510b2e0dfa66ec35d00a2165c1c0471783b6083a379c6f30e2d336e3f5874499b31cfc1f9c7ed0ead0fb61f984ef07d9335e3d4870293ff19b415549d583c201442cb820492f31f9c39a487b8b6a21ec1048591177a09cc322866114211bfe4bc8b9e827f0d4c5da40b38dfe1dcc059813f06d925e64bc822905fa27524bcc9ff064625e266ac7450fd61f2a669c2a5054e00542ac8208921b2dfc5c1811901e62432308c511098614fa306c60d0aae1842668c1dd00b60842667c7f30e49333624d87290fd21e72665cb9505762e22664c0590b3a0842053c0a70a011e063ed8780998f148c265845f0a7d33162918471098612d25cbc22904422e5a5a6c523099a1b942a043ab8a4610fc1df840a874b0eac1d284b496972d345a584b4998717bc31b46c18d821afc2b643bb9952070c0cdc19b00590ed61dd849f076917c61ae84810b260e0a2f7c5f10bde14022dfc7ef0f2916f62df85470b7933060cd80a8997f0ef41ea44938932124c3634cbd84960a0a65dc24b062d32e62918445071a103a65bc38d0a4611142054cb58a461144289853c9967149c34d86bd0dba32c61398316995f1c943f98718995b1b1c189c72d0f6a1fe2188c31309fe0c42655c5df0bf132a60b681990385329e1458433015a03f2652c5210322327a651c19d0379328604383b6993f0cbc64d4c9d8a3612dc2828530993705940d54c99977e2ef431f8baa8a5b12fc2964c9783ba0c241224c95825a0aa2649c1d903e1) (ReplayFast.packedGroup 6 0xec5568ab104b22dfc0d1814308f211ec5db8145070502960008b9503b21d145d386ab048a091c2d0809b177e02945c14551860a00045ca81d9048a0c3a1fac001172a1d1439e8b9f03b21534108800700b60fd45c1430f974e0c3c09f454f83b2090a1facbab00022e540ec83f5174e17945df80a504850fd6137813e841f00045ca81d905aa0b845cf8221041d0a5616382e3025e0aa2149c48102b1084e32685d88247048c0fa420980d20872101c04f0be1048e15781e300022e5466582b1057a2ec45e082e10cda3252000c123046a0002005c7e70f8d00260d0819f005900061098ba703ba048c10f800117562abc5cf823b1776167414a828f058608241a98bb505be00244fe8203060a0d0c1a28245135a28143a381650d161bb416c873f0eba334437b8729035d0026091821f04262e9c5cf823b1776167410486ab0dd21f0c5d5800904b60a4a004cbab171a0d4c5da8123043e084c5d38b9f04762eec2ce82090d561ba43a7800903ba2dfc04c82470e8e1bb439f87d30422334402a8b83036e002c5df8641051a187407783f501d9002e5cf812304762eec2ce821f04262e9c0ee820916fe026412387470dda1cfc6688b8317560d4c0054209852a0b0c5d5854f041204fa2a7c213174e17945df85df177a154414a8b9f024608ec5dd859d03ba087c12d8b7f0132153c5da827b1706016c668873f0eae1bb4090812d0dd615ca2a7c35317550a565cf812304762eec2ce8213174e077410f8bb10a9e1d1c376873f041e334416b8b83176a1bbc5d88b9f0246087c1098ba703ba08ec5dd859d0a9e1d1c376873f041e0b5c5da8cd11706084402a87d30e8a1ba43a78009175609ec5df8641051a187407783f5052a03b22a7cb9f024608ec5dd859d04262e9c10f80010616153a104c213174e07842ef85e5177a2efc2c882088ddf09ec37c454f83ba0914121854f000e00341088cd9052d0826104827b00921bca355c1dd0e7a1d141088007048d15ce007803717110296184800b84f62ed2004c0a500122ec400580230026084c5cf8ba703ba048c10f81e104760b0c5dd82090b3a156410782d5055102960048bb1001602540098213174e07740f0873f0dda1d1c12385df177a16441618208801302541098ba703ba002439f86ed0e8e0c2c1214009812a1d54005801304262e7c5d381dd0246087c0008bab03c2083c1088cd105aa0b5c0048b83176a039411d827b17762efc32085e5048e1d1c3a486ed0dde1f4c3ac861b0d860d4418282970d5619ac10485951781002e5cf81230e26084c0058bb1014a1d2437787590e8e1bb43e9873f0e8a1ba43e18b9f174e0774091821f00022eac107821119a20b5416b800917062ed4072823b04f62eec5df86410bca186c3618351060a0a5c2a585b8814b084c5d381dd0616339a005c09504262e7c5d381dd0246087c3aa800b177a098c2ef80a1048e2e0c3a4874119a1002e3aa812303ee07ec04a802304262e7c5d381dd043e07845568ab10eae083c1088cd105aa002c5c182a50552029418286bf062e1594333866d048609ec5e08749177e1bbc2f287bd0aa615cc2bf8bbb176e051466f85d50c151d5e09181f704262e9c0ee81e10e7e1bb43a38ce7060a0c2415282df17691d565cf81230e27167411d8bba8df317945df46f396fe00045d58b83023203cc4844669833e0c52109cbab0af2048c11a8b9f03b608ec5dd8bab177e190433481f7059e0b0c5e08bb10ae619ac10985ed177a198444088708427084c1618bb1060e2ed41668b89024e048c0fb830504762eec11a8b9f0b3a076c10f8bab03c2094c1f2826f012a028c39f8b8302322dfc376805b01e6201401b86798dd6003a334c12304762eec5d58bbf0c82084c182800103c219a450086610b2217b4104801304a519a6091823b17762eac5df86410426000412b8255177a19845bf866917620c1c5da826f1706046407989108cd30004091823b17762eac320888b0ae20c1411a8b9f03b607841a98871176a199c16f82a68427048c1098bb1058619e411d8bbb17562efc32080010cd2095c1258661144d19a6091823b17762eac33c8bbf0c82084c5d882c30002078450086610b220824024804d0cd22dfa33ccbab0af309c409f42138246087c11a8b9f04762eec2ce82130dd21cf41f24295836e2e32109c5790d56048c11a8b9f04260b5c5da823b177600045d581e1052a19e402482090b222ef413886450cc22802355c123046a2e7c0ed8001059e0b345e08b890cd6049c14b467996fe2eec000887b009a19a65c481a312e90a563e18123046a2e7c11d8bbb0b3a087c5d5825705272ef432285710b71084e2bc812304762eec11a8b9f0b3a076c10f80011756078414a8ce10526152c2a7866b171200245e0804d05a6084c2ca82090e7a095c12a86e9177a2dfc3e5864519d915e6091821f046a2e7c11d8bbb0b3a1d5c376873f07cb076c107821105ae016c5da83db84de2e0a1e7c59b0c8216e21e5c35d06db0f9c1c1414587ca0f6c280412399d62f042bc8015005e0124028804d16fe2edc0918b88824b1fac3aa412388f615fc0d18001175607845578aab02460c941a98305176a0494355812717620b0c16f82a4824b0784333866b17620b0c16f82a8824711ec2bf83590ec21bbc38987750fc2050c0a2836b06da)) (q (ReplayFast.packedGroup 6 0x1d6e3f9875a93b718c44d6479b8fe61e6c24d49ad8d2a1a642b646ab8d560d522f8c4e70be125d6291845d099614f23b7c7710edd253e3fb878f8fb61e3a488c07302fd243609d817c9213031c445c0ad17a92206658874490f714a41a38ca2890f053c24342518d820cf418a831705460942438c07300012016227840e8fcb144c22b853c8fc701cc0bd47b3897a10dc29745798a1215e2392c0df03ad1bfe3b3876d0fe61ed439287b30dfe06aa156c47105591f862bc815f0f6e06ac397c7710e5d1f4e28984590a7d1f3e15e8c488f9b1ca43e5c2d90ebb1fa43ae47c78a1212fc2bc817d0f831ebc38ec7e90e391ef6348868d0ad90f963f983e48f4f02b42608073070e2a5c0bf877d89361c643f9879a8eef0a3c18a47758ece1db43f987b50e4a1ecc0d584db0a61083e10787f08ee714a41a18ca28ec714a43b0c34304111bae37587248eaf1aec35c856c8eab008c064474788ea1ae433947458a4e1af41a386dc8e7b11c428a84868e6b11c4243448386de120a396c1650ac91c8e23884828e271ed43d94703995e05f2380c527069e024e31686da812302440088092874b17241d242138b4a161410946ff892214c237dc67b0cfe1be631886330ad91bde33e86810ad91bce31686d48ddf0a6418a46ed8c4218942b646eb8fe61eaa1f2c51f07c91ba60b881bc87cb1c943f883e48a8f12ec23785468d571ecc3da876c8cdf11bc25d815f027a05f438c871b0fe61fbc39287950356136c23f46678f5618763f987f08c23147c34583310d8d17f63d58c9c8be3147c345833b0d8d0946128856c8b670cfc0b88ca28b6317443314579897e14c22b9c38d07711596290832b032e06aa2a8c7950a9f1fbc3be454788fe05f41fac7950fde1c6a1f2c1ab09321b1a1edc3450dad0e9634785270b8215b435d86210da90e0e238867f0bde15b2187c7b50e590ade3f78722854f1c94107c7f30ecd08260b48ca283eb148c30841f1807a07c20f5c51506de12120f4c07b027f1cf43f586fa826316cc2d884b482471af434d86d68197078c2d9820880d315f42fd4001975604fc0008069174d00060658001172a09a45d58221173d01a60658001172a076403487e70e922eac1108b9f04ee09d41c1406983d21d6439a80cb00022e540ec8bab04422e7c13b8275177e2e0c160874d0eca1f3c1078069176200045ca81d902462f0415b866b03ea0014153412380022e540ec8131024507a63ac80cb00d22ec40008b9503b2152c0f481eb1712049c153c30b052d07ae0008b950b022f042be8bbd0b062edc06581eb0a92076402785f107920f9c5bf8099048e1d2c3d4870301622eac0658001172a08840798773173d032e0348bb100022e540ec82a7173e09a413b8275174e2efc5c182c10e921f9c39a80ca854f01a45d88001172a0ac41d28ba700022e54187836d0e622e0c3f5827b054d0e960348bb104e22efc2d083e50e7a1fac3988069176200045ca80cb85620c3a063c0c70026032a1c1cbbf17060b062f282c0861f00045ca81d9061d0db602d81d906da08442a3854d03de0a54160436d83b21cf439f87eb0fda1cc43a381ef0a920b02187c1ef014a07b42be8bc102622ef2172c7d50ec50b0604d8246855b1444243429599b61cc2149c1e7058e19b415442538f521dda0a2c2010e610486096804702a5025e1c8802c80d3079c0008b95155a2ac45d58097043e08841178b9f17760b842d5821d003a01a40338121028a0ab2090cbab00022e5404b8221173e087c17081e7045e2eec2d5821d00c62e0c0338069004200740ec8aad15620c140a282a9055e0b141638b89178200ec2c08253174e07d412887310ada1fac2c2874502422ef2129c1d90136090c3a487e70e6a07d20a2c66f0d5a12d204bc097028a2eac04b8269027d07ce04d854e828b2e9c0a287310fd61d140f9809b170609e413a8bbf176a09262f28c9683e700045ca81d9048e153c2f2830904922efa04bc0970fd61cc40a2c001172a07640528bc1058e05145de857d03de07c4665802f007a04b41498bb6828b079c3368295058e00045ca81d9155a2ac42c6813103da07c466585830aee32545db8bbb05ca0d740278481074a0e02098c58d00022e54017803d007600e45db8b8916fe0d74240836c814b07642c082bd03dd025e5cf8bab03ce00045ca81d90e7a07cc05282af058a0b1c5c48bc1028a025c5d3813106122ed45e18253054f2efc2d085e50d55094e13d86a917062eec2ce8cd0812f00045ca81d9007607b439a87e70f9a160404b85f30bda083a04bc001172a07645d5803b03da1cd43f3870104a62dfc04b813e84a700045ca81d9175600ec0f687350fce1f342c080a304a609642bc820f977a2efc64c85dd0bf1025e0008b95175600ec0d183db012e03cc057414580022e540ec8bab173e0c140a241f38e8a1cf40008b9503b20b54107820d0a9a1684003805b177e2e0c1238273174d02965cf8bab03ce02941528001172a0c140ec8145861e04c63a2873d048a090c2a68007042104861828001172a076467a830e814b1d145cf8bab03ce00045ca81d9004600540158121026204b45c4803b07ea154415385590aca199c338866d1782160416081f30e6a1cdc3f387d50f9a1c543f180a504a600045ca82c10b0205145de86ff0bf905160008b950582) (q (ReplayFast.packedGroup 6 0x35ae637847b17f935a62c7837e975706445d54d67832206aa6b2c397096933be0b28cee9ac7033c6884d61972a18fc1eb4d5f8e2614c26aec6bd0db9356e1c684089ab3138c1eb4d5780960df26aac38719cd354e0e18d5181ca03a40164d4f8c5e1eea6a6c6eb0a5d352634786d4894714a425784a31a91352e15184769a931b740d985009a8f173c2b645978b2e193a6a2c78f0f61350e20b8ce69a8313940d44d3f856e069269ec4af082134ee1a681bc9a731e3c3fb86ca9a6f012c1bf47798a3e058434587790ff21b1269ac3fd129e1b12699c363026a1212698c49702fd34be262867f06e61c8a696c69b069a1b7268bcd17121933be0cb8cee9a57022c694c01d02a5349e1a78d258d7a1b5a691c78f0e55348628782b70f0e069427283d485371a5c14d84769a3f138c3624d1d89ce1b1a68dcccf0c3a17c62f88baa8fa3130c3e84d19833a070a68bc5ff0ff534561c6840a9a270f0c1f54d11870e0ffa3cfc5b90f3e1f12687c04506f90f061e085009a1b133437285449a1713343e94d09899a1b9429e4d0781c61032682c0e30239340e317840c9a03142429881910f56333c0d44797810a1e5a67fc6670a611e5e26885d719b11e261b2847d07a61e243cb45518a160d942a8847c99f705b40164cf989fa104267bc4bf0a6933d63d485b899e7164c1bf4cf1877e1022677c6b7066a2802649c4e507fd2e5e2bb8c928f47143c09d8b96801f003c3d14ced8b120dfa675c63b07f933a666787ab0a69339e1de83fc99cb1c8c39a815106fd3386027837e9993037c3a34cb3877e102a5cbc36508fa1e642ff890c900b1c7448647f38c2a0ff23f7c16112191fb62eb83b48fd716241bd47e98082011424247db86ee1c8a3eac58d0b1e1abc25783b08fa3144429e43838cf60e0a3e4c51d19c11f1e28d87c68eeb146c3ba46ff8a361bfa1ddc52907750e9636f83a48cdf148433747bf867a32ca3ddc52510091ece28d87b283e3160c0f847b9844e2e5a3dac22b199107760ee8ce48f43077467a41ad8a4206b2106c1db041914d628d8534852f077c14b421183b60842123c1dd048d090e0ee8242848b0774122436986b20da21b5c35906d507be0ec81ee87ff14741ff447f88de11fa299c51b0a651b1e28f86c6836314840d841a98a4206a20d7c521035d1b2628f86c88d8b147c36246cd8a3e1b32202c51d0809100e28e840287fb14741fe44018a3a10020f6c1d903d91de63da87788f3f1fb43d046798fda19e2399c7ed0e651e263ed87888e1b1f6c386449b8fd2126a3cec7ef0f391e1e3f787868ecb1fcc3cf438b8eca0e2a3d4c7650f911c1e3d487068dfb1ea437e47158faa1c522a9c7eb0aa51e963f587d08aa71ee42a947a38f7e154a3d0c7bb0aa513a63d284e88f3f1e84274479d8f4613a224dc79d09351de63cf849a87171de41c54a978d6e065c54b4cb782ca06ae29081aa993f12fc297c51b0a5d120e262851509051b2e28f86ca93ff148464f47d38a461f4a104c52904110b060ee82c08ce7079c4ff420783c2081a1bdc35d06f50e061ae838088ef11d4339413388ee04ca102c1e1040908760f1821c8a87148c2a145418a46150229fc5230a7d14f6291853c891711c4245448588e21212244c47109110f1e1b083c686fb0d741be437f86ba0dfa205c525081515162918544872f0d7c1cb440d8a4a1032204c5250811103e292840e8823149420846dd8a4e1b7236ac5270da91b6629386d88553079c15442a583ce0a920e0c529038106ee29481ba837b14a40de41bf8a5206fa36bc5270dad1b6e29386da9423132c65b4747867e284234ac6950e8d32d62658cb4995314a465441c38a52070a049c527064e024a671c38f096933860d484e507fd33661c684490771334e0b0852d897e146c0bf87c10a5933462e886ae8dd30d343744ccb8a4a0e3425a43db8a4e1a3c1ed4cb78a46144c228853e9963148c26886e508ba15125bfc51b16fd1e563ca87ef0e3605e23f2c5230fc9153e1c38cbf0742153c3c34cad8d1e1b7c651c52707b71af41ed45518aa20e7a2bcc51b0af1326e0b4887a8a63146c2984c998a42057c0d547f18e3a05fa3c1c331041f184410783548eff1fa43bf4771898205fa390c72107421dc43c147e78fe6147c3f886c68de7149c37947598fce1d6264bc6b70a3e0cdc34586c6992b02b45e9477b83021dea5e0c0bd005911f6237847c977f148c2a0853d177b118c0e645478276151a153c521054d0e8e1c383a29777060438446f185120d52007c00f0f521bc25dbc50903221f8629087e0976b057c0be4bb188c2198a503c07102fd242e48580ad140d2eae290833b1935048e2938122974f134c041811f023a0284064804b008e0ecc5d1c4b103192e7e0718cb68e1f1dc43874b9982f21c2e38e870a8f172f145cc8225174506063f9878a82f3060424881788ec3148c0e38760890711c42414b95815a106c07e41eb88e207aa3ecc7db0fb12e3634885c10d5d2e0e25a86af0ba20e5a5bfc1610f8d2abe19f8171033a14a4651872503852ab63b38354921b12ec486448788e2121a555c341033a32cc5084a978672280628f8a00944f05440a5802c942314a40b8819d038528161df8500940332b40d549fd89e213cc18a45b38a5216ca091c34102450a9e0d582a706a91ba627984eb0dd1) (ReplayFast.packedGroup 6 0x2b840038b5f1c2609d4596400d80960f9c1e5837f08f200340a1caa5075a2d02006c245048e003418f8142800b16042bb85830a9615242b782af005e000c002803500760e0412387490eb2080c57b8b6d05962d6c185829684070f9c1bf848104062ddc5ce8ab889032a741d68af887ef07643a9874f12f2336c0f881ed03de000c01a803b0ade15242bb85810afa0ce412c824707032cf45788b4507ce12046d6433995f62dca183c2171c220abc183863906721d4c4bc832583da0c940f743398a4614a414680ef15820cde17f81d4864b16045688577159a160c565803500762a641c08abe860f2b4c16bc5270a461b9a10bc2171c2209541578ac916920b5c12f8b3909561cc41008cdb05cb0b945aa827704f62ca41b68adc85cb1794160824715ba001c13a8e1316510b5e10b8b4915923844157825916a615f40f78731040209bc134827115ba2ca45aa805b1c25085e27b84f5064e32ec10b424380b6083210bc2431c220abc293852909d61274564825916a615f40f787310e6e0804172821716520c1c16a832905ae240c5a382fb058a0b1c57987351b4e252409d8324860f1c5c10685a100b62d541398adc842f0abc12c8b530afa07bc398873b01661e9429285270a5209b41358b5515ba085c18382150bf60fdc19c89cb066e26e219cc5250a4e0ce419a8a4a87ef149c1fb8b4f0bf20ce419a80cf160a044448c45f98a4e14a42fc8329137917e62ee86150bf117ee157857d03de1cec05987390dfa149c29485fb13860cc44db45fb8a4e2c142fd863d019e245419d891c8c7b14942938a61067628f22fdc5dd0afa149429180ef021a04445538b4f006a015c03d863d07ee17ec2148a5c860f14944d283071c1a278c47e83f7160a04445a74307860e0b845a349a58bba14a410e89030b3216ac5a8863b0c360cdc19c89a4842f2d4c2ee85250a4e085c2fc89fb0c2a27d2481c5270a52269c48189ea8487384412a82af1592097c59c830909561cc41008cdb04922d5412282430a9a001c04d821115ba09e459444ab83b212a425584ad093a07c40f680a5169600ec5ab83e704062bca5b5c9a7066627aa57dcab515f62dec5b5838189020e0270bc05b042138562d285250a4e179c32686369c2716841084e1184aa0bfc291852903a22bfa4f7c2f103a12416179835092070cec4ef49018a4a148c4f9841b13dd23fe29285231202240c47f84230c122412707c2c3063138362928529134e033c4f14e0b8a4614a40e9425584aa382629185291c0f0bfc0e84b3b86a62cea702c05d01d923fe29285231206240420b88fe93d3148c29481d084ab07dc5608255160613dc27a82c3160e0c6418589e89c0700e40f64e01870e10741ff4dff81d61d1a6fec66d055129b62178a6c94df106420f8a6e94db108c21a8a6c9bf7179c30546278c4e0e4c20444418a2a0efc220860506ee0fa21c0c3ad0b1201141c04df98b0a16343574c3b897a10742974c35897a14d2618c7f70ff21e3c38983fd091a14ba60cc6150fe61a2c69c4b9d808a16241d6837e972730d460c86451861044e086811307d52e465c9822f045208cc5c84b93972608c41128b9c972730ec5c94df7802a0312485c90b12ed1c3e38787b69beb02b40804df3887e14f261dc22b1875056601181589be308844eb4def8a22130c2a04ded880237ae26b852e9bd31b6436d86990ead379e283852e9bcb141c217852e9b070d8c0d18cbe85b70134028848483bf360c29841db83b6077c16d4d3f8e4e02b42878d3e9bc7138c1fe4de18fee1e3c3f94ddf8e46377c39a412d8e6a1c8c0968ddf809e054a6eec4f109e60c5a6edc24b04bd0c4e19d8313175537661e2802c9baf103c20684b109fa070a0f5c4c503d53756023804b0909066e6e581c1037e05bc0cd49ad935a1b6a040c0d701b600b203ec08100fa00b26e9c75713b71b5c4ed86d898f310dc63c4dd1897e14c26e7cc7301f22f726e6c5bb0f521cea6bcc19d037d32de6bc8cb681bb0e5406e840a9b9706640b681bc9b931a2c16c4dc782be36426e2c24b04c5370e0b08d90880f101c2354dc1877a10026dfc0ad06ca2f326dec24b062136ee27d86d899f7185436546718ce20aa2675c16f19f51fce21583bd070e1fca3c4c42b077a33ac3c44703827612ec0c887029b73037c0e04db78996117c2a24db582762fca2a3c50d02c2151a6d9c191193136c6265845d0a891c0e0b28703196d36be0af8703193136b6027864e98f301cc29645a989b214c22d3c5a90b4e12d23e7c63705010ad663c82b50f9d31e663c8c549b571a2c3f3c7e70a5d36a60b0817c9b4f29344e6833b151d36961b2847c98f30ac463c4da3849609726d0c24b0631367e26585409b3b0e7461347cb8f961fd26cdc43b0a65366609c817c9b2f02b41b28bda8fcf1f9c3d5415b80e205e20abc15b002a055a402c8050e51365626885d10761364e22d811885470a8c14c86849b2304e43e34d8f82762dfa6c6c15f1b1704ec3e34d89889618bc3314d8789de14f26c2c13d02f9360e68d87aa9b030d842804d7f8c5a1b6a6bec07501fd35ee31584089af31bac64e431386261b2a6bbc5b50c9535d62d287569ae712cc0e14d718eae1b526b7c335032e1eac6678cb68ebf1d7c3ae830f0be31fd42f84d41819e35042004d6d819e06a2669c07119a5)))) (q (q (ReplayFast.packedGroup 6 0xca419789c280b7148c025852913dd012e0258b0680ab13dc27a85270a5236841a8404b855e001401d8aff1c061cdc14882fd00960b4458a85810cd619da025caef034625c201dc4f709ea00ec1618da0807b2c141a98b08807707dc01d831f12e100ee0fb8035000a149c291852913ce269c4f5803b06a2277c584896503a214240ef81a3096e2bd40a789e4807707dc01a896503ee14a44d3852313ce2edc1788936806b149c2948b6b0a4e14a4195832d1355003602c8e12800b384412a82af042e0014006803503da1cc4399820119b61d4401e804b04ce2b3c70a803b1599012e12a8e11042e001400682af006a07b4398820119b61ccc3a8803d04b2149c2918055051a18e402586e716f9015607780f500aa09cc137807a80ab148c294833715ad00f603681d904be097402d8069012a38541208055007a03d457287b515b500f62f38e150a4a149c291828d0c7218dc2cc803d0f6a191c59783e31602044423540559c2a01b429284a90a46127404e828d0c72015405f8105020e0ee45868a6d14de27ca02ac8ff00a9027607780fb04f60154328835316c101562948525014203b402a85e70a4e148c31b859904222cbc1f18406812b149c2948b3500b2083410882d50a9a0914182830906a22d92034c06904f209d403dc35316c901a6293852900d2027457440698a4a149c2f385af0c6e18e4328828d01ea03ec571405b968638545a087b5164e09dc59d400d800a085c7088255055e003412f825d00b62d0c55b807b00d22ba41b68b35007e149c294809516ea15dc0f7873119b602760f9830506160c245ae8b6505d60d4204ac05f046e02341d78b7101ee23fa034c5250a52027202dc5250a52385402d8b41156601a404e8ae480d338541b68b3104ee01a45b1874f0612336c0f9405b8aee07bc3988cdb00b62a9404a8a9b06da07cc551830904ee2aa204ac35304f62aa202dc57703de1ccc3a885250a5201a404a805b013b028404f40958a4a148c1f18651021e11aa02dc57703de1ccc3a8805b051a191c59f8ae306da2cba034c5e70a4a149c13c85af0c6e18e4328828d00b703bc034400d800a3844157800d04b22b3c70a8acd0aee07bc3988201007700ec1368ac480771674108805b04e62af2006c005042e384412a82af04ce00ec3998751055e0034077828d00761cc4100804b156e01ee0868b12809718e429285270be609b431b82730b32169401e864515ce385c599403d9662385c572400d86a60abc2938529049600ec398809500960804137835104e22ba416a8242800b085c70882af0a4a14a418383f7000a0964051800d007a01ec076826f00ba0d4c554407b855e384410b830707ee001412c800d007a092c03d8353012901ee03d8145007500f6077803d051a18fc55a40958a4e148c294804b04d20d4458082f103a9012e29185291612012c554407b8c26149c294820b0b421c5c14282d506a100ee0ec81f103da07bc052803b0aee15f419c40698a4614a403480f700962b5a034c5230a522c34025c18903a900f6077810f007a0a32006c259055e0fdc006803d051a03d407d8ae306a609bc5b0403d8c8618fc5b7400d855e00d40f6873b01661ce437e825304b20fdc0068399075a00f402580ef020e0a3403d863f00ae2b9a025c5250a4611ac31c828d01ea148c29483530096196c19b8b0e80972bb41378b68807b0f2405f83df006a148c29481d316222c2c2be8368801b14942918529001a0f2405f846d0c72074c58885dd00d10036292852308ce040c2324005855e384410b830707ee095412f80050e621ce41008cdb0f4a094c37e800d0096160c01e8095013a08fc1cd824907c6050a124cb3f0bca0b04124824715c62d840038e1304ea2cba11fc5250a520da41e48143047e03bc07a80fb15c60284076805500c6384c597423f851a01ec3218007167e080e2f282468287149429184650406040e31c80ef0519027603685250952148c24e839907660edc1f1865708d603bc088810700f6015c56b4095809600f42c185f707ee02541cc83ad013902560a18369047e190c08183e3017e025211fc1430a4a148c14680ef040602542108437150a182453c42038a4a148c1f18466812b149429480948287149429185290792040c14680ef08ce050c04acb3f15621794160824715c6025470241438a4a148c218841b085a29c2081c5250a4614a431c864308ca2cfc55885e50582091c5718095013f040c702409d80960e641b5836908de142c1e48519028617941608245048e027c04e82030c860f5c3c2830d0ec9080e28c84a9093a0a3411f841304060ec211fc3d70f0a06043b286b70c3e186c2cf83fe840714942918431083624042ea8a8482872a945a083af167e190c1468431047e2402025c2030bca2cf2006c005055e012c1f3858f06fe0e6414a83ad0019001615781ed000a07ba006c58f00960f9c1bf81430bca0f2c15785230a521cc439b8cdb0e2a091c04a8003001a12040a780c501de0a3432181d1161e2e741d38ab0852b0abc1cc83ad0286179401a82cb052a07b20a1cb410702050a1d6c5770c82166c6e681ee85970e64157803503da1ce439d86fd0f520b2c2bb86410b3616ea165c2cb16820e061d38b3f0c8603ec14642cb8732012c1238095000e01ec07780c484072cf416082470492) (q (ReplayFast.packedGroup 6 0xf7e26182ad19e6017a1e5c1e103ca09721e2c1f704b90ebe1d38cec875b164410343958c6a35721c8c5ed0c150e2e35883168703033c1ff436d842a09f21b5cc310d950da6071820486b7105c6f343518b2a081a19cc7290be10cde227862f1a0d0bae1c382ea864b092c13f430d8c0215b2080c071020109d6223827486170c44170827e814f149c35e80a7062d0c2601c86c6860f0a24145890684930cbc1958a4080f701ec12489c285e3132c222857285d70ef406781a91a460ffa173c28913ad0b960cb832b054d0b5e26c8d5885a30c74501421b8ac607942b487ce82cf0d7c23984b4816b02d405d802c80d7036c10d806a82670a740b381328597113c6824295893e2e8a035c39100d5092619582488523211c424802c851b20fc41e802c84eb18bc6ad426f90c22194016426d868635e2135c0e308923452134c4cb088a14fa12cc1710692070212ac44d0a7e127c250840b09fa06ea129c50b1b490926194832d1379090e28481de847f05846cc423d8b0a1f5211bc35b071507be29381ee8463144c6f9422f82e234ea02fc4c300bd08ae14f8694842f18546f186c8840b103c20683951bb1080620e838707f907ce1de8e0083df11cc1af84d50d1e12d20f6c4c30a221c8a0ecc36106be1134071840a831306243c5822b046230fa086c455021907566438c710c7e32220c4cbc518ba088c62741039722040c3dc8c3d045a2e820b5c6c7028b12640d5414189a60d741af85d51941049e0568bcc821f043c20b84291179043e465841d117504361ae835f0106134c1d94109889e0d841af8d7a82072e445d68c450446315a06cc35d06be3652061c4c7090902ce26a847306be1a4c0b584b4814b04f409c8848813f234c464836511b5027606c83c50815025636f8d48811337ec30585e90da901a61c3850f09820d9409d847d0aa21e4c0c0878880bf1444242405b849607fc12e403d8b8e351a01cc4d909ce1f8201ac6290c4615b2002c2fd000a275c17f806905e60bfc01e80350072148c294805b164a2bfc35481d5021a02ca02dc22d00b600fc02f8089021a07ba02dc04b0d522aea025c0b3028900d601a84f709ea0b0c18a8269063100f601c804b007e0124052803c8097001401e805b007a00d401c800509ee13d425484ad0d52012c0f082c3059a081418a83190266156c2c880a304e209bc01682d70cc201ac08780c280d327a4582405b966e2d64110822704522c9455d821716f100d62948527120a00d410f8103161227a40c4818515522bd402d8127163d016e00284eb093a2754167872316be2d9c23d8a16806b016c01a8b0880b7148c294805b007b00144eb403580d20bbc01a4039807a148c29480391c0e2b5a01cc09f007200142938529012a0bbc084809d028226cc1958a0c82830ccc19689ae82132c2458f81091552275c093c22d1691025604f8039000a13dc27a8529024e0c5c18a826b058a02545608aef03b22c2204ac2c5000a14a404a814106a62b2457981d9834607ca0a0cb1f165637c45a44127813e00e4002806916122c7c0848aa9169208b407bc2fd13ad027e01c84f709ea148c29482c3062a0bcc0348e07161100e601e82af0a4e148c294803905860b34167809f157a2b5c56f8ad515d6074401b81a3024e19ac0bb82f102820d443888305024a0a5a04fc039058613dc27a85270a520bcc1a8826f063100e601e82af0a4e14a401c8ac1157a2b245618237013e0d44192826f04f60c143988ac7159e336c2f28244807308f401c80f7160a2b740848aa703b2088c13a8b2883b30abc0f687310402336c13782e5167103de00285230a52076456b80f700b6275a07bc22f045a08845728a9b01ee2b6a0ecc327047e08b404f81d903de2a7a04fc10904ea027a11fc039000a0abc293852913ae07b4177873106a2080466d826f04f609d418281dd16062c9c5a18109001a2a9211ec5270a522bfc56c8b1d046e0d44137827b04ea0c1458d8b23163207743a4874102122a8404f800c8213148c29481890212075211bc0050a4614a417382ef05e2275c0ea8109013d00f6704803c81ef0b9c07b4225832e326210bc58b047a010c10240f7846e03da0f9c95f065e25da01ecb17019a085c08a8b05000a13dc27a85270a5200f417e82f30d52275c1a881f303de09a470742179582001458280f3121d08361628734816702cc559822d164102ce11780b283e72c041148b0e83e316bc10e41ef843e2bfc110822f160203dc587410599aa32aa002ce09000a0414293852905e60d4458441d983b20b9c58441d99602088457f4145963a2a9c1188b50828716ac10e400589ee13d41258319000a0b0c17f85230a5207445828aff045e2c5c3548b0e820b13dc27a83271976040e179806881ef16ac02f821c816708cc55040a5813e2ca455382231639027e04f8221044e2a8204fcaa3045a2c6204ec4f709ea1bba025c04b013a2c641178b30813b08a41108b2080972c745a88225165100ee3458cee800b012c01d80050156149c294825d0496027416f8350813b148c2948e0700790256291852900b70bec0e8404b8076001415784f709ea149c291804b1c1603bc02d8055062a01a458f8b491c062da43998751051a18e437340698a5201a403dc33306620cb44db40698a4e14a40348a41065626f2034c5270a52) (ReplayFast.packedGroup 6 0x71464d418b838e0fb20c1c18b030612d22d5c5130b5529e621785329103067435e868f1101166611784ff0b3129c63478a6f8dc2328a0d8c5210f1a1e4424d872f03610f061e0856c908f10fc42343a5874a1ae404a4a6d84f6198a2d4c7670b521bfc30e8a61891e347252ec34306291d366b986dc8e4b05c40dec1bd0e4a070a383c68f0db50dee1d3837a87db133c2a242c189420ba403340cb8c120fb2033c0cb043a019c25a408d8036004c0464247863e282a04dc09b05820354383874a800f1d0c3a68211000e091a529cc7d184214ec640440182e21004527c4ff0385292e0b281ae9223117c265853c8f2b130448843f786763062129c0eb03ae09620ddc79504a5025e22681ba80a7020c269851506de07ac22a80530766052404b80b71a2508b634583f68447088c1168c58947b28f45fa82b3189128f615d82b117fd09e620c8278941b0c8453349978c2a1a12282c5050a0e14244cb4a058a1e29fa4d7c999082e266a387c70f01f921262c58206880f0b4c20340a7868e067435e8527014d13260ce86bd1101121e26484868d0b060430e8254815f030c3424037806e068c05747dd859e0d42098c1311ac91f3e34582dc8ddf00d432f44d78a0e10c429943fd8fae1f740c087130a6614d426b848d07f913865dd8b9485e311c423a8684810f175c04382f088031a6c36e42558806100424a8d1e8377038412a81c909de13cc20584b1037512463178848836313840d84405884a1f3c3d589af092106b60d781ad092e126427284e7080a253c36641a9877a106c067850f015a06440d486ef0e4e1cac3c3870d1ac127ce35e86d493df118c68649eb899a1b842a049e9827636ba4f3c5090a612796199849293c717342e287568927187466784928f9f060466787ce91ff0a1c6be47938e561e4c3c7848d08051246299853509ae12423e6c0cf199e060447f83270db6184c3e649df86662756212838191fe1eac1c047db8cfe131c3ed424999d2089203dc24900f509560e48254847b134411e46978d2e352a129c4b904a5272e5c68b828f4712ec3d1454f882a153a034c41900d1270e69e86da937b0b244dcc66d0d0926de19986150289240e0b2890293670cbc1998a4e8703033c21289790a6a136c26b848d035a348c1c0449189221bba4d7c4db0a651bbe06786ef080126ae31a89648f6b033c21289790a660c9c3d586dd199e060430987b4934f10ec49bcd1b126d0f9619983e4934b109447f4493835a06bc2738492886f10dc61a4979884a14cc47f87aa871f0e3c1d846058c0a19923d2c425019e12f43d983870f561e940c087c892ef184c4b2c3451ab9257e3168094828b333c30e86c90d96139c0a245a986661d9c3b687750c3a1c4c2d48492926f1eac29946eb8dd614ca48ec58d0d09246631a884887070e0c39e45538aa619da127c6cb092a085a054c24f0151241e38c871d199e1ebc48349158e260c3c483cdd109b63262482c4bf02be0cec34581df0072136c50049038d16280239ec4c70e7924062e883b491ff060466780cf035e06b424b8c9291fb057c0d748cb8d360d2c14c85e8917b11cc6c0444988921eaa424c0e30886211e1df840c907b0a1c4eb47e18a4a28123eac37909091ed63da84251a811f3e06787cd9a821ed624b84028f530efc21e8d5a8f4b1cac667878f0f5637ac1ff479d8352350426d81810f56327a3c9c72b199e1e3c3d58dec8f170e3439b42798c2a34e4673424184f2090223fc13b08fd1e2600b802902a51d960968694823f021408f44c589be126a245c7350916131466f464f8b1e193a3acc4350a691d4e2798da08ea3121467987348e9f0e1c61a87ab0302350a3a0c33d19791cfe6af876c828f2e3c6058223181904ce0a381328be30a3c3e6405389a60534029429983ce078c1764249866609220b9c2990be101fe113800c80d701fc0b9806a8e77308c1a98c1a8e73079c0f28310823f115408f473781c6353a398c4f10dad1c5e0d18bd48e2b182413347118a4a0efc22086270d82140406e80088e170e1c20a83a08dfb163c2c687228ddf1e4439781a88dc713c437946a983ee376a34ec4431965196e1bc83ea8c8f263c01d898a8c7b057c0b289448c3f26744c98365133104ce0cf81328c370cbc0b282a68aa7154c3ef42e785ce286a305c345072917ee22d811a8bf31af42cc45f5868a36f22f8c33d1b79014e1ba87e91baa0b6c02945ed882a35522f4c6f909d517761b783b4823f02fc08f45bb8c6a28c22d5c43f0a7d169622f81f48b3f0024280437786ee07b22ccc62d09d5165e18e8a628b2318d4275458588c219922c1c0ad124116061478da08afb260418f8a288ae70c74191898e8ad30ccc19e8c22872b092c6ee43418d360d041ca455b870e0f1a053c0a70a010a165eb8baf01e22fa210ac33d042a0a122a8c69d19c50f1e06783bd078d153634d83411ab914662c7837a878f06bc6918518814f1af405383170bea0f1a2a5c41b197d15263098d5c8a33106c1ff44f7885a0ef46b142ad89860ab204bc35f012d048e371812289eb1da41aa44eb8d360d2c36e44ab8d360d2c6bf44a98f3a1c9a24ec333065e294a240c2991b790fce39f83f3052d119602483508437078c10d44498c3a1b2a028c0510b2d111e38580fe859b0b34203c04d040d0fde3af833b05b1))) (q (ReplayFast.packedGroup 6 0xc8c17f8a0280d3109c0954047808e0514487404792fa011c4f78a1b099a1f4c509842b073201a43708a1f04aa0b9c50a844d03ea285c1b28c2506fa355c5f881a317a50b9e1c386150fe6306413c87910f1e282424c872f0fee359c36489b10d6e16cc5054069899a1f4c50989ef008e0e646f78545089a01a40eac2ff15bd051626680ef028a286c37281d512f905164be80ef099a0a2c06381d513621b8450f8255028a2ab2063c0c7038e06a60d4893a818f243c26681d50dc21b9450f8a1b051609540638aac84ab0e0c1968a0a83ab243c2a085131212284a0d4c4cd04aa1b843728a1f143606a44d8838d0e321c740c0876903aa243c14583550706091a0eac1c9012e1f4c0238a150fe6284a0d4c2550dca286c3708a1f035206440af833315da0c8c1538d671b5e285c501828b05ce1cbc24784c10d06243c3fd86cb141e120c30986410c86117c2eb860d03a9095612a817705e60bf44eb83d1071a1c743b4831f14160e0c1aa8ad905ce2b8c48743d1941215ac54f8ae105cd0e360d48179071a0724487807113ae0c8c17e8a02871b06a402384c11b5228242d98246835304d409c813b1406285c34182ac818f286c487861d049e28540a289b1018e14ec1c6897c828b243c0d48144818f03ac1368259018d05164878d1b14120be449d815f028a2b6a1c6c24705160d0c1aa87670c3a093c50a8dff01d628246eb868b1595093e30e81810c2a109c1274383864e2b0450f897d0662282417982558646280a11fc1bf154e26c411f8a03065e0bcc504423f82be09520dfc1bf047d09d650182559b2225f211fc52b02ee07420dfc52b02ee221c442819d199225f40de8a090af212840ae84b306621eac6c88d8b0f8e287c0c08a03142e04d44b286830706184c31a822b0912284c50a86f90bda0dcc50741af8d1e29bc50c84bf12ca18b450d8635142a108c29a87b70ede1ebc38e835505ce06bc4d88aab12fa282417e823e835f06b450c4145999e05140d78613019a033c65c8a1483531c6438e8d1b0ed228240d48354835b2edc4be41a985ee20f2063ca0b192e2822023ca0f008e06a40d6897d04aa133c50880c7121e222c0df82690a7e2854209845d0256286a0dfc90f1422284c05684ef0a7206fc5e9841b04ea285212aca1108be2e9a0dfca1b121e2c0450941ad92fa26c43b182468353283c02381a9143e25f44d88c9b048d06a65088a130352243c6db86e1143d06a66588a1101de031c0d4844507da06b421986e1143906b65e98c13015a0a2c4bd41a99436285420d897d019e0a2c0d4849709c104ae199861504aa033c0d640c9833a21ec1a384b3099206fa023c047141d0276075826c808f011c49d404f82be033c1998255035d011e57d8a11008e331c0638a1312fa243c056828b17a1011e57d8a1112fa222c29c8b030a22285c09d8a130c72013c04e8a1508322fc4023875502a902761c6809d0f2e0324173804717d9013e4be888b0dc2284429c8b031426144428184ef09da132c0278419173e2852027ca17027612ec50986390c1a30ac5e98bf107a211f461287991b5a013c2ff85550aae17340aa8da9159e04ac50486370d26332a581ca13018e243c580c4331929222e5088a131b6e031c445890e95ff0ccc5764afb9962286a571c1c913dd01a649d8a1b142e283c0348a14954704f45da47e389821f8a302c387154515ae571897c88af32bc3ca41318ad604c21efc0170f120f7a1d3c7d1055a07b42c4804f075e0e9c22b85d88083010469545cb8b96181257cc021005605d40b34af78d1e1c1c6ba86d68ee301dc3b84af5897e281c0bf890f00ee2ec45074af386ca153a1bec04f06f92bc60e589ee95df05843ca4aed832227a625d89e8847f280c25f823e940f12fc0b08a0695d710c46694ae9863e25f2573c1cb07d92b960c88dae95c724ec50489b10e06285a570cdef177a1f42223c073088e1e5256fca03064625f256ec45d0fa11bb633d86ec95b71e5450742118b3a084256cc28706a92b560e48ac495a707242d94ad186660512567cc2b185218ec61642558e5e1fec395878f019e185412a4acd899611146c38d5a9597184c3654ac9866605145564ac7891e05fa117c22f09fe34b2562c0df04b11f560eb81d302d23462381c32f0e050e0e29484710d7a145428083c3098e1a3c3a287d5070616b4210cceb0969100e1c38421080511f609d847c95870ccc5db4449889215e2560c6e10d1e349227ec51109861a0c0f684fd19c911fe286847e875713043418abd0e4604d41b183aa938736ec4e14abf898e1c8a55ec6830e792aee01f808b0037006c06247218a1a04ec0d243ab8e4205e21bbc51108e20ddc42387e1075616b43604ab98d1e1b846934ab382ba2aca55bca270e692ad60b48ab386863462558c683090d2aa612585da8e1f1c3c2994aa781be09b227ac71d09e913f62c486ae86e313f4279845506e202f41f543b989a20ee2203c595080e0c446ee82c90cda15ec0574aa58b2a101a398c68f0e6227aa2edc19d0d7a0d1c18b42118bb60842551c33302be0f1a270c3bd09c20ffa550cbc719220e7464243e98a2a0dbc1f4465d874a1972208c34f01d61b7427d84ff082212c40e141bb827601dc0dd4a9f936225f454ec1910c352a6e4da831d13810c6e0f381e506352a662608da8950b) (q (ReplayFast.packedGroup 6 0x436418811701260294086852b02f6075c2d9417b897e2354212852b0ad614bc3d7871d003200ac1ed81550126008404580a5021a05ec31c846d02fa058410081cf0f2a210a100c871117d073e3d7871d10fd05f600c802b004e008444d828d113e01cc09d8b8882f7006401581550042022c295802702f6226c146889f00e604ec0eb8b8682f712fc212852b0ad614bc3d7871d0f56147400c802b004e00840b0817b0522210c425846f070e1e743cd868b10a905ee0b084bf1b5204ec3ca88be822f14ac08b809303ad045e08684d107a2029425f88d5084a14ac1ae801900560d7c01380210ad60f6c29787af0e3a045c0be828d02c2281c0bd883682fb134425f835d06be04ec44f8161140e21b40bdc5d7076e01b40bf41178ee605740be410d814a024c29588d5003200ac013802101da15ac1ed81cf02aa043406c8865097e1094295856b0a5e1eac667835d003200ac0138021019e1e4c0af89a51ada2f8c5f08613064e0644148884b08f618545f28be710aa1a7c6ae410d897e109429787ab199e006401581550a56073c010808b021a057c6b687a50322210a086c859106a2174039810c81b3114c06c410d82762e1a049c093014b132445b4093821a0be4049852b03a208041ed852b095615ac46a80a50826116c29987ab022e21544db884a822f045c4db882d1b1a235a08bc8331b1a236a052c2010956043446a801900560f6c0aa852b0ad6045c3aa881b17e20294270411790f61eb43d782b70e3a20c408b8ac311b5045e25b819102be1c8409d8d0102f602ac066806d022d0e8e2db83a2821b214c255852b0ad6080446a88eb114a090c68d8905097a1eac2d0810d118d1bae141824b10ed12ae04988648403024c4328527040202cc1ed88531062363446c43db86ba006401584c70a2a1c8c25580c38a2a030a100c3db0dbe14ac2b588d5003200ac0138021040214cc3d58ccf0dd60a344ff818f08e620e2375c52b0ad623541ed86df040214cc3d58ccf194a2292239c3450d7a149c1b08473072a1402100c423083a2954461832f0402043441643ff994a108c3754201976e214a049caa711aa071404986bd07fe1454664852b0ad608043058838840321ec3d7871d0402182c40e487f827636a2100c4bf040236a43058876840304ec305887e8127024c46a85670ac218dc29586e7038a23ac472883110a6108c30a857919161eac22a810b03021874463874704022294271861081270d7406581c5012620c243dc5790b4120ee09c83a511291e7634786df1a4d1e4e0af80cf084a1e4c3ce480d8d7a0ffc1a383948fef14ec60147f397660acc5c547dd838a05a43ee47e59bca35142f647dd869e36e2065c45b017e032a200c34d08011e46039807110d11dee46a85670ac218e430a863708d6322a1d2c35d026a04ec1d288da8eab107421188430a72212a3a1c7ab06b51c066a68d6684df00640158027004209ba2b5c56b11bd18360e487d28bfb0cb427645a1987614cc412841308460364416456b8a12214a0f7c16903dd159600c802b004e0084146829110062114421816109761e5403983650e3e1e04385455388ba03622a8c80d1022150626686e50fc914e623080d88a37367461944ed8d6e185436444e185e620ea265c68f0dbe1c02264c31f10a5017e1ae80190056017c0f684ab8d06054a1f6c69307d91266263869302cd0e9626383a487ff14a40ce88bc87db148c266816687a31a4c294817102cd0e0e0c88d3f1acd0cd6289853c861b181c1864255899a1b843574251810a0472123c595137908fe11c87dc829f053c0f541d5870e0d941de870b0ef60ffa0dfc1c9154d06be0b08073098213d40bf41ad85160cc41278aac828b1544128412b86ca31ba07bc47f08fa15fc2a94047828a25f40ea893b01ee26c45db832702be15e43d58ccf008e282456185650706287c50586130c6a285411f8405121d03de5748a0b008e28240ea893b155604aa023c047143203dc4d881d51276241450f81ad14160cbc0d741ad81ee26c40ea893b066a06b207bc0f7028b011c50c40f783aa24ec0a281d5127603dc4be82470392286418f8a0b04aa287c0d7897d03aa24ec07b82470392286418f8a0b04aa287c1a381be84ab075449d84bf02c215e43d7871d02fe1edc3b787ab0eb60cc412a87ce848f25f412380f6874b1a0c24440f783aa24ec0238a19121e25f42bc87af0e3a281c07b438d868e05a40ce888103850e0e19583331416153450f42e795a217f2168c14f157909d60b481c50ee5091e5538246835305943af87ce8127011c50c81a90d1e1b7c04982750af225f213ac7af0e3a06a436f868f008e286411b8a0904ea275c17e81ad05a226c46938a0a84eb05840d486df008e286444388850c5a0e9457a42378dbe12aa0d4c047143212fc50f812b141205843458331035208dc29a87ab0f5e1edc3ad871d0ede0b740bf825586aa089c07b42378352287c0238a1902562824198868b02c212fc28d897d0af2362c3e384490f561ebc3db8a17026a1d6c30e871d0ede2af416e861102fe0d545098227001a01642d084df082e10a43a182370f3506a60238a19025628240a2c16104e904ae50f8047143205dc4be8ac3063e26c45578a0a818f0cc468d8aac808f011c4be80c7121e072c0d440c792fa011c07780c7039a) (ReplayFast.packedGroup 6 0x1f444298831118e21cc0dd88d881a3154c2a088191062234430288c6814b2354034881911aa0ccc007802707da057405283331ace214a052c4cd06ba0d841af872b0e5e1e3c3fd8cfb092a085c2098419083e234446387d30a26044c1d94027804e229204fca71001d009e26488b7001e29c400788d510a6009c4758ca50e5e1fec197868b19f62392013cca50e561e3c013881915e2017c418870311b1022e2a088d0804f154c2a088d109ee231a007c00f11bd008600788df014a132446a8019005613341e880d3038e017c0aa810f028200840458027115e2ae44734027899a0f4446a8019004e15042a980c50aca132c1ae88d3013e20ec093408b9066208c3ce882c804313341e881c70282017c1ae8019004e008440d882d10521b942a08553018a209c6cb88248043017c26683d10042212c2a080d0804313341e88141003200ac02f815506ba009c0108a55113e15042a9813b018a22746df889a804313341e8814111ca0584345805f0a3a006401380210a82154c062808b02ce23343d388be82cf0584345851d08de12ec48687190f360e1c463414180be201c4918801100620442a881610aa61e8c405410f81a6071c02f84cd07a2029426488d50ace158431c810f0c6e23ac30a8141100e248c400880306621a2c0b08d170d95050630a8019038e00ac0aa84270282059c411881f06620d0c5294167835a20fc09d889e82831fdc603410f957222da069c0a501a623ac06cc6e1069e1cc2069c4c9116e206426683d111aa1d8c06981ad1149034e47288a510621b942a08553169a05846f788d1118e034c3d188d881a7144c288884b103603462a98564814b13240528aa7116d029600781c911bd024e266860c801f03640078093014a06740688473110d03460528275199220cc453885502c220ec3e34093899222dc04980d9001e034446a84170a0e0ef40a080d30d160dac3458141082e141c0778615021e05040b384bd070e105c283851d0a5e1f9c3d587af09be06040f9849b019a2aca0b3c275105a14e4412410f8d16147425f81610a5e1f9c29687ab0f5e1edc26f875b0e3a1dbc3cd82dd1b520d541c3838900fe00cc11381e881a7050466482750686037c40f883f021e034c224414199920cc4452410f8c261baa069c4170a0e123c24a852f1a8a339a068c0d111aa108c0878539119d034626488ab01a2234c406887c81a3132445588d501a2233c29c88bb097a0e1c28e8c350f5e14ac13a8cc9104e22740b0856b0d160cc42628daa81a3132445588d50c2a09d46648827113a211434583310891003e04988d1099222dc00780d111aa219434789650c260d1429384170a0e14cc3a787ab118e333c0c084d1008e37040b3824b019a214c13e8ca505d22292068c8d510ca13242b385610c6e034445788e7082e141c29987ab13ca346c0668a550e82220a068c5670ac218dc46a88650992105c28385330f56333c4db88b91112092c42a8ca5114e01be19e830a801f09bc46a84c90126036429c810f039e05040ef8201001e024c06c8539021e01bc46988c9114e141c25e852f0f56333c652885480df024c06c8539021e01bc45d889b0a0e24da037c539021e30d43d58d1b1149003e10085390c7207bc25f815f001e034429a87ab00de2792068c8d311920d6c1c387ab199e06043e4806f819a0852007c15f001e234c46488750a0e0a32007c15f097e0d5c30c8617066600e429a8915120e1eac3d687af0ff227941f287870efe0c2406680d301a20fec1fc84db03261a24148886b10d21ff40be817f00de003c1b3839e852305fc03b874110f10a3603b852c83df080429c82f9104a20cc61a83330f56124c06687411039077e29c88ab1152141c25e835b0f561ebc667871d03de22e40ef8899051a0be4411428d897a057c0bf8077049f0bdc43341ef846e22646528840828314e40a08201051a07bc45d88c90a0e093c29941ef8e9e07ba146c5390519073e29c810f11aa184c0e7828d90b61d3c42c41cf8a72073c45d8613021e13240f7c1ef186a093e56887aa839f14e408788d50c261d3c29c88c6828322ac45484bd0bda06043a140d98126132446a881901b205040e7861311aa101443241cf884a219445b8201039e23aa100c68f0dbe27ca0f7c8ab195a234a0bdc7d91aed050646a8819099222dc0a0868f084a21941c08405064e15220a0c52b11aa10940bd41178faa09b206cc0931032045c05288d5084a14ac1ab88eb0ffe23441de85070a661eac3d687b7030218743c3876f02f618e406c88a50d160cc430886cb15b21acc35a861910e60d0c2e9817d183e31ec233814103ad05f63cf85750ae20f4a0bdc8eb0dce1dec4724117814a235440c84250a560d741af868f0f3a07bc3a2846b11ca23444188613051612fc3f283fd0c96231c2da84d10761043626883b681b314a446a8819084a14ac00c802107a21d1c05984d1019a119c04582f700021e4441381f31049024e0498819012614ac08680d903a623540bd80cf022d05ee0108093004e036407688d5014a2b5c059811702fa05ec4ef88a6839f0ccc1c0417d8a561a3c35e856b0f6905ee08b88d5084a0cbc1c0411790ca0366052809311aa1d8c26a81ef07a21094295856b0a661eac0c0861d11d622941988611049e138c47280d9118e0d0c70080cd0fa9))))) (q (q (q (ReplayFast.packedGroup 6 0x14e20bdc17b0a3a1b84347848b0b42154a28ec17b039a1b845388c1b051614b20bdcab90dc21a3c1a7809f0db6003c31986310ace1b84266868f0dae13c429e84130db6184c239813b097614b414584c90a3a1bdc6d481f302f61c7a296c31f123514161e485650bde14b428285390a9a184c31a88f3126a10144a9452d8aca255a282c50d0c36154425b85310f561ebc667871d0a5a0c7c282461b8d1e143435e89650c6a255c25b85310f56333c30d862d12621ed44a1462d896e143429887ab199e329449a461b91e2329447745ef8aca0f2429c81d7019115961e485ef0aca0bcc2b08d8d0ad516863818a548acb04ec25d85650af236342d045658aca273a2f7c31f069e17bc27f86bd0e4a18622f7c1d7069e04ec23c85ef0c320bcc0ab8bef06a62fb230cca651b1e28fa2f7c68f069e1b7400c8d7887930f242f780d9839203622f7c3c90bde181429c405b816a016a2f7c5ef097604ec302860d0af21ebc38e8617863e36a451f460d863e2992302caa9008d0386070869c8bdf332416a45cb883e01da2e1c31f14b5159e18f8a6885ab0b5428e43c98792159c2e184cd0dc216a44a845c38792159c2e1893512ae12dc4f387ab199e32944a245c38792159c2c4c2f30a5d159e2b38589099a1b842d489c68b6f1b8424545a988b20cd22c4c5670b1216a22dacd8f14a916a609d84bb139e15e42d0c7af0e3a36a44dd45898ace161e179856b864626d22b3c15f0e060c7c6c68567100a36cc1938ac10955159e2b082f30acb1c0c5284561864628d22a9cca3063e26fa245c34b0915154618f89468a5b0c7c4a043c98a5a0f242a88a71139d154629683c90aa229c44ab45518e06011c1918a71146a05cc528452d8a5a152618f89c08a5b14b429cc31f129114b6381851d863e12ae191857d092f0bcc51f43c98d1e147423c83c9096e12ac3d7871d0f5606042968539126a25dc6a18497121914e623c83c9096e12ac3d58ccf194a3634023894502e614be191893e8a5b259431a89c91b1a254a28ec31f138236344a44505994a21fc49943bb866206ba1c5c24b07150e7e330853b0cbd0dc61cf8d9e86cf2fb45fe853b17f501ae0b8836701be01ac1b883ba89ef0c7c531401b8022006a044c68f1bf2022212cc0eb04b1138617f836a878b0c7c1e2899c8343187456540d78c5a0bfc05bc36b012902a605b83c30342035c05443c5878a049e17f84dc8197032c2bd8126878b26741e284df85e613761918a3288a7114c2e543c592aa298c52683c513390fce06f8d93016e2f021e2c5790f560f140ce834307e62a3c35e84499976011a1f9c61d0eb60584345861106620b643588776878b26742bc87ab199e32944e64137849602fc1e2400d82c215e43db876f0f5e1c743d5861d0eb612fc3458da906621844224817f0f9e04dc16c83550d66089c1f9800c89a712fc308820f02c21fd43fc871d0e2605fc07d8534899f083c1aa84d90e7d122e179847288d718bc56640a7894e029a1c8c5d1010611aa160c0210581099e133825d0dfa0e42010ccdf00410d4669a84dd0ef101de260807707450b0616d82c106a2122a0c6c4cf038e05a40c644c991660c7c42744c58092212208ec4291869046e08e803f023512ae2828530881713cc18c436186c2102a24dc03504fd0d7e1af83610812003a24ac6290b86198a205c35f0816003a01ac62f001e00d2205c44f0815124e6a8819a82b3004c0ac40a58c6e0292247c6330d322592242c0231bed11fe1888671062d11f634786d688e71a3c1b586d6853f0a7c23b446d8a2a2afa175c16505d511ae2698cd888cf19e43824419866236aa208c4d10d1e1b7c6684403894a17bc3de43fd83da338415643a188963432164c4c10efe1c7469883a0827f0b241a8407980f204fc00643fb801e374c31b43f98d721aec37c89ac87db130c6ef43db802234a21c0caa507010f4e26383d10cfe1aba1e8c5890b0e1c8a1dbc7a9145d0dae35e836b0af90ece1a781cc875316b41cb439f922207321c4c32b065e28fa1c0c57b0b2a02ba1bdc04d10910dae35e857286cf05c406f81c286b70a1c47b43578686354a185c1b70216074a184c58906f50ba61d48d0e85bb099c02342d384c6011a022c0450c9d0b0666f8aa50e450a4603a896c851b1c640bc426f83fe099212ac4af0da61022127c4ef081108fe5198365145908de2898dfa845b0ccc2d4421789660b0210ac50715d5080625d847c83e71a3c12a41ef8dc21cc20efc4bb08fd07662848a04839f0764007417d808608fa0b3c5150fb50426084800e82ab003c4e5414182ca08b2093c0bf0e29044e25e8758821f1b144a7840281ff142438040d38516186c1aa84db0eda1c4c6cd40d18d7e1a5a059cd6b18ed02965c980a50c7e190461740a5982e18ec60a409f8c6a1042045c34f0c6a03ac4e184110d9e1d32015c63502d20d3c0758411038612bc67c4027899e0732010c72305a6121200cc2730bb5003e0108865001e132446a80270116027c45c8019046e22ba00cc6e10a4602cc41183ed02ba1a4c266835d003200ac052880900be21040aa88ad027620146b383270dae13c429e89111802116445483651155029634980cf084e0a2c3e6870901fe01c4127409f8116027c475408b801e009c46a80a511ca148c05986e50aa60bdc06884630116) (ReplayFast.packedGroup 6 0x640b18201051a1d84043820502030c8c2454087810e0bd42a8408788de0cc43458323136a064403481651a360c4c5188a010f0a184c04384e3145a12e421c81cf070a08fc0808a2e847f143423c80ad047e0f52146c2ff00ed08161458a9d0d160cc414589a90de206b43b3876b1392187438686cb0c2608144e38433194e37d4066807519722712102c8470f52033430d89c484030bfc325416385fe0492080c43f19e101de03b810102670bcc094c3231471040603b85890032026c1838077099a11e409d82e7025204cc0ab8101039a0c8c2b5833302be01a41c18a310b5628ba080c3230e8e03341458dff020228c403884270c2a1a141464133840a01da094c2f3024b0c8c489410185ee37fc4ec842706cd01de182801908de01dc54a895911c6238452a851f09760cc434587ef02c2151c38c871b0e3a124c3ad861d0f3616fc2bf82d90f9e168c19180f78cd612ec28f850d08de03dc33b86b50fbe1b3409285e3052e04a427440b98a3e11bc0b084bb0d161fbc38c879b06621d6c3e785a30a8e0b64335871b0b7e1874286832302c6184203bc0b90032026c183807702022514191893f0516011c0998a9d0c6d04ce19886990d6218443fd876f0c7d02e604d8019060e01dc080828b0646011c0998a23051604cc25d813b0c9e0a2c099813b0172291c17e843313c201c45cc8df481730d0c6de829d0d3213ec1ca819d04960a2c09988a5114604ec286847905fa02e44f083ef00e217dc0bc871b0e3e16fc3ec820106c60fac209843f0cf21922099c33109ea1fba080c51f0a1a11bc47988171026245c25d87ef02c2151c198868b0bc101de4ad8a5712521fbc0b0813305161c7c24987810e1a0d8c02383231476067447588e912b60d0c1258ddd0d320c4427d829d02020bf405c89fb07d6104c21f8451150e01dc53b410192b62a0417e80ad086604044fd40b9817203046758d5287df144c13283f107de114466e4307860e0be418386410032183408d86710d2f0c7c51f4671993a1eac30e8323192e0bfc5144641860e026c3388641152229544938c9d06620c8c3db8a390ede2b6417d89f88c83026c18386710d2e19042b08551087612dc2868323126e10644da869f8d621a760238699833a0d0c65d4697924a245c25b8c9d04860cc434587ab11f6187467d89210d1303ac55a467180321904325c3231475190617f83078032026c183864b0c82046a325c6e703ae081423c864a860f026c00c83068b6b0cc431b81910e0632dc4ab430783ae1b9c2da8671060e306a33cc615149116d654885b512b119c60eb86e708f20bf4325c1571b6a14ba240c3231451026e240809b0ac9120604d8539063e12ec09d809b0ce212045348679147e2b5432589c08cf30cc434587030fde18dc38c80970c3a33ec52f467181361204320c2d50c33183464e87ab0c3a18644a28c971291186618f86188bdf0d2439244818032026c08dc31f14d5026e08d82f902360064173809b06660644191804702e627a449f409b8136046c569833d008e12042b542e7864628ec102c173008d073e345851f1756059466641cb9502256c1738a768267256c38189d28237190408d82ff0aa1046e04d8641003217bc0e786710646046c17f8a3882371a2c18986131a361d9c19881cb0c2a1bc4180886f13ba27d4099844d01c6046c1024671837e198617f856a8c83006404d85ef0c82251425d813b037e193e4dd864b86662b92320c09b0c82256438181bf13a1190604d8331037e18dc1918d1b0e061d9c49f863f8de218ee17e89388c6f1a2c198851f0a1a11bc42f8863126a12ec0b0854710fe178638c871b06461d6c30e879b0b7e1f3c16c86c70d96168c33585e101ed17be52b8a950bde256c0df89d306460cbc6528a3b199e1d9c37882fb13f517be38181bf13a50b9e0b087a28137006404d41638d6a03da04dc3230dce026c664833d05f217ba04dc04704961b9c07786370c7612dc64e87ab0f5e1edc667861d0e3a1dbc23f863f032232941738d8d0666279452a8a230c2a25140d582fb02c6278404d828918c518fe31b89b513a226ec198887f0de224d417d89a888ff092c0ce80df068632a439c831708fe016c3588611114918ee51a8a511522237446f833100b6273c3818d1b12ae1d9c17d86f113ed016e125819d01be09d41a1862d195209f418b828302de016c2d786c08c6f295c54984b7193a1eac3d78ccf0e3a329443f89d304ea256a316c19d068606f230dc43911fd17be0e8873a8927143448683f587ea08020e0c34f0382372c007849283830d3c04f80eb096607021a3c3470e89141636d86d90966293a1a3c34709663462046c03f011a031200cc01901ae1412131c25f098a098a2d0c25f08ca098a282c0190a0a133436f868f09961b8c5df417b86d6257a00cc17b003229c42b2c2ff0aa5147631a800f0df1045e3ab8d488033168428e817b00320bfc08b868f0aca25942a9456586d6143434786350aca0be44dd83230f6a28822b2c4b70a1a14c43d58ccf194a15aa08bc4b70a1a14c43d58ccf11f6329417c8916803314742b285530d1e0dac1a786dd0032045a2d0c5610acb0bfc0bd4553864615f22a8c323144514760bd87dd0a1a0c8c1e484b70a621eac66782ff0ad63294245c2f914450f2617f856082f70f24282817b14e2)) (q (ReplayFast.packedGroup 6 0x23cc4a98ceb084a30740238659051a14ba0a4cd910019036e1e480b50ac2075c2638683008e237446f80d9868609b407280e9072a2ada049c323001a2552035c06b01b2046c02d860d0aca024c06d869681270c7c29681d70a12131c29c85530992058463c8683029207040498a58829304d40a88b7f1042070209dc6950a39036e347852902e20d3424c829901b504e6315809481b7131c1a681d7045e1ba46e582f30df6377a06cc13b00d7000402d806b0646011c3028a3b0d06036424384f10d3103661798a570d062a4c284892912b6058463c8a7709062a0410a80a985fa27ea053c47102ce145436083c0813705240a68d50812f100c66185ad0969024e1ba848880d7011c5548a8e80b70004035805b037e024c0e4809715c613dc2d2809b15aa295451f8a49148e290c1968de109d9026e18f856714be296c52c807d8662306202dc07d00b6154c02d82ff0a71016e13a80470a5e20bc418805a80fb01ac03e8323063e18342be800d092d01f6035807d008e33242bc87ab0c3a11fa03ec56111be0a72035c06b01b206fc08d407788e21bf467e406b80d601dc08d8561199201f452b82e70a5d022e6c88a3a80ef01ac179807714ae046c17f808b106608fc49e408b96fe0e9414e4077952601ae265860500d601dc2a982f30fba14e4347809f0c1a159c2e18697098e15e43d687870d0610bc0ec8b7f063e04d452f8d83091101de035800109ee067428b8a850116029c316406b8126000403b84cb01b602a406f849106c201ac168855280d7145426384710a52026c34985ef069205c40cc829900d604c417682f30ce604b204dc09b05ea058c0a98139060d054e5bf8a410642289204dcabd026a026c0b18b7f039d02a626380a882331a9409640a98a2a037c054834306c23464654816f01c200b43f483f281c3078c0f2827c80ef01dc03ec1c5154e1f7408d407780fa046c03b85388173104c08c407781be0d3c6548919001e1a3c02380bf0276131c0b385150172183425f85790f5e1c7403b834f0d1e038427f86dd0c2e04d40a9873c81c30d3c654868f0a5206f40b7816d0dba0a0c1b5824d01c105b628a84c708e21b4428083c301c2377c0a9c3cb0df504ee00084f680ef17bc0b88401053213fc46580770df60a6c0a9873481c32af409a8a271b520c7c44b40b982ce131c1a7868f0a0a11cc319868305fa1abc24185d880fb00040ce85290c5a037c6648343094e12c40b7816d01c202e403e804681b70f14545407d801e02a412580bf050609f410d81f10b5e00b403e8cc303f204641f08260817318b425880e1001e05b40b783430152037c0ce86bd068e0c6c0168077016b0f14544407786f21bec236406588c62b9a00cc4b9082a0752000c0770002019400c80b501720c8c2b5848b06662bc46528ccf0ece06ec48940b98032000403280b50ad615841998191196e040205ac2ff00c9020606d8081016a07f46d1401980ca006410040878d221a341864065810e01dc000801900ca256c49a80b9099a1b945df84f109e6162419989450c7a1a2c65287290eba0b642c0804681731624000813b01710196000801902e62bfc0008587000201944dd417393a60c8c3818047147605cc52b41db9586251209dc52b0b6a251456189ba817316d45284001800202e40e382ff0ec6154a05cc0b90276154a05cc00105f202e20e5c2f30ac102e605c80190276192c2b081250aa232743db876f00020cc419181bb95b2056e18089dc82770bfc00040f78862109452240b984ea0002032c31f064603da000c0b9000214e416a8077027619d4188801900ee01942a08553063e076a09dc5470d2d01962a080650cea0c440e540658a8e295a000c06500ee02e4297819d0dca15042668479000211744ba84f1008a0b1c52e40018a822b8c17e895101221434479894d127202b425c8365085a01d42a7800112a501162e886af095e0ee41d880450cc90006225800080cb067403b80b90dca11e409d8313067e019422e89750ba20c44278867503be1e642ff82a280cb11e4179815705ee04ec571854100ca19d40ef87990bfe056c19189dd037628b20adc9f102b6247a032c13b0d261b94266874702e214a457e84b500ca37fc0aa42a382f201b41da859305460c52189c13b00ee02e457183130cea151c0ef87990bfe245c1918a2305fa05e403889e086270c1403b80b90a82006418881cb03b60c8c07b8a2283b70abc17e80f7148e290c0dd89e081ef147c25d846f0a8e05843f7868b0662124c38c871b0e3a1e6c1ac857f0eb618742df87cf03b603dc16c41cb8396295a188c13b0dca1334286845d0ba21abc25783b9076201b41b183f502f10a5e25084b30d5d02e605c82970aa50c1e18f8a2a85eb283451b4297803202e408d82f30c3102e614b80b9033a17bc2a840b9852e006417a83231122223405c893e85eb256c54982e79b8628ea14bc0190c5a05741a182f3033a0a5c17a82e712890bd60ae868b0662011c1258dbd051e0c5c35887cb0c210b9e6c58a50853b08fc02342978c5a05744ad8d8b15250a3612581fd04bd08fe1a18dbd03ce016a102c68b062503de2d180f6839f0c7c5204163863e252a04dc31f14cd01de18f8077010e0bfc2404087863e00644a48a6b116222d405c84aa80ef01dc04382ff0251021e03b83070136) (q (ReplayFast.packedGroup 6 0x10c4035894c80c718f40c8833303561ca43ae871d008e1834492895714a21a2c3ca82d914ea0a3c2418a7f070604d439a84f10ea5016e54480931499003600689ce800b074c02d808f000a256c0728a92800b1a0c263863d000a1a3c36f806308222be407b8b8d0a12025c40a882f18f22312047ca8f195a13da02dc9d300b62732035c48312a1018e34184c7000a1a3c36f841115f203dc5c68097101e20ac45088c102be115c652405b8d06131c23880050d1e1b7c2088af901ee0bf45c6809100ce03a404b40298082007c01482ff0d86016c03180e50a12076c47989a712b1016e36180db139d00a617f801f000200a405a804700c6036402d8683098e182c10685f480c724945488a5105162a7202dc0e512b500a60208001016a018c05389d2803f010402d806b0052023c17c80d1003e01ac020805b0052023c1808323008e158451180cb0a1224dc1218a2f082e12f4518878b1459007e020805b00d600a400f864a81ef131c33f85c90d5d034602080290ad5023e00f80d081031054688402985e60bfc02d804100d6007c01480810a121a0c072895b128a24dc12184bd129a120c4a884170f16254a040c2af003e0032014c04100b601ac00f89cf093a064430680471526237c46e8a510c7a092c3af87cf02820814345820b051e184c50082810d6202040cf8318803f05ec36f81090d1e149c26384710d060bcc17e86af08222e3417f85c903a2025c00f80170052023c0ba82cb02a903a60f0814710ad025e3ab86f280d70104035809701d215ac08c82f9025214241918a3b01ee0ccc11686f113b903de51d80ff06661e5c07b4119812e0be4035812900d61a3c02080e90ad604061918553135603fe2848a2307fe28c207bca23145a059425e843501fd0026238851508860efc23687e101ba0d7400440e980d6158204bc06b0082025c068c5610ad6022e2978ac302be022a04bc06b0082016c2b0856b0aa6025c51c8dc712b1025e297836b0d1e12fc0af8bb71b220c9c1978893111e1b745118613091e1bec04b86310c6a0344517856d14621f940238a2d04963774697409786d613ac31a800f098e14543b2836b02ce1cf43c485e880d70bfc04b85090082074403586e705e6036c072895b12b2251410289370c86306a072cac3176e0cbc52b40db85e60abc006c549060a24d44dd800d13a501ae020809700b60bcc053806b01b30e245db853880d70bcc0c8850900d625644a2832f0dfe18fa035c68f0d0615e45db87b1064e0cbc3ec8d5d1146295431a82fd00d6184c52489e108460a24023864903fe17dc6ed40a78a920bcc3478683098e25943098635126a26ec4e488610af22dfc03587ab026a059c0c08489138e17b41b989c4812f018c17f82f303222944548863d065e0a9c14482fd13ed01ae115851d12c9018e02089ce80b7000405a404180d6016c000806300821592031c00100b601ac02080630a7214b426680970dca01dc28889750a820c7c2a98a5b14b2297c341850f015a01cc26081ed06c6153a04bc2d50a5a025c08d831f0a72159c51f828b0d1606b419883bb06aa297c52c876701d6068465c40978dc20d3c23987070d060bf431983a703e501de22580eb1b0e340a031c00100b601ac02084f6808b1a3c04f40418ec2011403b80f700be144404b85410dca25d41ef80410d260f4c03183fc8083025c2a080f70dca14444ba83df0686017c0208063808e19fc33d80350a22342422586e512ea2d342a0834308e206742668529049609fc1418063036a039406d40978a52067407b81011bfe0d0c34981710532017c2888471099a025c06c8d2f0289025e294819d01ee04046ff82f706861a4c0b882990e8e03a4662805f0a2211c455c84cd02ce029c04b813101220e5c176855f0b4e04b41c08129064628c44ee86150311040607b81250aa20cc41918a3905161a7c10740f786861a0c1568047058a36f206dc0db0cbd03962888d0908961b944ba86a10b820e5c66240db8bd61ef4307813106490106372851112ea2d342a084cd055a07b41f683fd0082337c65483d10dfa0c0c120839e81b31a4c2888471099a04c423482ed023214f2022c761008a137c526404589ba01dc198868b01b225542a086e5099a036c539845d12ea0114163834313f9036e0b089230f2a1c643ad82d9051e011c1a18dbc81b3248c03b819d151a0a2c26f8a4d0662011c1078343071501de3b080d900ee2ae432540778a22017c0ce8683055a05440a580770a821b944ba84fd07fa12cc2ae835680ef0bcc06d805f033a2ae4294895b14ae1a0c0f68363055a04d428884cd02c22a540728a8100ee02b42198d210e3605e402380710d5227ea072c28b11d21a0c28884cd090629dc0398439088e0eac066838706ee2a1a053c4cd196a11441b784830cf61a8c1c780a681b72ae449440d995722a3a035c0d900d6036c2a982ff055e0bcc18f8539001a28fa06dc60d01b3016c000806b01b2036c07282ff02010396284868905fe049419183311462109429987b70ede06ea06cc00100b6036c05a814903ae16cc4a288a3122e18b40ae80d91b22288a06cc26d01d6003c06680e901ca16cc28484c70d06036417e8a27107a2af407b890b0e1d052602d800100d6036c19881d7060a1b0c1a1862d04da03ac0728c2302ba003c3738149105e) (ReplayFast.packedGroup 6 0x58e1598c6a814f059c0b18223014d05ae5e48bb908f62e2a0b3c163173608845d24163975e088c623415d803a0aa20adc9a312c224bc482898a82ab0a84176412d825a19a46ef407580ea0e8a0a9c71717e505463488ce2829b2e3c60d80f917a9052e1a18282829317442c2407181de01c20a3c33109a50426346810880b712b402d40d387ce034a09bc333026d051667f8c96826f1d9c1168ccf0c3a136c26c816a826b00044d140d180e2034403a892c82671fac28c8664824b12e4092403180622e02038c17700e20342098c6b7131d04be000899a822b00044d040e18002258205dc34f01be045407080bb033504a622885dc822b037c08a4127884e265a092c50b15e5003e24f84af1bf1001631a800f03ca001208dc12f0549046602182068213131c33d86ae8203102412a83931ae103fe2c582aa81ef135418140ed822213c429e400584e20012074c5290841039667581c280c303b403086f481b7129427c86d480c3018407640d9879a0e6c4c840d38b1e34da068c8f5125601cc4b340b789762a8a05ac33701c618bc3dd84ef093e2efa056c197095102a632285710421029e1138c40814b02fc2fd40978676240a047c3bf07d1022e20f84c10d1618541c38350810306741ab407f866233ea03ecd0f06fa063203dc219093501ae19d81a880831b7c020405f8ae615f202dc4a7042d013e35f829e80830d7c32e403b83620022018c0f3170900a63fa8610803f0d3c0024009877a0202002c3f913b500060008041000a002400f802905f21b943e8844b082614444ba82ff0a8219840188191064628bc5118a3105d628b2018c2ff15e20492014c127003f1b9457084df0dca13345df84f112be13cc570801f139a26cc02384f7149a18f41258ca50d1617c418c401f8dca13345df84f112be2b84547400980120be400481330082001402d8009003e1a0c2c3819100620ccc17b83230a5e00a44ee40318d0616dc325401f800a016c0048511099a007c0968553067a00866de8046803f0bcc004c00500b6144402080091562007c0948511156215442888ab1194a333c3b3832f06461bc40ad401f8a222ac42b54009800a016c020807d001204a400f8551065e0c8c51d8047040a154c54e81a90c261854145820b1462092c09280e30501007e02f8511099a1a3c370836b13d60f4c1b886d5039a16a41ef8096801301f40c8805b000a0104341806b055a04d40048a55065e3294393872912b22a5415b871d1b52240c54e81a902f2130426c8227034a03e4018400980b60014020806b00fa002403d86970d060ab409a8191194a1c9c3948ccf056e1c743b386f1003e0e6424180a9120600ec26c894914b606940568030803f022c01d894915322962004c683055a04d403581910a22133402781f5039a0024010863d14ae291c199850f1ace1c9c02382b7034a02ac03f801f13c101fe0fb82668043002434182ad026a120c52b894514860ccc2608ae4801303bc34182ad02a204d40f68511099a0cbc6528ccf0ece1bc40238009015200841cc863b0063329439382b703220cbc48184d9034a0814394871d153a06a40bc805900fe00c40f44021804235a46ed4009865e329466787670de21ca438e86830322120c0458903040a1ac430a808f105e00244a9408f994a1ca438e8da9098204dc4f6408b92b62a6453b404f8d060ab40a88135011e07b403584cd082614ec04580a50c7a295c4a289170666013c1c18a49087e291a052c1910a220cbc0b28ca50e4e0adc02380a5014e240c10284d90c2a069405580b504d2160c53d40b586fe35a4125826e814f24a41c18a80814b0cbc6528ccf0ece011c37884510b560f7405282050c2a1aa44fa40a59252256c53b828b035d022e29d8683055a054404540978df60ff203ec04100fa15aa049c0850fd901f602d80050082023c03e89d0811f1a0c156815103da14442668def0fa20dc40e685a9022200846b482dc80fb0104002805b00d61a0c156814b02a2017c03e81f5039a26ec43089d306621a2c04783550ece187467d86cb1392184c1b4408f85120bf44d4407d8a2214ec03e828b011e26ec49a81ad0776272413489c4811f01ac4e9407d80d626ec4e988fb089a117c22c89c9138a01f44e3408b83da113422f845907fa35a41d785550aae0292035c683055a05440f68511099a1b844f581f30fa207342d483ae80b7000426f80050002016c03589b3149a3294397804709ee1fec5468a8f0d1606a41028a9d19f6082c309824b05162a0c14080e3124501ae53884f680c71b8434784cd1bf208da02dc04100022732014c15f003f0a241534005800a007c17981cb0052016c17c808a80b701042c38004805317e42a9401f800a010400f802900b6074c03186e70aa615ac2b4864a80c71424349836b0ad60c8c2a989130a9a1ed42dd405b8ac200a61798005803e0104000800500b615ac2b0850906461374449888f1226288c1978ca5199e1eac3d98a2d0052192c102897909ae184c1db8a3080531a3c36f80b70052104202dc041003e00142b5805b0a12018c191864b1472244c4d38a2280c71a3c19181011471016e0028560805303dc376400d865e034a002c041003e000401482ff055e0c7c00286c3001a0644199863d0356333c3d5805b098e1a0c0318509158614c429988f3097a)))) (q (q (ReplayFast.packedGroup 6 0x1743478df9007a19d402380170a4e022448e8cb503f60f642af86b90a02045c1fd81b304f629c419380c1072e00441d68301014600f43708030818329c401e801d0cea1b8434785270306028c018c0311225028e2cb80a300620832051c66f1535017637080db099a011c23a868f034100f626680170dc216a4044803d05ba06a402e84f108fa0256138812a80bb1b8426689eb022214f201ec01d059e0096538805e803b1b8402381f3003a133400b85a9011200f43478025025613c40e0836b13d614f427e811106120b742c582cd00022684000899d000202cc1448970804b1b8402381f3003a133400b85a9011200f402e81a905a6162c012405d83e61b8402380950b16017204ac4cd002e1b8400e85a901120b7413881ef01da11f202ec271039d00f617e823b0b8e173c23981a904e2045a00ec1f3008e005c370868f099a149c02e809505fa08ec2e385cf05ee073c08b80c1007a29c423a8695054a034400e839704e208c405140c18be6179c0d440a3811206a204ac05d03e6025427080a2812b01740f980a300ba07cc02380170dc2133427884ff13d614f404a84f1076627aa051c0170dc211f4095821301fe09c40d440958e0e084c07f82dd035209cc051863508d2030407281cc80bb005c0f985cd0b8a011c37081cf022e09c42eb84cd196a02240d482d3004b0094161813a808f29c4264401782f6005c370868f08c61b8c684401789961b84266801700ba025200bc6250c42011c00b86531a1a046e17f81cc802f150400b81f2808f189432681f3008e19f40ea402588ca13140f94017859e06fc012801703ca064202ec4f105fe2efa016c05d005902a602c80a881a31ab425a82e3023501ee19884ce808301ec0de400f827213ec36f862b0082102400780d0827b11842d8413386d604ae3708d4880ff1a2c03f412580022602080c0ab0bee080207ac50714f102b63728add015903ce0af833306aa0a9c3b3876909ce187438e8ac70d8d02a611480a880eb107c03a407b8ac601ea078c4bb031103ae0f3866d0375034608081da812314640288d5705b90066000892f015a013c37280010a8203d400c809105ee03ac039842d07762ebc639898905d204aa048c0ef01a20242075c04f01de1b9400082f71306306c1988783039a31b435b83431319006602780ad01e603d400c82f705fa03aa00cc2870002259c4b580d1003225b2075c04f01ea03cc00080f100e603ac4c38019131103c6056821881d7058407a80ad009e1b942a084c10f2a017c38c871b0e3e06640c087870f0203c407540f5809e03cc05686e5000215044c88a7d132a0e1c260846f01ea0a1c4b482f705fa26144bf813d03bd03d6000899100e603bc1dd898505ee02460488bae81e7013c07786e5074202d40e640eb81de01cc2168bc301222aec11c81e0816b112c075821a815b1b946d8845d009e00042a08999133a02b44cd841b016a062c49784bb01e631fc1a98c7281e700040db8beb06920d0c4c5898f0262058464b87830fea03d43f840b58002266c0708333019e31fc5f58c7314da0a1c2ea8970815b1b94235404f809e019600088f6809f1334372854115c6118c0328bbf0fa202d428180011332213c49780e1133626741de833308de02b44c780f3092a17440a48663047a179c01a81d9009e1abc0cc81b1044503ce00089990266086430f821080330064079812481e300044ce850b0a82104c225845d1336086430f83bd1a221c2c078854a844713c42054221842e0b4a10dc62f04290346077800101a101ee2af855500f508660008992804f14f40138542809f06fc0274217889618bc10b86e50429085e07580e303320e840e682ff00bd0856207840d093e361a108c415190503de07b86ae841f0b8416f827e841b000447641b58d1e35720b3c4bf049103765fe8c6b057231da05ec5150882113c1df80dd0c4e14940de81b5017a196a023c167008d02ee05d8046814b02940234087810e011a105c263008d08162d080468197032c02341d583aa011a100cdc5008d07fe6ed8046823f047c02341fd872a011a02ac055008d07ee301804683f3096c02340c18182011a0fbc257008d07c6300804683db182402341e983f6011a0f1c607008d078612e804683bf147c34581610efa1f8a056c6b7015902fe05f804683370cc46e440bd833602f205dc19b017504060cd810083b7066c6f440e58336039208bc19b022d007e0cd801e8137066c04d40878336021a0ecc19b0f7902060cd808083ab066c18641cf83362bda0e5c19b0df5070e0cd86ee8383066c4f1403d833600f20dfc19b0ded06f60cd86c08377066c2b6402d833600b20dac19b08b6145423887108097012c03340e9833612d407481b5198106c62c689b8835f2f7c5ed847b179d02de64e87c1016d064606281908353097c02341a58ed21c743b3861d199e32645308bb4817301b405c41a19bf214720bac165065e12dc0ba419b8002214a0ccc24b008d065e1f1833483230994023418d88c224020c4c1611b0905d63ba86f082e7000442741718002257205ec4710a2a02f42cf409386de1154049409789b2025a047c43d011d00c6142803101ea03e45e540ad8a4202b4112415189a205420b7c92f133e262c4d1890512c105b6283899882cf009400b81e103ca0f2c062860904bd) (q (ReplayFast.packedGroup 6 0x421b88f6800f0ccc00088f713aa04ba001c007000607b40054003800e000c00a81e08007000400180170022006c00989988037174410c4013800e00442e88003024a007400d808d014e050c3538012803b05ec077802f000e0044092805f03fe267c32b8429189a0af43538c8c80270b8415a40118006001c0b98013010e078c0f6805f0332078400b8011099a1abc00e830315e21214149822312ea2d34069808d030a012c057401d867a01bc6ee86511a1100460018013002e001c02f819903c202ac0f681e303e205cc04385f702f600044cc8135133e141c00e892f002212fc331853108261eac3d6861d0f0e0b5c1eb861109ca0ef44c583e5025e03842278252803b141c02f817309aa0be4357898b05e2007410c8429023a12f43d684190f0e0b5a00ec01d01c20394035835b01061ee200ec52902d2034434e4017800225c2009c0070015000e0038003001700540d440038ba6087c003812502e618e40f881e300be0c04182819900820784008800b05620aec0018c6b02422ff2005cc511886314c2f2859b048a1d2400585bd0b720e642ba80d31895000e09282bb057a004c57081d1187230cc0018c0e8027055c51e89b918110046003812502e618a401a810902ae28f407580ff01d9000e2bb83cf0f861f1466d87330406000c5cb40078022004c00b801d060207a431c801502e6017c02081d1186630dc60d8c0f0ae2177c00382351819007600880170cbe18a431c801302e6005410282d30092081c2ac86650ade017c00e8305052e104c0bd8125006e009400f8081005a008c181402d85a60be419e81d104fa00b401e401f8022005c32f8629002a08141698049040e156402f801d052e007c349833d02a9007e31c80110026005c32f8629002a08141698049040e15bc332805f060a009401b8559003a104c317861302f6049418180f70d0e007c1a18023804600c406d8171012a00044b9402598ea0094631403798d2323c012c1050f41008e114823318c22e9415f818717ed007e02f819f00460b4c13e8317019a041c35880c50002114c09788f70432043c09a401d84ee0084170815d0439001e2ce8229000d005e00885d3002a082a009c01102e6150426680130a2225d416085d303d204240e140138a8200440098159009a02a4062801505a5004e266801102e6004c2e981e90cbe070c31486230d1a0c0435780eb002e010402f4017977e040c02f40138a820044009868d0d260054102820b05a6005c24280790552049403180dc802713340088013002b066402f4013840a082c3574011802200dc0b98087003a133400a86af048e078c0fb8301004a017a008c03702e6021c00e84cd002a1abc48e855f048e078c1788d8903ee03040f68051003e148c1d6801100260e5c25a805b00861944231828104fe06e403040439a12088c02f401582e6021c0f181f7003a00dc06081ed00a2007c0fc81250ba61704326865710920dec35381d51a1200542788477041e0c0c57880790432016400080b3052100de00e84cd03ee078c0f685111bde1f444ba82db05821d4432883fd060202840238281036e09fa017c04f026900960208024803b078c0fc81f702220eb40268043005e15ec00e805500be0c140f1811100ce2ea45c080370ca201bc181406780aa017c18281ed0132195c328806703a2075c085814a80cf01540a988f7031a146c10c405581de075c0a6401d83c607e408883ad009a010c00a81f1024a0164033805501f203ec6e78bcf0cae0acc00e80a317b1019e5fe8089057e025c63b405997161fcc15f80971791015626a817703da05cc04381e303f207dc088805f060a0eb40268043005e00542bd81f10132195c32882f9003a0bc46fe8407044601541c0855f00ce0a041858295021a0864550805918be0e7462d4099920202645ee8bdb0736086204cc03717f2319463381a301b100de04c81dd0e96335c01b80b118020f346024111860205ec0b9805f0082000417b816e8207066411140ff857a0aec60440ed98aa0afc5fa404186860664020869c81d310443128621037d012e23a855f0096040a072c333026e0d5206dc00112c503460a881bc8113058c5fe4079800a00040444059844e016403c40c3863a0492050cae102ad00fe17f892e805b00fc050802c818308e408c40b3816605ac07c81ae81532bc40ab40a3827e005404bc2f90525001e67a8006812b24dc26d80968113013c47c406380020a1c4b8405d85e60daa023c235154900f660d8c37186630340548b8e806300044b7402584462efa00fc45d120100760b981d905f203da00bc4630cc9001600e8047000a13c4095803d0049001600b801d008e1b8400281a9003e00c401ec67d0d021472018c27108e5007e4f586e1007a1a3c36d812b069e046c1b54005803a0b3c099801d0dc20b3c2ca89eb002e00f4023800505a61194180801e800b16540024017802e1b84266805d0062065c044405d8dc2133400b8231011100c6370803103c2017417f84e1012a11ca02ec6e1099a017402389eb0d1e37e401e801f803e0732018c03100bb005c2788063025500c600e82cf03ee017437084cd007a005c4f5853d006219ec16d8089070232d41ee83d90602030c0e689eb008e1a3c266852701d20dac1ed83a9094500c64f586e1099a14f400e817d059e) (ReplayFast.packedGroup 6 0x185400f801705122b2200fc01b05ee262a00dc01300ca00340978115000a04d4004833100fe1fe43fd861d061e1dbc37880170036038452580cd0042267c685899907ee007a00dc005022a04d4198800d025e01fc3fd876f0de2005c00980650012037c553898f02620c7409282fb125e006c045899f003f086422f82508027001409a800d025e045400981ad1315004e006812f022a001409a806901c20a2c008c0090b66263c19683491821001600980e1001a04bc08a801100ca109c14580090046262c002899f001203244c780c30652007c01f40238b6600b2009c00d025e0044032801313161a6c002899f13aa1014195861312ca263a009c32f13aa0092008c115000a267c00880e10026262c1978021199e1cb401389fe802700340978115000a267c00880e1084605cc1a58013131e1af42a682f905e624bc09280b7133a131c0e581fd0259004e00e82f9125d00460048011158a262a008c00900220ca4064898e8023008c006812f022a00144cf8423001200444cc8455069e3072008c023000a267c08a800901ea1edc3b786f1002e021405d400d822a00340328011000a267c02280e10026262c02e8590802300340328115005200ac4c58135001a019408a8009133e1b9c00880e1013a263c64b87f918361c4c14480f50226005c4cc811f043100464c58135034e0254008815a805704d40068065022a002412c80e1066600a43738c23067a00b2014c009089a342c26681f50a7e2664277826b0432187c21580911849003608a828b001a267c0148135005600d4019892e806b002412c80e10516057c26685ab133210cc01a82e5131d00d6199833d183a03cc22282f700e100ce014811505160be4015c1350012262c01580e1013a04c43c1402b818e262a014c025001b04540148219086e1edc3b784bd0a560a2c0778355001a04d40158032801b008c070800d0656262c1a0898e8053045421d828b001200a421e8c12805304544cc8029006a04d407a87b70ede10ec1458355006e262c197804501c100de497852b01de1a6c12989ab01c200744c74035925e12fc2958115051603bc019c07b1316039412980e0805304544cc80f50f6e1dbc1458029026a00ae004835501ca0c9c19680e10412263a014c7b70ede00ac31a80e106aa0c9c19581b5131d0026019898b005204d40048173006a00dc0708d1b0f5601044cf81d3012a32744ce804304321e2c02989ae8087047420e8999092204ba020c033131600dc0708165006a00a409a8331009e02b40018541043204bc2ad8998806f00cc4c58029026a00240e281c700ca267c01b898f063a325c09287f90e26327426b8437133a26640a78218806f00240e3899f038a0194019898b005204d40b98ab5006e1eac64e84d7086e26744cc8219013607aa01bc61d0d3e184201ac029026a00cc4c583310012045401a8037002e1bc43b3861d1a3601fc0708689025d00de1808008806b00bc00440298052262c019c2f9001100a600480d70012045401480e1071a00be01b898e805300144cf81a7065e05940e98021199e1cb40d58027931e063c35e802680431d9c3d586f1193a03d40898017133a2664049821880271a3c48c89ab133200bc4c7401182e610d421782191332014c3cb899d02ea005a004c009131600444c78329125e0584010899f03a2075c18e84bf01be049400981350d1604c436381450fea1fe4283871d0e2626640bf8535017e02e2009c045006a04bc211801f0512004a010c011000a263c49780091316058409a868b02622a5c308878301c21fd40e4871d00ca2bbc1458219015a2682008c92f0012262c0b0801101c20d0c0cc869d0042176c358828f026a066c3ae80288023069c0e680ef03a200244c5832f125e00441a28135009e0ce43458115018e050438e8289002e0bf409280f1056626745da8a9902f2123410c806d0f2e175c094812f04f22662008c1a703a200244c58021051e00140a08134801324bc0238049001203840e68011000a04d2008c0ef00860454428884d0666004447e8c99019a064c0ca8041159203cc1aa861500ae069406a803308cd010619e828903320db400b40118666333c3b3801106a90026024804703921d1c0ce8065019a37fc3df812f026a002408a8615024e109c38487d70516192408080fc801324bc2a080ad0032266410c84c30a22106c039800900821e32024c04703a233240eb4047931e0c7417981248087013c091813480831c741648d3302f100ee1c3803a807b05ec074813c806f0bfc061403589960452018c2190ee2005a013c3450891000e10b8027000606a2013c02700060882013c541089600c427780491a06039c013403188963422013c0e30189000e01a864d089619540188215004e06dc07181cd05fe000a013c037089600d432a864d0062009c29b84ef00ee0cdc0e6403785fe009c27884f3042e0c5c02f4003806a19540014027889600d432a853d093e02d439b8026806b1b946c440318a8a150c24f824e805f35bc07a402d85e6017a011c02300020096002899e8047008c0008605131d008e10c84bd00021a3c265809f022a04bc08987af0efe008c00b82fd0185008e2e58075125e1f7447b401f8d5633da00ec32b02cd006e21185fd0cce33da00ac5111699004e17e801680230a2417b80168017))) (q (ReplayFast.packedGroup 3 0x262c0078135000a000c4cf81a702b60bfc04a812f000e105c18080cb1331000e006898b001e04d4345832f02ca00140018541009e02b40978999019e0f1c10c848d0075003e012800d13160cbc002801100ca27540978173195a035c007898f125e104c00e4011800a00344c5832f02ca05cc06b817b0dbe24bc17e803d120e00c2006c2f9125e00340708005008e17e409a8333001200444cf8039122a1fe43648613033201ba008c01505f20062006c0090b660034177805e801b0014004800d0b3204d2006c017001a0d6c008400d80122b12002c0090026019400d898b000a2b140704005801a04bc08a8005026a) (q (ReplayFast.packedGroup 2 0x24bc00180e1001601940a386b10d3a04c2005c007125e12fc0068005000603844c58009154e037c4c780a502da0512003c00301c200243b1802e800700344c5800502e6069c00781350c8e346c3d58003133e056c04a8c9d133a001c005899909ae10a403283910431002e05e81ed011e002c10c4007801a) (ReplayFast.packedGroup 1 0x1000a001c09a800309960382003c00301c200140048007133e150405686e51bde006403e861f184d001e006898b000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21767 : (runProg 6 (evenMask 217) (s21767,get4 s21767 0) p21767).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h16 h22 h30 h32 h62 h64 h78 h87 h88 h92 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u28 := (R u92 Z1413 92)
  have u94 := (R u30 Z1519 30)
  have u96 := (R u32 Z1625 32)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s21767 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3976,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z930,(R Z5439 u22 22),Z930,Z930⟩,⟨Z2020,(R Z7277 u64 64),Z2020,Z2020⟩,Z2764⟩,⟨⟨Z179,(R Z4355 u22 22),Z179,Z179⟩,⟨(R (R u87 Z1197 87) u88 88),(R (R Z5837 u62 62) u126 126),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2201,(R Z7816 u64 64),Z2201,Z2201⟩,(R u124 Z2987 124)⟩,⟨⟨(R Z379 u16 16),Z4792,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u124 (R u92 Z1459 92) 124),(R Z6240 u16 16),(R u124 (R u92 Z1459 92) 124),(R u124 (R u92 Z1459 92) 124)⟩,(R u109 Z2328 109),Z3375⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R (R Z5125 u62 62) u78 78) u126 126),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1781,(R Z6730 u64 64),Z1781,Z1781⟩,(R u49 Z2531 49),Z3656⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4078,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z990,Z5591,Z990,Z990⟩,⟨Z2056,(R Z7374 u16 16),Z2056,Z2056⟩,Z2815⟩,⟨⟨(R u65 Z221 65),Z4494,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1292,Z5972,Z1292,Z1292⟩,(R u107 Z2230 107),(R u124 Z3080 124)⟩,⟨⟨Z406,(R (R Z4887 u62 62) u126 126),Z406,Z406⟩,⟨(R u30 Z1525 30),Z6332,(R u30 Z1525 30),(R u30 Z1525 30)⟩,(R u45 (R u43 Z2395 43) 45),Z3439⟩,⟨⟨(R u109 Z664 109),(R (R (R Z5188 u62 62) u78 78) u126 126),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1859,Z6801,Z1859,Z1859⟩,(R u49 Z2588 49),Z3733⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4148 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1038 u88 88),Z5662,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2078,(R Z7410 u64 64),Z2078,Z2078⟩,Z2847⟩,⟨⟨Z292,Z4602,Z292,Z292⟩,⟨Z1327,(R Z6040 u16 16),Z1327,Z1327⟩,(R u43 Z2251 43),(R u109 Z3151 109)⟩,⟨⟨Z480,Z4991,Z480,Z480⟩,⟨Z1611,Z6432,Z1611,Z1611⟩,Z2484,Z3501⟩,⟨⟨Z775,(R (R Z5266 u62 62) u126 126),Z775,Z775⟩,⟨(R u109 Z1924 109),Z6872,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u124 Z2659 124),Z3774⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4246 u62 62) u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1144 u88 88),Z5737,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2094,(R Z7566 u64 64),Z2094,Z2094⟩,(R Z2889 u88 88)⟩,⟨⟨Z335,(R (R Z4713 u62 62) u126 126),Z335,Z335⟩,⟨(R u92 Z1388 92),Z6144,(R u92 Z1388 92),(R u92 Z1388 92)⟩,(R u45 Z2308 45),(R u124 Z3296 124)⟩,⟨⟨(R u43 Z522 43),(R (R (R Z5071 u62 62) u78 78) u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6608,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2513 113),Z3601⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5361 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1983,(R Z7037 u16 16),Z1983,Z1983⟩,(R u49 Z2692 49),Z3845⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4008,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z934,(R (R (R Z5452 u22 22) u62 62) u126 126),Z934,Z934⟩,⟨Z2043,(R Z7292 u64 64),Z2043,Z2043⟩,Z2776⟩,⟨⟨Z188,(R Z4368 u22 22),Z188,Z188⟩,⟨(R u32 Z1219 32),(R (R Z5855 u62 62) u126 126),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2205,Z7834,Z2205,Z2205⟩,(R u43 Z3011 43)⟩,⟨⟨Z384,(R Z4800 u22 22),Z384,Z384⟩,⟨(R u30 Z1468 30),(R Z6264 u16 16),(R u30 Z1468 30),(R u30 Z1468 30)⟩,(R u45 Z2333 45),Z3392⟩,⟨⟨(R u92 Z608 92),(R Z5132 u78 78),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R u43 Z1802 43),Z6758,(R u43 Z1802 43),(R u43 Z1802 43)⟩,(R u113 Z2551 113),Z3675⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4100,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z996,(R (R Z5606 u62 62) u126 126),Z996,Z996⟩,⟨Z2060,(R Z7383 u16 16),Z2060,Z2060⟩,(R u87 Z2820 87)⟩,⟨⟨Z244,Z4520,Z244,Z244⟩,⟨Z1304,Z6000,Z1304,Z1304⟩,(R u107 Z2235 107),(R u124 (R u92 Z3096 92) 124)⟩,⟨⟨(R u1 Z423 1),(R (R Z4903 u62 62) u126 126),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u32 Z1573 32),(R Z6356 u88 88),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u109 (R u107 Z2421 107) 109),Z3463⟩,⟨⟨(R Z746 u16 16),(R (R Z5206 u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1876,(R Z6817 u64 64),Z1876,Z1876⟩,(R u113 Z2604 113),Z3756⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4168 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1067 u22 22),(R (R Z5691 u62 62) u126 126),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z2082,(R Z7443 u64 64),Z2082,Z2082⟩,(R Z2864 u64 64)⟩,⟨⟨(R Z298 u78 78),Z4620,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1342,(R Z6056 u88 88),Z1342,Z1342⟩,(R u107 Z2272 107),(R Z3235 u64 64)⟩,⟨⟨Z489,(R (R Z5010 u62 62) u126 126),Z489,Z489⟩,⟨(R u87 Z1615 87),(R Z6464 u88 88),(R u87 Z1615 87),(R u87 Z1615 87)⟩,(R u49 Z2491 49),Z3521⟩,⟨⟨Z812,(R (R Z5296 u62 62) u126 126),Z812,Z812⟩,⟨Z1943,(R Z6883 u64 64),Z1943,Z1943⟩,(R u124 Z2665 124),Z3800⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4280,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1185 87),(R (R Z5748 u62 62) u126 126),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2098,(R Z7626 u64 64),Z2098,Z2098⟩,(R u49 Z2898 49)⟩,⟨⟨(R u87 Z343 87),(R (R Z4730 u62 62) u126 126),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u92 Z1394 92),Z6160,(R u92 Z1394 92),(R u92 Z1394 92)⟩,(R u45 Z2312 45),Z3318⟩,⟨⟨(R u107 Z545 107),(R Z5080 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1754,(R Z6628 u64 64),Z1754,Z1754⟩,(R u113 Z2517 113),Z3616⟩,⟨⟨Z898,(R (R Z5371 u62 62) u126 126),Z898,Z898⟩,⟨Z1990,(R (R Z7117 u64 64) u88 88),Z1990,Z1990⟩,(R u113 Z2712 113),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4036,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z959 u23 23),(R Z5484 u22 22),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z2048,(R (R Z7335 u16 16) u88 88),Z2048,Z2048⟩,(R Z2786 u126 126)⟩,⟨⟨Z192,(R (R Z4463 u62 62) u126 126),Z192,Z192⟩,⟨Z1258,(R (R Z5864 u62 62) u126 126),Z1258,Z1258⟩,⟨(R u43 Z2214 43),(R Z7847 u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨Z394,Z4834,Z394,Z394⟩,⟨(R Z1513 u94 94),(R Z6280 u16 16),(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u109 Z2356 109),Z3412⟩,⟨⟨(R u45 Z622 45),(R Z5157 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u107 Z1819 107),Z6779,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2555 113),Z3688⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4116 u62 62) u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1005,(R (R Z5636 u62 62) u126 126),Z1005,Z1005⟩,⟨Z2064,(R Z7389 u16 16),Z2064,Z2064⟩,(R u87 Z2828 87)⟩,⟨⟨(R Z270 u22 22),(R (R Z4545 u62 62) u126 126),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u30 Z1312 30),Z6008,(R u30 Z1312 30),(R u30 Z1312 30)⟩,(R u107 Z2239 107),Z3105⟩,⟨⟨(R u65 Z449 65),Z4925,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u32 Z1579 32),Z6384,(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R (R Z2458 u16 16) u64 64),Z3488⟩,⟨⟨Z750,(R (R (R Z5220 u22 22) u62 62) u126 126),Z750,Z750⟩,⟨Z1884,Z6833,Z1884,Z1884⟩,(R u113 Z2616 113),Z3761⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4183 u62 62) u78 78) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1083 87),(R (R Z5700 u62 62) u126 126),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2086,(R Z7482 u64 64),Z2086,Z2086⟩,Z2869⟩,⟨⟨Z315,(R (R Z4644 u62 62) u126 126),Z315,Z315⟩,⟨(R u92 Z1349 92),Z6096,(R u92 Z1349 92),(R u92 Z1349 92)⟩,(R u124 (R u107 Z2276 107) 124),Z3239⟩,⟨⟨Z505,(R (R Z5034 u62 62) u126 126),Z505,Z505⟩,⟨(R Z1621 u96 96),(R Z6476 u88 88),(R Z1621 u96 96),(R Z1621 u96 96)⟩,(R u49 Z2500 49),Z3546⟩,⟨⟨(R (R Z826 u78 78) u96 96),(R (R Z5308 u62 62) u126 126),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1962,(R (R Z6920 u16 16) u88 88),Z1962,Z1962⟩,(R u124 Z2671 124),Z3818⟩⟩,⟨⟨⟨Z158,(R (R Z4307 u62 62) u126 126),Z158,Z158⟩,⟨(R u87 Z1189 87),Z5797,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7673 u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u113 Z2937 113)⟩,⟨⟨Z354,Z4739,Z354,Z354⟩,⟨(R u92 Z1442 92),Z6184,(R u92 Z1442 92),(R u92 Z1442 92)⟩,(R u109 Z2316 109),Z3325⟩,⟨⟨(R u107 Z557 107),(R (R (R Z5086 u62 62) u78 78) u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1770,Z6664,Z1770,Z1770⟩,(R u49 Z2523 49),Z3620⟩,⟨⟨(R Z906 u22 22),(R (R Z5395 u62 62) u126 126),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1994,(R Z7182 u16 16),Z1994,Z1994⟩,(R u113 Z2719 113),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4044 u62 62) u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z969 87),(R (R (R Z5501 u22 22) u62 62) u126 126),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z2052,(R (R Z7340 u16 16) u88 88),Z2052,Z2052⟩,Z2804⟩,⟨⟨(R u1 Z200 1),Z4472,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1281,Z5956,Z1281,Z1281⟩,(R u43 Z2224 43),(R u107 Z3042 107)⟩,⟨⟨(R Z402 u88 88),Z4848,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1517 u94 94),Z6296,(R Z1517 u94 94),(R Z1517 u94 94)⟩,Z2382,Z3432⟩,⟨⟨(R u109 Z657 109),(R (R (R Z5170 u62 62) u78 78) u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1837,Z6790,Z1837,Z1837⟩,Z2575,Z3715⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4132 u22 22) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u92 Z1029 92),(R (R Z5648 u62 62) u126 126),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z2068,(R (R Z7396 u16 16) u64 64),Z2068,Z2068⟩,Z2840⟩,⟨⟨Z283,Z4552,Z283,Z283⟩,⟨Z1317,Z6024,Z1317,Z1317⟩,(R u43 Z2244 43),(R u109 Z3143 109)⟩,⟨⟨Z471,(R (R Z4950 u62 62) u126 126),Z471,Z471⟩,⟨Z1588,(R Z6404 u88 88),Z1588,Z1588⟩,Z2475,Z3495⟩,⟨⟨Z767,Z5251,Z767,Z767⟩,⟨Z1888,(R Z6868 u64 64),Z1888,Z1888⟩,(R Z2650 u60 60),Z3765⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4220,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1131,(R (R Z5723 u62 62) u126 126),Z1131,Z1131⟩,⟨Z2090,(R (R Z7511 u64 64) u88 88),Z2090,Z2090⟩,Z2880⟩,⟨⟨Z330,(R (R Z4688 u62 62) u126 126),Z330,Z330⟩,⟨(R Z1383 u28 28),Z6112,(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u45 Z2300 45),Z3261⟩,⟨⟨(R Z510 u78 78),(R (R Z5052 u62 62) u126 126),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z6492 u64 64) u88 88),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2508 113),Z3557⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5345,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1972,(R Z6991 u64 64),Z1972,Z1972⟩,Z2677,Z3829⟩⟩,⟨⟨⟨Z162,(R Z4336 u22 22),Z162,Z162⟩,⟨(R u87 Z1193 87),Z5818,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2155,(R Z7732 u64 64),Z2155,Z2155⟩,(R Z2971 u62 62)⟩,⟨⟨Z365,(R Z4767 u78 78),Z365,Z365⟩,⟨(R u124 (R u92 Z1449 92) 124),Z6216,(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,(R u109 Z2323 109),Z3339⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z5094 u22 22) u78 78),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1775,(R Z6688 u64 64),Z1775,Z1775⟩,(R u49 Z2527 49),Z3651⟩,⟨⟨Z921,(R (R Z5413 u62 62) u126 126),Z921,Z921⟩,⟨Z2012,(R Z7226 u64 64),Z2012,Z2012⟩,(R (R Z2756 u22 22) u62 62),Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3980 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z931,(R (R (R Z5441 u22 22) u62 62) u126 126),Z931,Z931⟩,⟨Z2021,Z7280,Z2021,Z2021⟩,Z2770⟩,⟨⟨Z185,(R Z4356 u22 22),Z185,Z185⟩,⟨(R (R u87 Z1198 87) u88 88),(R (R Z5841 u62 62) u126 126),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2202,(R Z7822 u64 64),Z2202,Z2202⟩,(R u124 Z2988 124)⟩,⟨⟨Z380,Z4794,Z380,Z380⟩,⟨(R (R u92 Z1460 92) u96 96),(R Z6244 u16 16),(R (R u92 Z1460 92) u96 96),(R (R u92 Z1460 92) u96 96)⟩,Z2329,Z3378⟩,⟨⟨(R u92 Z597 92),(R Z5129 u78 78),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨Z1782,Z6742,Z1782,Z1782⟩,(R u49 Z2532 49),Z3660⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4080,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z992,(R (R Z5596 u62 62) u126 126),Z992,Z992⟩,⟨Z2057,(R (R Z7376 u16 16) u64 64),Z2057,Z2057⟩,(R u87 Z2817 87)⟩,⟨⟨(R u65 Z226 65),(R (R Z4506 u62 62) u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1293,Z5976,Z1293,Z1293⟩,(R u107 Z2232 107),(R u124 Z3089 124)⟩,⟨⟨(R u1 Z408 1),(R (R Z4892 u62 62) u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u32 (R u30 Z1531 30) 32),Z6340,(R u32 (R u30 Z1531 30) 32),(R u32 (R u30 Z1531 30) 32)⟩,(R u109 (R u107 Z2409 107) 109),Z3452⟩,⟨⟨(R u30 Z688 30),(R (R (R Z5192 u62 62) u78 78) u126 126),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1862,Z6803,Z1862,Z1862⟩,(R u49 Z2591 49),Z3735⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4156 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1063 u22 22) u23 23),(R (R Z5678 u62 62) u126 126),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z2079,(R Z7422 u64 64),Z2079,Z2079⟩,Z2850⟩,⟨⟨(R Z294 u78 78),Z4608,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u92 Z1335 92),Z6044,(R u92 Z1335 92),(R u92 Z1335 92)⟩,(R u107 Z2269 107),Z3211⟩,⟨⟨Z484,Z4995,Z484,Z484⟩,⟨(R u87 Z1612 87),Z6440,(R u87 Z1612 87),(R u87 Z1612 87)⟩,Z2485,Z3506⟩,⟨⟨Z776,Z5267,Z776,Z776⟩,⟨(R u109 Z1925 109),(R Z6873 u64 64),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2660,Z3793⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4247 u62 62) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1145 u88 88) u94 94),(R (R Z5741 u62 62) u126 126),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2095,(R (R Z7577 u64 64) u88 88),Z2095,Z2095⟩,(R Z2891 u88 88)⟩,⟨⟨(R u87 Z336 87),(R (R Z4715 u62 62) u126 126),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u92 Z1389 92),Z6148,(R u92 Z1389 92),(R u92 Z1389 92)⟩,(R u45 Z2309 45),Z3298⟩,⟨⟨(R u43 Z530 43),(R Z5076 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1731,Z6612,Z1731,Z1731⟩,(R u113 Z2514 113),Z3602⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5366,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1985,(R Z7061 u16 16),Z1985,Z1985⟩,(R u49 Z2693 49),Z3847⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4016,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z936,(R (R (R Z5462 u22 22) u62 62) u126 126),Z936,Z936⟩,⟨Z2044,(R (R Z7306 u16 16) u64 64),Z2044,Z2044⟩,(R Z2781 u126 126)⟩,⟨⟨Z189,Z4455,Z189,Z189⟩,⟨(R u32 Z1221 32),Z5856,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2206,(R Z7841 u64 64),Z2206,Z2206⟩,(R u43 Z3018 43)⟩,⟨⟨Z388,(R Z4801 u22 22),Z388,Z388⟩,⟨(R u30 Z1471 30),(R Z6268 u16 16),(R u30 Z1471 30),(R u30 Z1471 30)⟩,(R u45 Z2334 45),Z3394⟩,⟨⟨(R u92 Z610 92),(R (R (R Z5136 u62 62) u78 78) u126 126),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨Z1807,(R Z6763 u64 64),Z1807,Z1807⟩,(R u113 Z2552 113),Z3680⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4102,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z999,Z5607,Z999,Z999⟩,⟨Z2061,(R Z7384 u16 16),Z2061,Z2061⟩,Z2821⟩,⟨⟨Z247,Z4524,Z247,Z247⟩,⟨Z1305,Z6005,Z1305,Z1305⟩,(R u107 Z2236 107),(R u124 (R u92 Z3097 92) 124)⟩,⟨⟨(R u65 Z434 65),(R Z4905 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u32 Z1575 32),Z6372,(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2435,Z3464⟩,⟨⟨(R Z747 u16 16),Z5207,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1877,(R Z6823 u88 88),Z1877,Z1877⟩,(R u113 Z2605 113),Z3758⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4176 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 Z1070 87),Z5692,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2083,(R Z7473 u64 64),Z2083,Z2083⟩,(R Z2865 u64 64)⟩,⟨⟨(R Z299 u78 78),Z4624,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1343,Z6076,Z1343,Z1343⟩,(R u107 Z2273 107),(R Z3236 u64 64)⟩,⟨⟨Z495,Z5011,Z495,Z495⟩,⟨(R u87 Z1616 87),(R Z6466 u88 88),(R u87 Z1616 87),(R u87 Z1616 87)⟩,(R u49 Z2492 49),Z3524⟩,⟨⟨Z821,Z5297,Z821,Z821⟩,⟨Z1950,(R Z6900 u64 64),Z1950,Z1950⟩,Z2666,Z3810⟩⟩,⟨⟨⟨Z139,Z4284,Z139,Z139⟩,⟨(R u87 Z1186 87),(R (R Z5752 u62 62) u126 126),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2099,(R (R Z7642 u64 64) u88 88),Z2099,Z2099⟩,(R u49 Z2902 49)⟩,⟨⟨(R u87 Z346 87),(R (R Z4732 u62 62) u126 126),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1397,Z6164,Z1397,Z1397⟩,(R u109 Z2313 109),Z3319⟩,⟨⟨(R u107 Z548 107),(R Z5081 u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1755,Z6640,Z1755,Z1755⟩,(R u113 Z2518 113),Z3617⟩,⟨⟨Z899,Z5372,Z899,Z899⟩,⟨Z1991,(R Z7162 u64 64),Z1991,Z1991⟩,(R u113 Z2713 113),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4041 u62 62) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z960,(R (R (R Z5486 u22 22) u62 62) u126 126),Z960,Z960⟩,⟨Z2049,(R (R Z7337 u16 16) u88 88),Z2049,Z2049⟩,Z2787⟩,⟨⟨Z193,(R (R Z4464 u62 62) u126 126),Z193,Z193⟩,⟨Z1275,(R (R Z5868 u62 62) u126 126),Z1275,Z1275⟩,(R u43 Z2221 43),(R u124 (R u107 Z3035 107) 124)⟩,⟨⟨Z397,(R (R Z4836 u62 62) u126 126),Z397,Z397⟩,⟨(R Z1514 u94 94),(R Z6284 u16 16),(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u109 Z2357 109),Z3415⟩,⟨⟨(R u45 Z631 45),(R (R (R Z5163 u62 62) u78 78) u126 126),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u107 Z1827 107),(R Z6781 u88 88),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2556 113),Z3707⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4120,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1008,(R (R Z5641 u62 62) u126 126),Z1008,Z1008⟩,⟨Z2065,(R (R Z7391 u16 16) u64 64),Z2065,Z2065⟩,(R u87 Z2831 87)⟩,⟨⟨(R Z272 u22 22),(R (R Z4546 u62 62) u126 126),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u30 Z1313 30),Z6012,(R u30 Z1313 30),(R u30 Z1313 30)⟩,(R u107 Z2240 107),(R u45 Z3117 45)⟩,⟨⟨Z455,Z4926,Z455,Z455⟩,⟨(R u32 Z1582 32),Z6388,(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R (R Z2459 u16 16) u64 64),Z3489⟩,⟨⟨Z753,(R Z5221 u22 22),Z753,Z753⟩,⟨Z1885,(R Z6838 u64 64),Z1885,Z1885⟩,(R u113 Z2617 113),Z3762⟩⟩,⟨⟨⟨Z87,(R (R (R Z4184 u62 62) u78 78) u126 126),Z87,Z87⟩,⟨Z1093,Z5701,Z1093,Z1093⟩,⟨Z2087,(R Z7487 u64 64),Z2087,Z2087⟩,Z2872⟩,⟨⟨Z318,Z4648,Z318,Z318⟩,⟨Z1353,(R Z6100 u64 64),Z1353,Z1353⟩,(R u107 Z2277 107),Z3255⟩,⟨⟨(R Z506 u78 78),(R (R Z5040 u62 62) u126 126),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u32 (R u30 Z1627 30) 32),(R Z6480 u88 88),(R u32 (R u30 Z1627 30) 32),(R u32 (R u30 Z1627 30) 32)⟩,(R u49 Z2505 49),Z3547⟩,⟨⟨(R (R Z827 u78 78) u96 96),(R (R Z5312 u62 62) u126 126),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1964,(R Z6926 u16 16),Z1964,Z1964⟩,(R u124 Z2672 124),Z3820⟩⟩,⟨⟨⟨Z159,(R (R Z4308 u62 62) u126 126),Z159,Z159⟩,⟨(R u87 Z1190 87),(R (R Z5805 u62 62) u126 126),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7677 u64 64) u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2942⟩,⟨⟨Z356,(R (R Z4749 u62 62) u126 126),Z356,Z356⟩,⟨(R u124 (R u92 Z1443 92) 124),(R Z6188 u88 88),(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,(R u109 Z2317 109),Z3326⟩,⟨⟨(R u107 Z558 107),(R Z5087 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1771,Z6676,Z1771,Z1771⟩,(R u49 Z2524 49),Z3632⟩,⟨⟨Z907,Z5398,Z907,Z907⟩,⟨Z1995,(R (R Z7187 u16 16) u64 64),Z1995,Z1995⟩,(R u113 Z2720 113),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4052 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z979 87),(R (R (R Z5504 u22 22) u62 62) u126 126),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z2053,(R (R (R Z7342 u16 16) u64 64) u88 88),Z2053,Z2053⟩,(R Z2809 u23 23)⟩,⟨⟨(R u1 Z206 1),Z4480,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1284,Z5960,Z1284,Z1284⟩,(R u43 Z2225 43),(R u107 Z3044 107)⟩,⟨⟨(R Z403 u88 88),(R (R Z4857 u62 62) u126 126),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1518,Z6300,Z1518,Z1518⟩,(R u45 (R u43 Z2383 43) 45),Z3433⟩,⟨⟨(R u109 Z659 109),(R (R (R Z5176 u62 62) u78 78) u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1850,(R Z6792 u64 64),Z1850,Z1850⟩,(R u49 Z2576 49),Z3716⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4140 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u92 Z1030 92),(R (R Z5652 u62 62) u126 126),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z2069,(R Z7399 u88 88),Z2069,Z2069⟩,Z2841⟩,⟨⟨Z285,Z4592,Z285,Z285⟩,⟨(R u30 Z1324 30),(R Z6028 u64 64),(R u30 Z1324 30),(R u30 Z1324 30)⟩,(R u43 Z2246 43),(R u109 Z3145 109)⟩,⟨⟨Z472,(R (R (R Z4964 u22 22) u62 62) u126 126),Z472,Z472⟩,⟨Z1591,Z6420,Z1591,Z1591⟩,Z2481,Z3496⟩,⟨⟨Z772,(R (R Z5256 u62 62) u126 126),Z772,Z772⟩,⟨Z1889,Z6869,Z1889,Z1889⟩,Z2651,Z3767⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4224,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1140,(R (R Z5730 u62 62) u126 126),Z1140,Z1140⟩,⟨Z2091,(R Z7551 u64 64),Z2091,Z2091⟩,Z2883⟩,⟨⟨(R u87 Z332 87),Z4692,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R Z1384 u28 28),Z6116,(R Z1384 u28 28),(R Z1384 u28 28)⟩,(R u45 Z2301 45),Z3262⟩,⟨⟨(R Z511 u78 78),(R (R Z5056 u62 62) u126 126),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6508,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u113 Z2509 113),Z3572⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5348,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1975,(R Z7021 u64 64),Z1975,Z1975⟩,Z2681,Z3830⟩⟩,⟨⟨⟨Z164,(R Z4338 u22 22),Z164,Z164⟩,⟨(R u87 Z1194 87),(R (R Z5821 u62 62) u126 126),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2175,Z7803,Z2175,Z2175⟩,(R u124 Z2975 124)⟩,⟨⟨Z372,(R (R Z4782 u62 62) u126 126),Z372,Z372⟩,⟨(R u92 Z1453 92),Z6220,(R u92 Z1453 92),(R u92 Z1453 92)⟩,(R u109 Z2325 109),Z3351⟩,⟨⟨(R Z587 u16 16),(R (R Z5098 u22 22) u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1778,Z6696,Z1778,Z1778⟩,(R u49 Z2528 49),Z3652⟩,⟨⟨Z922,(R (R Z5417 u62 62) u126 126),Z922,Z922⟩,⟨Z2015,(R Z7232 u88 88),Z2015,Z2015⟩,(R Z2757 u22 22),Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3991 u22 22),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z932,(R Z5442 u22 22),Z932,Z932⟩,⟨Z2022,(R Z7282 u64 64),Z2022,Z2022⟩,Z2772⟩,⟨⟨Z186,(R (R (R Z4362 u22 22) u62 62) u126 126),Z186,Z186⟩,⟨(R (R u87 Z1199 87) u88 88),Z5843,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2203,(R Z7831 u64 64),Z2203,Z2203⟩,(R Z2997 u126 126)⟩,⟨⟨Z381,Z4795,Z381,Z381⟩,⟨Z1466,(R (R Z6248 u16 16) u88 88),Z1466,Z1466⟩,(R u45 Z2330 45),Z3384⟩,⟨⟨(R u92 Z603 92),(R Z5130 u78 78),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1784,(R Z6747 u64 64),Z1784,Z1784⟩,(R u113 Z2549 113),Z3671⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4088,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z993,Z5597,Z993,Z993⟩,⟨Z2058,(R Z7377 u16 16),Z2058,Z2058⟩,Z2818⟩,⟨⟨(R u65 Z231 65),(R (R Z4508 u62 62) u126 126),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1301,Z5980,Z1301,Z1301⟩,(R u107 Z2233 107),(R u124 (R u92 Z3091 92) 124)⟩,⟨⟨(R u1 Z411 1),(R (R Z4896 u62 62) u126 126),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R u30 (R Z1544 u22 22) 30) u62 62),(R Z6348 u64 64),(R (R u30 (R Z1544 u22 22) 30) u62 62),(R (R u30 (R Z1544 u22 22) 30) u62 62)⟩,(R u109 (R u107 Z2419 107) 109),Z3460⟩,⟨⟨(R Z693 u16 16),Z5196,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1866,(R Z6805 u64 64),Z1866,Z1866⟩,(R u113 Z2602 113),Z3737⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4160 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1064 u22 22) u23 23),Z5680,(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z2080,(R Z7429 u88 88),Z2080,Z2080⟩,Z2853⟩,⟨⟨(R Z295 u78 78),(R (R Z4614 u62 62) u126 126),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u92 Z1336 92),Z6048,(R u92 Z1336 92),(R u92 Z1336 92)⟩,(R u107 Z2270 107),(R Z3232 u64 64)⟩,⟨⟨Z485,(R (R Z5000 u62 62) u126 126),Z485,Z485⟩,⟨(R u87 Z1613 87),Z6444,(R u87 Z1613 87),(R u87 Z1613 87)⟩,Z2486,Z3517⟩,⟨⟨Z808,(R (R Z5283 u62 62) u126 126),Z808,Z808⟩,⟨(R u109 Z1931 109),Z6875,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u124 Z2662 124),Z3794⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4248 u62 62) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1146 u94 94),(R (R Z5745 u62 62) u126 126),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2096,(R Z7617 u64 64),Z2096,Z2096⟩,(R Z2892 u88 88)⟩,⟨⟨(R u87 Z340 87),(R (R Z4716 u62 62) u126 126),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u92 Z1390 92),Z6152,(R u92 Z1390 92),(R u92 Z1390 92)⟩,(R u45 Z2310 45),(R u124 Z3307 124)⟩,⟨⟨(R u43 Z531 43),(R Z5077 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1742,Z6620,Z1742,Z1742⟩,(R u113 Z2515 113),Z3613⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5367,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1986,(R Z7066 u16 16),Z1986,Z1986⟩,(R u49 Z2694 49),Z3848⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4020,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z957 u23 23),(R Z5463 u22 22),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z2046,(R (R Z7319 u16 16) u64 64),Z2046,Z2046⟩,(R Z2784 u126 126)⟩,⟨⟨Z190,(R (R Z4461 u62 62) u126 126),Z190,Z190⟩,⟨(R (R Z1224 u22 22) u23 23),(R (R Z5858 u62 62) u126 126),(R (R Z1224 u22 22) u23 23),(R (R Z1224 u22 22) u23 23)⟩,⟨(R u43 Z2212 43),(R Z7842 u64 64),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨Z390,(R Z4805 u22 22),Z390,Z390⟩,⟨(R u30 Z1475 30),(R Z6272 u16 16),(R u30 Z1475 30),(R u30 Z1475 30)⟩,(R u45 Z2336 45),Z3395⟩,⟨⟨Z613,(R Z5139 u78 78),Z613,Z613⟩,⟨(R u107 Z1815 107),(R Z6773 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2553 113),Z3683⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4108,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1001,(R (R Z5623 u62 62) u126 126),Z1001,Z1001⟩,⟨Z2062,(R Z7385 u16 16),Z2062,Z2062⟩,(R u87 Z2822 87)⟩,⟨⟨Z262,Z4532,Z262,Z262⟩,⟨Z1306,Z6006,Z1306,Z1306⟩,(R u107 Z2237 107),(R u124 (R u92 Z3098 92) 124)⟩,⟨⟨(R u65 Z440 65),(R Z4912 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u32 Z1576 32),Z6376,(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R Z2456 u64 64),Z3465⟩,⟨⟨(R Z748 u16 16),(R Z5209 u22 22),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1879,(R Z6824 u88 88),Z1879,Z1879⟩,(R u113 Z2613 113),Z3759⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4181 u62 62) u78 78) u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1071 87),(R (R Z5696 u62 62) u126 126),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2084,(R Z7478 u64 64),Z2084,Z2084⟩,Z2867⟩,⟨⟨Z300,Z4628,Z300,Z300⟩,⟨(R u92 Z1347 92),Z6084,(R u92 Z1347 92),(R u92 Z1347 92)⟩,(R u124 (R u107 Z2274 107) 124),Z3237⟩,⟨⟨Z500,(R (R Z5027 u62 62) u126 126),Z500,Z500⟩,⟨Z1617,(R Z6468 u88 88),Z1617,Z1617⟩,(R u49 Z2495 49),Z3525⟩,⟨⟨(R (R Z824 u78 78) u96 96),(R (R Z5301 u62 62) u126 126),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1956,Z6910,Z1956,Z1956⟩,(R u124 Z2668 124),Z3813⟩⟩,⟨⟨⟨Z141,Z4292,Z141,Z141⟩,⟨(R u87 Z1187 87),Z5789,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2100,(R (R Z7666 u64 64) u88 88),Z2100,Z2100⟩,(R u113 Z2928 113)⟩,⟨⟨Z348,(R Z4733 u78 78),Z348,Z348⟩,⟨Z1412,(R Z6168 u64 64),Z1412,Z1412⟩,(R u109 Z2314 109),Z3320⟩,⟨⟨(R u107 Z551 107),(R Z5082 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1756,Z6648,Z1756,Z1756⟩,(R u113 Z2521 113),Z3618⟩,⟨⟨(R Z904 u22 22),(R (R Z5388 u62 62) u126 126),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1992,(R (R Z7176 u16 16) u88 88),Z1992,Z1992⟩,(R u113 Z2714 113),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4042 u62 62) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z967 87),(R (R (R Z5492 u22 22) u62 62) u126 126),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z2050,(R (R Z7338 u16 16) u88 88),Z2050,Z2050⟩,Z2795⟩,⟨⟨Z194,Z4468,Z194,Z194⟩,⟨Z1276,(R (R Z5871 u62 62) u126 126),Z1276,Z1276⟩,(R u43 Z2222 43),(R u107 Z3037 107)⟩,⟨⟨(R Z400 u88 88),Z4838,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1515 u94 94),(R Z6288 u16 16),(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u109 Z2360 109),Z3417⟩,⟨⟨(R u45 Z633 45),(R Z5165 u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u107 Z1828 107),Z6787,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2557 113),Z3708⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4124 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u92 Z1017 92),(R (R Z5645 u62 62) u126 126),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z2066,(R Z7392 u16 16),Z2066,Z2066⟩,(R u87 Z2833 87)⟩,⟨⟨Z276,(R (R Z4547 u62 62) u126 126),Z276,Z276⟩,⟨(R u30 Z1314 30),Z6016,(R u30 Z1314 30),(R u30 Z1314 30)⟩,(R u107 Z2241 107),(R u45 Z3119 45)⟩,⟨⟨Z459,(R (R Z4935 u62 62) u126 126),Z459,Z459⟩,⟨Z1584,Z6392,Z1584,Z1584⟩,(R (R Z2460 u16 16) u64 64),Z3491⟩,⟨⟨Z755,(R (R Z5245 u62 62) u126 126),Z755,Z755⟩,⟨Z1886,Z6857,Z1886,Z1886⟩,Z2628,Z3763⟩⟩,⟨⟨⟨Z88,(R Z4188 u78 78),Z88,Z88⟩,⟨Z1127,(R (R Z5703 u62 62) u126 126),Z1127,Z1127⟩,⟨Z2088,(R Z7488 u64 64),Z2088,Z2088⟩,Z2877⟩,⟨⟨(R Z323 u23 23),(R (R Z4668 u62 62) u126 126),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1360,Z6104,Z1360,Z1360⟩,(R u124 (R u107 Z2278 107) 124),Z3258⟩,⟨⟨(R Z507 u78 78),(R (R Z5045 u62 62) u126 126),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R u32 (R (R Z1650 u16 16) u28 28) 32) u64 64),(R Z6484 u88 88),(R (R u32 (R (R Z1650 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1650 u16 16) u28 28) 32) u64 64)⟩,(R u113 Z2506 113),Z3553⟩,⟨⟨(R Z828 u96 96),(R Z5319 u22 22),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1965,(R (R Z6931 u16 16) u64 64),Z1965,Z1965⟩,Z2673,Z3823⟩⟩,⟨⟨⟨Z160,Z4312,Z160,Z160⟩,⟨(R u87 Z1191 87),(R (R Z5809 u62 62) u126 126),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7684 u64 64) u88 88),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2946⟩,⟨⟨Z359,(R Z4752 u78 78),Z359,Z359⟩,⟨(R u92 Z1447 92),Z6204,(R u92 Z1447 92),(R u92 Z1447 92)⟩,(R u109 Z2320 109),Z3328⟩,⟨⟨Z559,(R (R Z5089 u22 22) u78 78),Z559,Z559⟩,⟨Z1772,Z6680,Z1772,Z1772⟩,(R u49 Z2525 49),Z3635⟩,⟨⟨(R Z908 u22 22),(R (R Z5401 u62 62) u126 126),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1996,(R Z7201 u64 64),Z1996,Z1996⟩,(R u113 Z2726 113),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4064 u22 22),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z986,(R Z5505 u22 22),Z986,Z986⟩,⟨Z2054,(R Z7371 u16 16),Z2054,Z2054⟩,(R Z2810 u23 23)⟩,⟨⟨(R u1 Z211 1),Z4484,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1286,Z5964,Z1286,Z1286⟩,(R u107 Z2227 107),(R u107 Z3045 107)⟩,⟨⟨(R Z404 u88 88),Z4858,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u32 (R u30 Z1520 30) 32),(R Z6304 u88 88),(R u32 (R u30 Z1520 30) 32),(R u32 (R u30 Z1520 30) 32)⟩,(R u45 (R u43 Z2393 43) 45),Z3434⟩,⟨⟨(R u109 Z660 109),(R (R (R Z5181 u62 62) u78 78) u126 126),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1853,(R Z6794 u88 88),Z1853,Z1853⟩,(R u49 Z2579 49),Z3719⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4142 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1031,Z5656,Z1031,Z1031⟩,⟨Z2076,Z7406,Z2076,Z2076⟩,Z2843⟩,⟨⟨Z286,Z4596,Z286,Z286⟩,⟨(R u30 Z1325 30),Z6032,(R u30 Z1325 30),(R u30 Z1325 30)⟩,(R u43 Z2247 43),(R u109 Z3147 109)⟩,⟨⟨Z475,(R Z4965 u22 22),Z475,Z475⟩,⟨(R u87 Z1609 87),Z6424,(R u87 Z1609 87),(R u87 Z1609 87)⟩,Z2482,Z3498⟩,⟨⟨Z773,Z5257,Z773,Z773⟩,⟨(R u45 Z1892 45),Z6870,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R Z2653 u60 60),Z3769⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4232,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1142 u88 88) u94 94),Z5733,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2092,Z7558,Z2092,Z2092⟩,Z2887⟩,⟨⟨Z333,(R (R Z4702 u62 62) u126 126),Z333,Z333⟩,⟨(R Z1385 u28 28),(R Z6124 u88 88),(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u45 Z2306 45),Z3263⟩,⟨⟨Z512,(R Z5057 u78 78),Z512,Z512⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6524,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2510 113),Z3575⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5350 u62 62) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1981,(R Z7026 u64 64),Z1981,Z1981⟩,(R u49 Z2682 49),Z3831⟩⟩,⟨⟨⟨Z173,(R Z4340 u22 22),Z173,Z173⟩,⟨(R (R u87 Z1195 87) u88 88),(R (R Z5826 u62 62) u126 126),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2177,Z7805,Z2177,Z2177⟩,(R u124 Z2976 124)⟩,⟨⟨(R Z377 u16 16),Z4788,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u124 (R u92 Z1454 92) 124),(R Z6230 u64 64),(R u124 (R u92 Z1454 92) 124),(R u124 (R u92 Z1454 92) 124)⟩,(R u109 Z2326 109),Z3357⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R (R (R Z5100 u22 22) u62 62) u78 78) u126 126),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1779,(R Z6708 u64 64),Z1779,Z1779⟩,(R u49 Z2529 49),Z3653⟩,⟨⟨Z926,(R Z5431 u22 22),Z926,Z926⟩,⟨Z2017,(R (R Z7237 u64 64) u88 88),Z2017,Z2017⟩,(R (R Z2759 u22 22) u62 62),Z3910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4004,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z933,(R Z5446 u22 22),Z933,Z933⟩,⟨Z2032,(R Z7291 u64 64),Z2032,Z2032⟩,Z2773⟩,⟨⟨Z187,(R (R (R Z4364 u22 22) u62 62) u126 126),Z187,Z187⟩,⟨(R u32 Z1218 32),(R (R Z5852 u62 62) u126 126),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2204,Z7833,Z2204,Z2204⟩,Z2999⟩,⟨⟨Z383,(R (R Z4797 u62 62) u126 126),Z383,Z383⟩,⟨(R u30 Z1467 30),(R Z6252 u16 16),(R u30 Z1467 30),(R u30 Z1467 30)⟩,(R u45 Z2331 45),Z3388⟩,⟨⟨(R u92 Z605 92),(R Z5131 u78 78),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u43 Z1789 43),(R Z6748 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2550 113),Z3672⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4092,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z995,Z5604,Z995,Z995⟩,⟨Z2059,(R (R Z7382 u16 16) u64 64),Z2059,Z2059⟩,Z2819⟩,⟨⟨(R u65 Z239 65),Z4512,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1302,(R Z5984 u88 88),Z1302,Z1302⟩,(R u107 Z2234 107),(R u124 (R u92 Z3093 92) 124)⟩,⟨⟨(R u1 Z414 1),(R (R Z4899 u62 62) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1572,Z6352,Z1572,Z1572⟩,(R u109 (R u107 Z2420 107) 109),Z3462⟩,⟨⟨Z724,Z5197,Z724,Z724⟩,⟨Z1875,Z6812,Z1875,Z1875⟩,(R u113 Z2603 113),Z3741⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4166 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R Z5685 u62 62) u126 126),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2081,(R (R Z7433 u64 64) u88 88),Z2081,Z2081⟩,Z2859⟩,⟨⟨(R Z297 u78 78),(R (R Z4616 u62 62) u126 126),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u92 Z1337 92),Z6052,(R u92 Z1337 92),(R u92 Z1337 92)⟩,(R u124 (R u107 Z2271 107) 124),(R Z3234 u64 64)⟩,⟨⟨Z488,Z5007,Z488,Z488⟩,⟨Z1614,(R Z6452 u88 88),Z1614,Z1614⟩,(R u49 Z2490 49),Z3519⟩,⟨⟨Z810,(R (R Z5290 u62 62) u126 126),Z810,Z810⟩,⟨Z1939,(R Z6882 u64 64),Z1939,Z1939⟩,(R u124 Z2663 124),Z3795⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4272,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1147 u88 88) u94 94),Z5746,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2097,(R Z7622 u64 64),Z2097,Z2097⟩,Z2893⟩,⟨⟨(R u87 Z342 87),Z4720,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u92 Z1391 92),Z6156,(R u92 Z1391 92),(R u92 Z1391 92)⟩,(R u45 Z2311 45),(R (R Z3314 u96 96) u126 126)⟩,⟨⟨(R u107 Z542 107),(R Z5079 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1743,Z6624,Z1743,Z1743⟩,(R u113 Z2516 113),Z3614⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5368,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1988,(R (R Z7067 u16 16) u64 64),Z1988,Z1988⟩,(R u113 Z2708 113),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4030,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z958 u23 23),(R (R (R Z5479 u22 22) u62 62) u126 126),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z2047,(R (R Z7331 u16 16) u64 64),Z2047,Z2047⟩,(R Z2785 u126 126)⟩,⟨⟨Z191,(R (R Z4462 u62 62) u126 126),Z191,Z191⟩,⟨Z1254,(R (R Z5862 u62 62) u126 126),Z1254,Z1254⟩,⟨(R u43 Z2213 43),(R Z7845 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨Z392,(R (R (R Z4811 u22 22) u62 62) u126 126),Z392,Z392⟩,⟨Z1503,(R Z6276 u16 16),Z1503,Z1503⟩,(R u45 Z2338 45),Z3399⟩,⟨⟨Z618,(R (R (R Z5146 u62 62) u78 78) u126 126),Z618,Z618⟩,⟨(R u107 Z1818 107),(R (R Z6778 u16 16) u64 64),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2554 113),Z3684⟩⟩,⟨⟨⟨Z35,(R (R Z4114 u62 62) u126 126),Z35,Z35⟩,⟨Z1002,(R (R Z5630 u62 62) u126 126),Z1002,Z1002⟩,⟨Z2063,(R Z7388 u16 16),Z2063,Z2063⟩,(R u87 Z2823 87)⟩,⟨⟨(R Z268 u22 22),Z4540,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1307,Z6007,Z1307,Z1307⟩,(R u107 Z2238 107),(R u124 Z3099 124)⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4919 u62 62) u78 78) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u32 Z1578 32),Z6380,(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R Z2457 u16 16),Z3467⟩,⟨⟨(R Z749 u16 16),(R Z5211 u22 22),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1882,(R (R Z6828 u64 64) u88 88),Z1882,Z1882⟩,(R u113 Z2614 113),Z3760⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4182 u62 62) u78 78) u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1082 87),Z5697,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2085,Z7480,Z2085,Z2085⟩,Z2868⟩,⟨⟨Z309,Z4636,Z309,Z309⟩,⟨(R u92 Z1348 92),Z6092,(R u92 Z1348 92),(R u92 Z1348 92)⟩,(R u107 Z2275 107),Z3238⟩,⟨⟨Z501,Z5032,Z501,Z501⟩,⟨(R u87 Z1618 87),(R Z6472 u88 88),(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u49 Z2499 49),Z3545⟩,⟨⟨(R Z825 u78 78),(R (R Z5305 u62 62) u126 126),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1961,(R Z6916 u64 64),Z1961,Z1961⟩,(R u124 Z2669 124),Z3817⟩⟩,⟨⟨⟨Z156,(R (R Z4306 u62 62) u126 126),Z156,Z156⟩,⟨(R u87 Z1188 87),Z5791,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7672 u64 64) u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u113 Z2934 113)⟩,⟨⟨Z353,Z4734,Z353,Z353⟩,⟨(R u92 Z1441 92),(R Z6172 u16 16),(R u92 Z1441 92),(R u92 Z1441 92)⟩,(R u109 Z2315 109),Z3322⟩,⟨⟨(R u107 Z556 107),(R Z5083 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1768,Z6660,Z1768,Z1768⟩,Z2522,Z3619⟩,⟨⟨(R Z905 u22 22),Z5392,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1993,(R Z7180 u16 16),Z1993,Z1993⟩,(R u113 Z2718 113),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4043 u62 62) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z968 87),(R (R (R Z5497 u22 22) u62 62) u126 126),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z2051,(R (R Z7339 u16 16) u88 88),Z2051,Z2051⟩,Z2801⟩,⟨⟨(R u1 Z195 1),Z4470,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1279,Z5953,Z1279,Z1279⟩,(R u43 Z2223 43),(R u107 Z3041 107)⟩,⟨⟨Z401,(R (R Z4847 u62 62) u126 126),Z401,Z401⟩,⟨(R Z1516 u94 94),(R (R Z6292 u16 16) u64 64),(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R (R Z2381 u78 78) u126 126),Z3418⟩,⟨⟨(R u45 Z634 45),(R Z5166 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1833,Z6788,Z1833,Z1833⟩,(R u113 Z2558 113),Z3712⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4128 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1025,Z5646,Z1025,Z1025⟩,⟨Z2067,(R (R Z7394 u16 16) u64 64),Z2067,Z2067⟩,Z2834⟩,⟨⟨Z277,(R (R Z4548 u62 62) u126 126),Z277,Z277⟩,⟨Z1316,Z6020,Z1316,Z1316⟩,(R u43 Z2243 43),(R u45 Z3121 45)⟩,⟨⟨Z460,Z4941,Z460,Z460⟩,⟨Z1585,(R Z6400 u64 64),Z1585,Z1585⟩,Z2474,Z3493⟩,⟨⟨Z758,Z5247,Z758,Z758⟩,⟨Z1887,Z6863,Z1887,Z1887⟩,Z2647,Z3764⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4190,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1128,(R (R Z5707 u62 62) u126 126),Z1128,Z1128⟩,⟨Z2089,(R Z7507 u88 88),Z2089,Z2089⟩,Z2878⟩,⟨⟨(R u87 Z329 87),Z4680,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1371,(R Z6108 u16 16),Z1371,Z1371⟩,(R u45 Z2299 45),Z3260⟩,⟨⟨(R Z508 u78 78),(R (R Z5049 u62 62) u126 126),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1678,(R Z6488 u88 88),Z1678,Z1678⟩,(R u113 Z2507 113),Z3555⟩,⟨⟨(R (R Z829 u78 78) u96 96),(R (R (R Z5325 u22 22) u62 62) u126 126),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1967,(R (R Z6981 u64 64) u88 88),Z1967,Z1967⟩,(R u124 Z2674 124),Z3826⟩⟩,⟨⟨⟨Z161,(R Z4324 u22 22),Z161,Z161⟩,⟨(R u87 Z1192 87),(R (R Z5816 u62 62) u126 126),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7687 u64 64) u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R (R Z2968 u60 60) u62 62)⟩,⟨⟨Z363,(R (R (R Z4766 u62 62) u78 78) u126 126),Z363,Z363⟩,⟨(R u124 (R u92 Z1448 92) 124),Z6208,(R u124 (R u92 Z1448 92) 124),(R u124 (R u92 Z1448 92) 124)⟩,(R u109 Z2321 109),Z3333⟩,⟨⟨Z565,(R (R Z5090 u22 22) u78 78),Z565,Z565⟩,⟨Z1774,Z6684,Z1774,Z1774⟩,(R u49 Z2526 49),Z3639⟩,⟨⟨Z920,(R (R Z5410 u62 62) u126 126),Z920,Z920⟩,⟨Z2006,(R Z7214 u64 64),Z2006,Z2006⟩,Z2734,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4076,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z989,(R (R (R Z5508 u22 22) u62 62) u126 126),Z989,Z989⟩,⟨Z2055,(R Z7372 u16 16),Z2055,Z2055⟩,(R Z2811 u23 23)⟩,⟨⟨(R u1 Z213 1),Z4492,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1287,(R Z5968 u16 16),Z1287,Z1287⟩,(R u107 Z2228 107),(R u124 Z3079 124)⟩,⟨⟨(R Z405 u88 88),(R (R Z4881 u62 62) u126 126),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u32 (R u30 Z1522 30) 32),Z6320,(R u32 (R u30 Z1522 30) 32),(R u32 (R u30 Z1522 30) 32)⟩,(R u45 (R u43 Z2394 43) 45),Z3436⟩,⟨⟨(R u109 Z663 109),(R (R (R Z5185 u62 62) u78 78) u126 126),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1858,Z6800,Z1858,Z1858⟩,(R u49 Z2587 49),Z3722⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4144 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u92 Z1035 92),(R (R Z5661 u62 62) u126 126),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z2077,Z7408,Z2077,Z2077⟩,Z2844⟩,⟨⟨Z289,Z4600,Z289,Z289⟩,⟨(R u30 Z1326 30),Z6036,(R u30 Z1326 30),(R u30 Z1326 30)⟩,(R u43 Z2249 43),(R u109 Z3150 109)⟩,⟨⟨Z478,(R (R Z4989 u62 62) u126 126),Z478,Z478⟩,⟨Z1610,Z6428,Z1610,Z1610⟩,Z2483,Z3500⟩,⟨⟨Z774,Z5264,Z774,Z774⟩,⟨(R u109 Z1918 109),Z6871,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R Z2654 u60 60),Z3773⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4245 u62 62) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1143 u88 88) u94 94),(R (R Z5736 u62 62) u126 126),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2093,(R Z7560 u64 64),Z2093,Z2093⟩,(R Z2888 u88 88)⟩,⟨⟨(R u87 Z334 87),(R (R Z4704 u62 62) u126 126),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u92 Z1387 92),Z6128,(R u92 Z1387 92),(R u92 Z1387 92)⟩,(R u45 Z2307 45),(R u124 Z3295 124)⟩,⟨⟨(R u43 Z519 43),(R (R Z5058 u22 22) u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6604,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2512 113),Z3578⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5352,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1982,(R Z7036 u64 64),Z1982,Z1982⟩,(R u49 Z2688 49),Z3842⟩⟩,⟨⟨⟨Z174,(R Z4348 u22 22),Z174,Z174⟩,⟨(R (R u87 Z1196 87) u88 88),(R (R Z5830 u62 62) u126 126),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2178,(R Z7807 u64 64),Z2178,Z2178⟩,(R u124 Z2986 124)⟩,⟨⟨(R Z378 u16 16),Z4791,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u124 (R u92 Z1455 92) 124),(R Z6236 u16 16),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,(R u109 Z2327 109),Z3372⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z5119 u78 78),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1780,Z6725,Z1780,Z1780⟩,(R u49 Z2530 49),Z3654⟩,⟨⟨Z927,(R Z5435 u22 22),Z927,Z927⟩,⟨Z2018,(R Z7247 u64 64),Z2018,Z2018⟩,(R (R Z2760 u22 22) u62 62),(R (R Z3966 u62 62) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21767 ok21767)
