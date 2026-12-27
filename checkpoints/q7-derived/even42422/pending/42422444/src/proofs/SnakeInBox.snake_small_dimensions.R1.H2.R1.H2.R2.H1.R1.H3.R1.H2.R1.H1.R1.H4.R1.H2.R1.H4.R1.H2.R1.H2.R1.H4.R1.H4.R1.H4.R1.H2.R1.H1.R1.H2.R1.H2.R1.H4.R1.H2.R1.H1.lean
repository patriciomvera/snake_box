import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit333356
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
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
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
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit333356
namespace Q7.Orbit333356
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

end Q7.Orbit333356
namespace Cert333356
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
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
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
end Cert333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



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
private def s37318 : Store4 := (node (node (node (node (node (node (lf 1597573) (lf 9445872513899808129212) (lf 7453376396575170412558) (lf 1597573)) (node (lf 160532187676709) (lf 1144052856904466556) (lf 160532187676709) (lf 160532187676709)) (node (lf 178125984563269) (lf 7379535391378320605224) (lf 178125984563269) (lf 178125984563269)) (node (lf 8389369885) (lf 1157536165915082788) (lf 8389369885) (lf 8389369885))) (node (node (lf 918820095555379332) (lf 3359007) (lf 9076536757075279380502) (lf 918820095555379332)) (node (lf 846773498580074636) (lf 7896107262643771342864) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 100344827939109294114947140) (lf 8855419042361449857082) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2007269) (lf 1157554859894734918) (lf 2007269) (lf 2007269))) (node (node (lf 117110136283269) (lf 3342675) (lf 882795691481841700) (lf 117110136283269)) (node (lf 134702322458773) (lf 7379517368183718068248) (lf 134702322458773) (lf 134702322458773)) (node (lf 185823505580115) (lf 639588115115261964) (lf 185823505580115) (lf 185823505580115)) (node (lf 17114734767) (lf 9076680864566774104072) (lf 17114734767) (lf 17114734767))) (node (node (lf 15944730714125) (lf 878296495001272336) (lf 1062958370958917674) (lf 15944730714125)) (node (lf 12685107381) (lf 8043708243428550230044) (lf 12685107381) (lf 12685107381)) (node (lf 9076798002144061472918) (lf 725164212334313492) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8523800663) (lf 8707809035685718540300) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1188972293469110281) (lf 1056893) (lf 9076861011850404134926) (lf 1188972293469110281)) (node (lf 3691323431) (lf 6420169578360718196752) (lf 3691323431) (lf 3691323431)) (node (lf 47834058006599) (lf 8043699245025388494892) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523604055) (lf 1157532867514368038) (lf 8523604055) (lf 8523604055))) (node (node (lf 113811198713999) (lf 3506473) (lf 7453376400973216923670) (lf 113811198713999)) (node (lf 855780697969049742) (lf 9372080975723843518480) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 130306960629901) (lf 9372062994310682837068) (lf 130306960629901) (lf 130306960629901)) (node (lf 15369576617) (lf 1098993765584617505) (lf 15369576617) (lf 15369576617))) (node (node (lf 100615985504407) (lf 3514795) (lf 9224281854147646013476) (lf 100615985504407)) (node (lf 16577388695) (lf 8855355973274968883224) (lf 16577388695) (lf 16577388695)) (node (lf 102762974726248130400518164) (lf 141296639754252) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 13577380161132188794928) (lf 7748272099076415275020) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 103914386137229) (lf 927848735823216664) (lf 1126035154961088554) (lf 103914386137229)) (node (lf 4228243487) (lf 7822194193255813709854) (lf 4228243487) (lf 4228243487)) (node (lf 16711885013) (lf 1157554856539291668) (lf 16711885013) (lf 16711885013)) (node (lf 66528440393785) (lf 6124994650483552600078) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 900812294652502148) (lf 3178761) (lf 9076536755975767752724) (lf 900812294652502148)) (node (lf 11342766245) (lf 7379409277394614468624) (lf 11342766245) (lf 11342766245)) (node (lf 114912455614661) (lf 8043618181331607306286) (lf 114912455614661) (lf 114912455614661)) (node (lf 778321) (lf 111059332055082) (lf 778321) (lf 778321))) (node (node (lf 82209907356971112272592904) (lf 3375425) (lf 9224119719063502241818) (lf 82209907356971112272592904)) (node (lf 11879686289) (lf 6641539518842936737816) (lf 11879686289) (lf 11879686289)) (node (lf 13893198023) (lf 9372081028500401651824) (lf 13893198023) (lf 13893198023)) (node (lf 16846250187) (lf 6051171642093026263048) (lf 16846250187) (lf 16846250187))) (node (node (lf 119307280507029) (lf 3277173) (lf 8707745999584586399782) (lf 119307280507029)) (node (lf 12416639129) (lf 7895918118056491204636) (lf 12416639129) (lf 12416639129)) (node (lf 9003002018649834406084) (lf 1125988426924900364) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1990867) (lf 7305649320498383061004) (lf 1990867) (lf 1990867))) (node (node (lf 52228882882575) (lf 878304192522305566) (lf 8707809067571555745862) (lf 52228882882575)) (node (lf 516129) (lf 7379517371482252951582) (lf 516129) (lf 516129)) (node (lf 104575551798932480008470554) (lf 1157559254720086038) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1702428837122097210) (lf 9224065669270903930894) (lf 1702428837122097210) (lf 1702428837122097210)))) (node (node (node (lf 5167751181) (lf 3326229) (lf 1107966880112787476) (lf 5167751181)) (node (lf 3959791659) (lf 8043555114444149587984) (lf 3959791659) (lf 3959791659)) (node (lf 1486237360290627659) (lf 8043618185729653817398) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 2105565) (lf 909834887673495620) (lf 2105565) (lf 2105565))) (node (node (lf 46731190542357) (lf 3424585) (lf 9224263834251578359834) (lf 46731190542357)) (node (lf 11363716799950966136852) (lf 7379472332187444281368) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 5436416017) (lf 738678858701897736) (lf 5436416017) (lf 5436416017)) (node (lf 139104396091565) (lf 7453178234893030866952) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 6107144219) (lf 3391869) (lf 9002956955159259398182) (lf 6107144219)) (node (lf 16845873339) (lf 7379517370382741323804) (lf 16845873339) (lf 16845873339)) (node (lf 119311441649815) (lf 891790796242821134) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664461525) (lf 1098955282677317644) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 8191210140627843104910) (lf 1144021519950659638) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 2105533) (lf 8043699237328807100446) (lf 2105533) (lf 2105533)) (node (lf 138003407790235) (lf 1062938033081122842) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727732019261) (lf 9002758783581515202574) (lf 68727732019261) (lf 68727732019261))))) (node (node (node (node (lf 11074084997) (lf 115457138711704186634616894) (lf 9076689875064563744782) (lf 11074084997)) (node (lf 99517145063557) (lf 6346364587667236257808) (lf 99517145063557) (lf 99517145063557)) (node (lf 112713432342661) (lf 9298077839840896450600) (lf 112713432342661) (lf 112713432342661)) (node (lf 14832853149) (lf 1062939679260966945) (lf 14832853149) (lf 14832853149))) (node (node (lf 7527046286980976582788) (lf 3178789) (lf 7453232285785140805654) (lf 7527046286980976582788)) (node (lf 1062952877763625100) (lf 9371846788543219826704) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 114912724082885) (lf 9372026955618059157562) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906676933) (lf 1157562556476244038) (lf 15906676933) (lf 15906676933))) (node (node (lf 954862087250813060) (lf 3359063) (lf 1062939679261016100) (lf 954862087250813060)) (node (lf 11437260579666835849238) (lf 7600896311467144855576) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 981902380739748034) (lf 1157506477490077708) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 15772278959) (lf 8707773004689676255240) (lf 15772278959) (lf 15772278959))) (node (node (lf 51129237069837) (lf 954870333050617872) (lf 945866977925742634) (lf 51129237069837)) (node (lf 12685058221) (lf 9150566931048665137180) (lf 12685058221) (lf 12685058221)) (node (lf 8120901719) (lf 1157515274120101908) (lf 8120901719) (lf 8120901719)) (node (lf 140204444672215) (lf 5682263785514463297550) (lf 140204444672215) (lf 140204444672215)))) (node (node (node (lf 84122371432581) (lf 2105597) (lf 6124994653782087483412) (lf 84122371432581)) (node (lf 11678318759) (lf 7526974222785304559632) (lf 11678318759) (lf 11678318759)) (node (lf 118211393167559) (lf 9371900847131911159852) (lf 118211393167559) (lf 118211393167559)) (node (lf 14967070935) (lf 1062940778772611105) (lf 14967070935) (lf 14967070935))) (node (node (lf 113261375783055) (lf 3391789) (lf 738675004102967322) (lf 113261375783055)) (node (lf 7583703087) (lf 6420169582758764707864) (lf 7583703087) (lf 7583703087)) (node (lf 8707854109071898132620) (lf 9150548947436481200212) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16711753897) (lf 1157560360003092588) (lf 16711753897) (lf 16711753897))) (node (node (lf 100066162573463) (lf 3309933) (lf 9224480012531250675748) (lf 100066162573463)) (node (lf 135801968320663) (lf 9298113859841822457880) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510330785989) (lf 891789696731193356) (lf 121510330785989) (lf 121510330785989)) (node (lf 1974449) (lf 6124985642184786214924) (lf 1974449) (lf 1974449))) (node (node (lf 6936696433977169445004) (lf 878288799225069596) (lf 9002902928456405270596) (lf 6936696433977169445004)) (node (lf 12819325103) (lf 9297933719155262193694) (lf 12819325103) (lf 12819325103)) (node (lf 16711884953) (lf 1157562553120800788) (lf 16711884953) (lf 16711884953)) (node (lf 16712130805) (lf 8707538820807587446798) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 352269) (lf 3326217) (lf 7453232284685629177876) (lf 352269)) (node (lf 12416524455) (lf 8043492064049366286352) (lf 12416524455) (lf 12416524455)) (node (lf 14027399367) (lf 9372080992216517935150) (lf 14027399367) (lf 14027399367)) (node (lf 761889) (lf 141301337702442) (lf 761889) (lf 761889))) (node (node (lf 79724190736521) (lf 3506497) (lf 945840589646413850) (lf 79724190736521)) (node (lf 16174686353) (lf 7600770210677578252312) (lf 16174686353) (lf 16174686353)) (node (lf 14966972615) (lf 141303082745889) (lf 14966972615) (lf 14966972615)) (node (lf 62129722466349) (lf 7453124191697502322696) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 119307280490633) (lf 3375481) (lf 7453376409769309945894) (lf 119307280490633)) (node (lf 16711622837) (lf 9297870667660967264284) (lf 16711622837) (lf 16711622837)) (node (lf 9003002017000365523092) (lf 725162012908371982) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 66528305913909) (lf 7305658327697637818380) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 86441664369572614550798350) (lf 954870333990141982) (lf 9003074066341757288518) (lf 86441664369572614550798350)) (node (lf 466993) (lf 7379535385880762466334) (lf 466993) (lf 466993)) (node (lf 138003542139091) (lf 738678859909857306) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067032763) (lf 7453223274187839537166) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 42334217805837) (lf 3326231) (lf 7453376399873705295892) (lf 42334217805837)) (node (lf 59926403964965) (lf 7379481334988652527632) (lf 59926403964965) (lf 59926403964965)) (node (lf 129207314800843) (lf 9371900852629469298742) (lf 129207314800843) (lf 129207314800843)) (node (lf 1777825) (lf 1157540566109143108) (lf 1777825) (lf 1777825))) (node (node (lf 1243039678521868309) (lf 3244363) (lf 9076707896060143026202) (lf 1243039678521868309)) (node (lf 16443187381) (lf 7895981166252251250712) (lf 16443187381) (lf 16443187381)) (node (lf 16174948559) (lf 141296371318792) (lf 16174948559) (lf 16174948559)) (node (lf 130307497500845) (lf 7748380183268449107976) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 50031738740763) (lf 3506557) (lf 9076897053841562697766) (lf 50031738740763)) (node (lf 138001528610971) (lf 7822257242551085383708) (lf 138001528610971) (lf 138001528610971)) (node (lf 122609976631447) (lf 1157536164438687758) (lf 122609976631447) (lf 122609976631447)) (node (lf 9298276040563618513108) (lf 7453367388276404027404) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 270365) (lf 963882483530252364) (lf 270365) (lf 270365)) (node (lf 1450145) (lf 8043744273325080887326) (lf 1450145) (lf 1450145)) (node (lf 9224371956933029609626) (lf 1107974029354909722) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672658288700) (lf 891790796242894862) (lf 114852675792889672658288700) (lf 114852675792889672658288700))))) (node (node (node (node (lf 13221601413) (lf 17114816735) (lf 9002920913168100835342) (lf 13221601413)) (node (lf 810742502202318980) (lf 7379382255796850196496) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 125907840311429) (lf 7379508371979579588652) (lf 125907840311429) (lf 125907840311429)) (node (lf 16980353229) (lf 1157560355171254308) (lf 16980353229) (lf 16980353229))) (node (node (lf 25840603766799) (lf 3309861) (lf 882787994900447254) (lf 25840603766799)) (node (lf 11142112670088899641358) (lf 9371864802941729341456) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 121509793849485) (lf 9372026963314640552008) (lf 121509793849485) (lf 121509793849485)) (node (lf 15369543845) (lf 1062960571391770698) (lf 15369543845) (lf 15369543845))) (node (node (lf 47830836387863) (lf 3391835) (lf 9076680879959936892964) (lf 47830836387863)) (node (lf 16577405111) (lf 7527172385566955733016) (lf 16577405111) (lf 16577405111)) (node (lf 1744981) (lf 1157509776025010188) (lf 1744981) (lf 1744981)) (node (lf 131957100495022) (lf 9076861008551869251592) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 85837127663781805736280076) (lf 878287699444989976) (lf 1126010965704917034) (lf 85837127663781805736280076)) (node (lf 16980091053) (lf 9372080982320913285148) (lf 16980091053) (lf 16980091053)) (node (lf 8120901705) (lf 88520618491924) (lf 8120901705) (lf 8120901705)) (node (lf 135805995245751) (lf 7305577264003856629774) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 110511187370117) (lf 3318163) (lf 9076473705580984451092) (lf 110511187370117)) (node (lf 22542605918217) (lf 8043483056850111528976) (lf 22542605918217) (lf 22542605918217)) (node (lf 117661570228418) (lf 9371909854331165917228) (lf 117661570228418) (lf 117661570228418)) (node (lf 14967038159) (lf 107756703268897) (lf 14967038159) (lf 14967038159))) (node (node (lf 9346855575561) (lf 3359023) (lf 9224110711864247484442) (lf 9346855575561)) (node (lf 3288670225) (lf 7895909108658213191704) (lf 3288670225) (lf 3288670225)) (node (lf 52232104534031) (lf 9372081013107238862932) (lf 52232104534031) (lf 52232104534031)) (node (lf 136354744303784) (lf 1157562559697469558) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 117659959279767) (lf 3441009) (lf 945847186716180518) (lf 117659959279767)) (node (lf 8120639543) (lf 6346391615862070296604) (lf 8120639543) (lf 8120639543)) (node (lf 117112149942421) (lf 945844441829752844) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846332147) (lf 7305586270103599759372) (lf 16846332147) (lf 16846332147))) (node (node (lf 8117414157133615890572) (lf 963877533110681628) (lf 9002920942854914785348) (lf 8117414157133615890572)) (node (lf 12819292319) (lf 7822203200455068467230) (lf 12819292319) (lf 12819292319)) (node (lf 67626341195859) (lf 88520752709654) (lf 67626341195859) (lf 67626341195859)) (node (lf 16712114361) (lf 6051225688587089690638) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 614415) (lf 3440913) (lf 9076545763175022510100) (lf 614415)) (node (lf 101716168319113) (lf 7379454313390888255504) (lf 101716168319113) (lf 101716168319113)) (node (lf 14027399365) (lf 9371864822732938641460) (lf 14027399365) (lf 14027399365)) (node (lf 106390194915959185433296928) (lf 134151224066090) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 114908697059465) (lf 3195205) (lf 1125984577425588250) (lf 114908697059465)) (node (lf 16308986037) (lf 8855148807692109463576) (lf 16308986037) (lf 16308986037)) (node (lf 8191291231262545068174) (lf 1157502079175065608) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1639371844329504812) (lf 9224011622776840503304) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 7969822190145161576596) (lf 3473785) (lf 9076689888258703278118) (lf 7969822190145161576596)) (node (lf 1531963) (lf 8043555121041219354652) (lf 1531963) (lf 1531963)) (node (lf 47834326425623) (lf 1157515273717448718) (lf 47834326425623) (lf 47834326425623)) (node (lf 1675407238955171892) (lf 9002758782482003574796) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 122606218076311) (lf 1135014319085289502) (lf 9076743951245441122378) (lf 122606218076311)) (node (lf 1564861) (lf 7896044219945569435678) (lf 1564861) (lf 1564861)) (node (lf 138003542139035) (lf 141297579278362) (lf 138003542139035) (lf 138003542139035)) (node (lf 9372081034555501134010) (lf 9076536752677232869390) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 95118293082253) (lf 3473689) (lf 7748542319452104507412) (lf 95118293082253)) (node (lf 90673421238059478307602444) (lf 9371765723749927010320) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1053962173398212802) (lf 9372062982216054931510) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1925349) (lf 1157560357318737988) (lf 1925349) (lf 1925349))) (node (node (lf 99516339658901) (lf 3490125) (lf 747687700915863588) (lf 99516339658901)) (node (lf 12148056213) (lf 9297933715856727310360) (lf 12148056213) (lf 12148056213)) (node (lf 14027432081) (lf 1157536164036034568) (lf 14027432081) (lf 14027432081)) (node (lf 8855504637150434525356) (lf 891787497708011528) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 120409073885339) (lf 3441023) (lf 909834881834975274) (lf 120409073885339)) (node (lf 4094124077) (lf 9150422815860589019164) (lf 4094124077) (lf 4094124077)) (node (lf 135804653068487) (lf 1157554856136638478) (lf 135804653068487) (lf 135804653068487)) (node (lf 9298262528114529304756) (lf 8707754992490189996044) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1319069) (lf 963886881576763476) (lf 1319069) (lf 1319069)) (node (lf 1614019) (lf 9371927861033094037534) (lf 1614019) (lf 1614019)) (node (lf 6241869909) (lf 90162772344865) (lf 6241869909) (lf 6241869909)) (node (lf 139105067245789) (lf 1098956382188945422) (lf 139105067245789) (lf 139105067245789))))) (node (node (node (node (lf 7231862348606289805445) (lf 17114783935) (lf 9002956941965119864846) (lf 7231862348606289805445)) (node (lf 1026919682631049348) (lf 9297843639466133225488) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8412634141899923931268) (lf 8043618180232095678508) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6376087639) (lf 91270269976614) (lf 6376087639) (lf 6376087639))) (node (node (lf 43433863667727) (lf 3309863) (lf 1098960780235456534) (lf 43433863667727)) (node (lf 105015105872015) (lf 8043744265628499492880) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306155323533) (lf 9298140910026889052236) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175112393) (lf 1157560357721391178) (lf 16175112393) (lf 16175112393))) (node (node (lf 1252047977422454807) (lf 3408225) (lf 9002902910864219226148) (lf 1252047977422454807)) (node (lf 12819292311) (lf 8855337958876459368472) (lf 12819292311) (lf 12819292311)) (node (lf 64327403610181) (lf 747686058225090572) (lf 64327403610181) (lf 64327403610181)) (node (lf 1657395039200706640) (lf 639588115719241740) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 121506572230805) (lf 878297595049787416) (lf 1126015363751493674) (lf 121506572230805)) (node (lf 4228341791) (lf 6420241643651337650206) (lf 4228341791) (lf 4228341791)) (node (lf 14564384969) (lf 909808493555621908) (lf 14564384969) (lf 14564384969)) (node (lf 1117028513516011702) (lf 9002677718788222386190) (lf 1117028513516011702) (lf 1117028513516011702)))) (node (node (node (lf 110512261243017) (lf 3482023) (lf 7453178241490100633620) (lf 110512261243017)) (node (lf 10920724719606218129416) (lf 6346391609265000529936) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 40136939708425) (lf 9298276000423524368428) (lf 40136939708425) (lf 40136939708425)) (node (lf 14966972575) (lf 108862456250410) (lf 14966972575) (lf 14966972575))) (node (node (lf 44531361898505) (lf 3506487) (lf 7453232287984164061210) (lf 44531361898505)) (node (lf 11879702697) (lf 9371648634557661675544) (lf 11879702697) (lf 11879702697)) (node (lf 14027448519) (lf 9372026973210245202010) (lf 14027448519) (lf 14027448519)) (node (lf 16846266603) (lf 7453115184498247565320) (lf 16846266603) (lf 16846266603))) (node (node (lf 84628054252200188107210772) (lf 3539313) (lf 1125991174495354918) (lf 84628054252200188107210772)) (node (lf 8120639529) (lf 7379409283991684235292) (lf 8120639529) (lf 8120639529)) (node (lf 134704738771093) (lf 1098966829160628236) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577880275) (lf 693631311247785996) (lf 16577880275) (lf 16577880275))) (node (node (lf 52228882915351) (lf 878294296917508126) (lf 8707773038774536716358) (lf 52228882915351)) (node (lf 17114325151) (lf 7379508364282998194206) (lf 17114325151) (lf 17114325151)) (node (lf 50033349713947) (lf 909809596758573078) (lf 50033349713947) (lf 50033349713947)) (node (lf 69827377979451) (lf 7453178238191565750286) (lf 69827377979451) (lf 69827377979451)))) (node (node (node (lf 1155085) (lf 3178773) (lf 909808493555695636) (lf 1155085)) (node (lf 12416524425) (lf 7379472327789397770256) (lf 12416524425) (lf 12416524425)) (node (lf 7969930299079227113608) (lf 9298113875234985246772) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 2105567) (lf 137447141097505) (lf 2105567) (lf 2105567))) (node (node (lf 7674638256168252850312) (lf 3342661) (lf 7748524308352129875994) (lf 7674638256168252850312)) (node (lf 16241868980) (lf 6862945483724127797272) (lf 16241868980) (lf 16241868980)) (node (lf 5436448841) (lf 1157506477221642248) (lf 5436448841) (lf 5436448841)) (node (lf 139104127639757) (lf 9076464691784659927048) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 2080612379) (lf 3187075) (lf 9002920926362240368678) (lf 2080612379)) (node (lf 67624193450011) (lf 8043564128240474112028) (lf 67624193450011) (lf 67624193450011)) (node (lf 103367511432038939215151126) (lf 141296773971982) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 134706483601589) (lf 891789696731267084) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 122608365592727) (lf 1080971124630487086) (lf 9224480033421971603530) (lf 122608365592727)) (node (lf 2105535) (lf 9297996769550045495326) (lf 2105535) (lf 2105535)) (node (lf 138003676356763) (lf 909815645750247450) (lf 138003676356763) (lf 138003676356763)) (node (lf 9372076526007534436538) (lf 7305658328797149446158) (lf 9372076526007534436538) (lf 9372076526007534436538)))) (node (node (node (lf 112710479093893) (lf 3391773) (lf 9003074038853966594068) (lf 112710479093893)) (node (lf 103915460010125) (lf 9297996761853464100880) (lf 103915460010125) (lf 103915460010125)) (node (lf 42336231399437) (lf 9298077849736501100602) (lf 42336231399437) (lf 42336231399437)) (node (lf 1925315) (lf 909835985037639750) (lf 1925315) (lf 1925315))) (node (node (lf 117110136316053) (lf 3195219) (lf 7748380198661611896868) (lf 117110136316053)) (node (lf 134702591025317) (lf 7822203197156533583896) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728595) (lf 1157559253780561928) (lf 1728595) (lf 1728595)) (node (lf 17114734827) (lf 1098953083654062088) (lf 17114734827) (lf 17114734827))) (node (node (lf 981886983952629915) (lf 878285499884830736) (lf 1107993268392067114) (lf 981886983952629915)) (node (lf 8389107765) (lf 7896107269240841109532) (lf 8389107765) (lf 8389107765)) (node (lf 9076798002144061571270) (lf 1157560353694859278) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69827109511255) (lf 8707773006888699510796) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 29140078370853) (lf 1080983770423492698) (lf 29140078370853) (lf 29140078370853)) (node (lf 1613893) (lf 9372080983420424912926) (lf 1613893) (lf 1613893)) (node (lf 8389369941) (lf 882795697723179044) (lf 8389369941) (lf 8389369941)) (node (lf 139104664527069) (lf 7453367389375915655182) (lf 139104664527069) (lf 139104664527069)))))) (node (node (node (node (node (lf 1589380) (lf 9445872510601273245884) (lf 7748524301755060109326) (lf 1589380)) (node (lf 99517413531813) (lf 5756068777307456864272) (lf 99517413531813) (lf 99517413531813)) (node (lf 178126521434181) (lf 8043618178033072422952) (lf 178126521434181) (lf 178126521434181)) (node (lf 14832853205) (lf 945846087204503585) (lf 14832853205) (lf 14832853205))) (node (node (lf 918828891648401540) (lf 3408159) (lf 747680004334469142) (lf 918828891648401540)) (node (lf 1062952877965025444) (lf 8043681215233716191248) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 100344237589254090412032012) (lf 9150566947541339553850) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1876165) (lf 1157559257941311558) (lf 1876165) (lf 1876165))) (node (node (lf 810733705035423876) (lf 3391829) (lf 891802890870800420) (lf 810733705035423876)) (node (lf 9002857885867424645268) (lf 9371765728147973521432) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 185823505596499) (lf 725157614727577612) (lf 185823505596499) (lf 185823505596499)) (node (lf 16174932143) (lf 7453376393276635529224) (lf 16174932143) (lf 16174932143))) (node (node (lf 33537051025429) (lf 878297594512916496) (lf 1098987168514752554) (lf 33537051025429)) (node (lf 12685107373) (lf 9371900838335818137628) (lf 12685107373) (lf 12685107373)) (node (lf 9076798001593970114710) (lf 1157509776561881108) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204444672243) (lf 9003074034455920082956) (lf 140204444672243) (lf 140204444672243)))) (node (node (node (lf 1188989885655154697) (lf 1056889) (lf 9076897040647423164430) (lf 1188989885655154697)) (node (lf 1324087980348211239) (lf 6641530507245635469328) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 5302198343) (lf 9298077842039919706156) (lf 5302198343) (lf 5302198343)) (node (lf 6376054815) (lf 891803990382395425) (lf 6376054815) (lf 6376054815))) (node (node (lf 113811198828687) (lf 3522857) (lf 7748542320551616135190) (lf 113811198828687)) (node (lf 1450033) (lf 5829873772398985314328) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898132676) (lf 9372081008709192351820) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16712081609) (lf 1157559258746617938) (lf 16712081609) (lf 16712081609))) (node (node (lf 118208171548823) (lf 3539297) (lf 9224317882944665042980) (lf 118208171548823)) (node (lf 105015642742935) (lf 9298077831044803428376) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311307530437) (lf 882782497342234636) (lf 119311307530437) (lf 119311307530437)) (node (lf 1974509) (lf 8707502790911056789516) (lf 1974509) (lf 1974509))) (node (node (lf 121506572181645) (lf 963877532842246168) (lf 7453376426261984362564) (lf 121506572181645)) (node (lf 8523341871) (lf 7895981169550786134046) (lf 8523341871) (lf 8523341871)) (node (lf 14564368537) (lf 1098959680723755028) (lf 14564368537) (lf 14564368537)) (node (lf 113643749955258445950812216) (lf 675618012249899022) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 900812294652559497) (lf 3211529) (lf 747678904822841364) (lf 900812294652559497)) (node (lf 97318121824393) (lf 7526983229984559317008) (lf 97318121824393) (lf 97318121824393)) (node (lf 119310502125765) (lf 9297996778346138517550) (lf 119310502125765) (lf 119310502125765)) (node (lf 778273) (lf 141300800765994) (lf 778273) (lf 778273))) (node (node (lf 82209907429036952849072140) (lf 3408193) (lf 882790193923702810) (lf 82209907429036952849072140)) (node (lf 16174686381) (lf 6862900447727854010392) (lf 16174686381) (lf 16174686381)) (node (lf 113813078204559) (lf 9372081032898448162936) (lf 113813078204559) (lf 113813078204559)) (node (lf 1941613) (lf 6124958618387998687240) (lf 1941613) (lf 1941613))) (node (node (lf 101715094462601) (lf 3309941) (lf 9002893904764476096550) (lf 101715094462601)) (node (lf 16711622839) (lf 8043492070646436053020) (lf 16711622839) (lf 16711622839)) (node (lf 8117540287063797563540) (lf 1157562552583929868) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2007157) (lf 7453223273088327909388) (lf 2007157) (lf 2007157))) (node (node (lf 52231030431767) (lf 900827138461597726) (lf 9002956972751445442630) (lf 52231030431767)) (node (lf 499769) (lf 8043600158137004769310) (lf 499769) (lf 499769)) (node (lf 104576584825608357357961242) (lf 1157560354231730198) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1702429936633724986) (lf 6125057700878335901710) (lf 1702429936633724986) (lf 1702429936633724986)))) (node (node (node (lf 24740957921293) (lf 3162391) (lf 1125981278890704916) (lf 24740957921293)) (node (lf 1342104577880981547) (lf 9150359758868735950864) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 120410416455883) (lf 9371846809433940754486) (lf 120410416455883) (lf 120410416455883)) (node (lf 1810593) (lf 1157536168062566468) (lf 1810593) (lf 1810593))) (node (node (lf 46732801155093) (lf 3457353) (lf 7748542322750639390746) (lf 46732801155093)) (node (lf 93091568025198314593222676) (lf 7527046284777389129752) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7583965201) (lf 747686057956655112) (lf 7583965201) (lf 7583965201)) (node (lf 132507057627309) (lf 747672307753074696) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 50031738724379) (lf 3416479) (lf 9076743931454231822374) (lf 50031738724379)) (node (lf 138001394393243) (lf 8043600157037493141532) (lf 138001394393243) (lf 138001394393243)) (node (lf 135804250415255) (lf 891801246435426318) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104664461493) (lf 1107962482066276364) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 8191210140627843072142) (lf 981891933633462330) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1515697) (lf 8043708244528061857822) (lf 1515697) (lf 1515697)) (node (lf 9224371956933029675210) (lf 1157554856941944858) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329366109) (lf 9076545759876487626766) (lf 68727329366109) (lf 68727329366109))))) (node (node (node (node (lf 13221568645) (lf 14093889002893577273406) (lf 9224263827654508593166) (lf 13221568645)) (node (lf 99517413499013) (lf 6420151563962208682000) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111478853765) (lf 7896161319033439420456) (lf 117111478853765) (lf 117111478853765)) (node (lf 14832804045) (lf 1157554857613033508) (lf 14832804045) (lf 14832804045))) (node (node (lf 1171471) (lf 3195173) (lf 7748380190965030502422) (lf 1171471)) (node (lf 8707709976289488437388) (lf 8043699229632225706000) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724082829) (lf 9372080998813587701818) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906676901) (lf 945866983227408458) (lf 15906676901) (lf 15906676901))) (node (node (lf 954862087519248516) (lf 3424599) (lf 1107975676205809700) (lf 954862087519248516)) (node (lf 11437512784544570728470) (lf 7822257240352062128152) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 1089988771796639938) (lf 725162012774154252) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 17114456239) (lf 9002920909869565952008) (lf 17114456239) (lf 17114456239))) (node (node (lf 85835946946058649289785356) (lf 963877532305375248) (lf 1062960569982205994) (lf 85835946946058649289785356)) (node (lf 12685058205) (lf 9298140883638609985564) (lf 12685058205) (lf 12685058205)) (node (lf 5973401625) (lf 747686058761961492) (lf 5973401625) (lf 5973401625)) (node (lf 140204444672183) (lf 6051198666989325418510) (lf 140204444672183) (lf 140204444672183)))) (node (node (node (lf 92918464454789) (lf 2105593) (lf 7305586274501646270484) (lf 92918464454789)) (node (lf 12215189671) (lf 7600761199080276983824) (lf 12215189671) (lf 12215189671)) (node (lf 963883583378350274) (lf 8043744281021662281772) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 14967070927) (lf 1157554857747251238) (lf 14967070927) (lf 14967070927))) (node (node (lf 927837191354318991) (lf 3457325) (lf 7305649328194964455450) (lf 927837191354318991)) (node (lf 3288703017) (lf 6862891440528599253016) (lf 3288703017) (lf 3288703017)) (node (lf 8707854107422429315212) (lf 9298122900026426048596) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136355549839560) (lf 1126029660020228204) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 117658348617879) (lf 3285391) (lf 882796790993469478) (lf 117658348617879)) (node (lf 9076653869361651826838) (lf 9372026936926361485336) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134705007206611) (lf 891801246301208588) (lf 134705007206611) (lf 134705007206611)) (node (lf 16175177905) (lf 666609713483513868) (lf 16175177905) (lf 16175177905))) (node (node (lf 8117288054694580748428) (lf 878304192388087836) (lf 9076689904751377694788) (lf 8117288054694580748428)) (node (lf 12819325087) (lf 6862972508620426952734) (lf 12819325087) (lf 12819325087)) (node (lf 1794139) (lf 738678859641421846) (lf 1794139) (lf 1794139)) (node (lf 16712130777) (lf 9002686725987477143566) (lf 16712130777) (lf 16712130777)))) (node (node (node (lf 614413) (lf 3162383) (lf 7748380189865518874644) (lf 614413)) (node (lf 11342766217) (lf 8855148803294062952464) (lf 11342766217) (lf 11342766217)) (node (lf 14564270279) (lf 9371765743541136310324) (lf 14564270279) (lf 14564270279)) (node (lf 729169) (lf 129753177489450) (lf 729169) (lf 729169))) (node (node (lf 97316511015053) (lf 3522881) (lf 1062934181702877210) (lf 97316511015053)) (node (lf 8855234388183685070992) (lf 7822131139562495524888) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 122609439662223) (lf 141303619682337) (lf 122609439662223) (lf 122609439662223)) (node (lf 68726792233005) (lf 8707502788712033533960) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 119309428007049) (lf 3408249) (lf 7748524314949199642662) (lf 119309428007049)) (node (lf 12416524441) (lf 9371657643955939688476) (lf 12416524441) (lf 12416524441)) (node (lf 9003002018649834291348) (lf 1157507577135939598) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 68727329169461) (lf 7453232280287582666764) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 86441664369572614550765582) (lf 963877533244899358) (lf 9076897071433748742214) (lf 86441664369572614550765582)) (node (lf 466977) (lf 7527109338470707314718) (lf 466977) (lf 466977)) (node (lf 121510733439131) (lf 1157515274522755098) (lf 121510733439131) (lf 121510733439131)) (node (lf 140204578791611) (lf 7748371179367729233934) (lf 140204578791611) (lf 140204578791611)))) (node (node (node (lf 86321394720901) (lf 3375385) (lf 7748524305053594992660) (lf 86321394720901)) (node (lf 59926403964941) (lf 7379508356586416799760) (lf 59926403964941) (lf 59926403964941)) (node (lf 981897982156300482) (lf 9371909859828724056118) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 2105553) (lf 1157554859760517188) (lf 2105553) (lf 2105553))) (node (node (lf 1243039680132481045) (lf 3293515) (lf 9003074042152501477402) (lf 1243039680132481045)) (node (lf 12685058213) (lf 8043555118842196099096) (lf 12685058213) (lf 12685058213)) (node (lf 14027448465) (lf 882794046778015752) (lf 14027448465) (lf 14027448465)) (node (lf 139104127393965) (lf 9002758780282980319240) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 6107389979) (lf 3539325) (lf 9224471006431507546150) (lf 6107389979)) (node (lf 16845856923) (lf 7896044218846057807900) (lf 16845856923) (lf 16845856923)) (node (lf 135804116164807) (lf 945844441963970574) (lf 135804116164807) (lf 135804116164807)) (node (lf 9298276040563618513076) (lf 8707745985290935238668) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 270361) (lf 1144026468625399884) (lf 270361) (lf 270361)) (node (lf 2105521) (lf 8855419026968287068190) (lf 2105521) (lf 2105521)) (node (lf 9224362949183415074970) (lf 1125988427864424474) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 114852675792889672121417788) (lf 909805195020812302) (lf 114852675792889672121417788) (lf 114852675792889672121417788))))) (node (node (node (node (lf 11074183301) (lf 17114816703) (lf 9076707889463073259534) (lf 11074183301)) (node (lf 1026919682631073957) (lf 7822104113566684741648) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 125908377182341) (lf 7822230229749414133804) (lf 125908377182341) (lf 125908377182341)) (node (lf 14832738461) (lf 1125990077601628196) (lf 14832738461) (lf 14832738461))) (node (node (lf 43432789811215) (lf 3326245) (lf 891795194289405974) (lf 43432789811215)) (node (lf 97318524477583) (lf 7822347307946563190800) (lf 97318524477583) (lf 97318524477583)) (node (lf 130305886871693) (lf 9372081006510169096264) (lf 130305886871693) (lf 130305886871693)) (node (lf 974919) (lf 1157554860163170378) (lf 974919) (lf 974919))) (node (node (lf 47832447000599) (lf 3539291) (lf 7453376408669798318116) (lf 47832447000599)) (node (lf 101717107859607) (lf 7822320290746845429784) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327135158341) (lf 738667307118895116) (lf 64327135158341) (lf 64327135158341)) (node (lf 139654084542638) (lf 9076897037348888281096) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 85837127663781805736230924) (lf 878288798956634136) (lf 1062964968028782634) (lf 85837127663781805736230924)) (node (lf 16980091037) (lf 6862945487022662680606) (lf 16980091037) (lf 16980091037)) (node (lf 5973286937) (lf 141297176625172) (lf 5973286937) (lf 5973286937)) (node (lf 140204310192311) (lf 7453151216593801478158) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 92919001391241) (lf 3350935) (lf 6125012668180596998164) (lf 92919001391241)) (node (lf 31338833158153) (lf 9297861653864642740240) (lf 31338833158153) (lf 31338833158153)) (node (lf 1646665) (lf 9298140892434703007788) (lf 1646665) (lf 1646665)) (node (lf 17114587351) (lf 107762944606250) (lf 17114587351) (lf 17114587351))) (node (node (lf 26939175854093) (lf 3391797) (lf 747682203357724698) (lf 26939175854093)) (node (lf 7583703081) (lf 8043483061248158040088) (lf 7583703081) (lf 7583703081)) (node (lf 12322848423588720590862) (lf 9372026971011221946454) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 136355549610152) (lf 6124949611188743929864) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 1253401) (lf 3457393) (lf 1062940778772643878) (lf 1253401)) (node (lf 3825639449) (lf 6420178592157042720796) (lf 3825639449) (lf 3825639449)) (node (lf 134704470319253) (lf 1157540562351046668) (lf 134704470319253) (lf 134704470319253)) (node (lf 16443662547) (lf 7453160222693544607756) (lf 16443662547) (lf 16443662547))) (node (node (lf 1302559) (lf 981891931620196380) (lf 9076707919149887209540) (lf 1302559)) (node (lf 17114325175) (lf 8043564129339985739806) (lf 17114325175) (lf 17114325175)) (node (lf 52232909840411) (lf 141297310842902) (lf 52232909840411) (lf 52232909840411)) (node (lf 9445854497302812229816) (lf 6125012664882062114830) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 352283) (lf 3457297) (lf 9224119715764967358484) (lf 352283)) (node (lf 12416524453) (lf 7822176171160722800656) (lf 12416524453) (lf 12416524453)) (node (lf 13490495625) (lf 7822347327737772490804) (lf 13490495625) (lf 13490495625)) (node (lf 1827037) (lf 141303619682346) (lf 1827037) (lf 1827037))) (node (node (lf 97316510998665) (lf 3227973) (lf 7305793443383040573466) (lf 97316510998665)) (node (lf 12483739828) (lf 9150296712871999160344) (lf 12483739828) (lf 12483739828)) (node (lf 5436465225) (lf 725157614459142152) (lf 5436465225) (lf 5436465225)) (node (lf 1639378441399271468) (lf 6124985639985762959368) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 7969822190145161576584) (lf 3506553) (lf 9224263840848648126502) (lf 7969822190145161576584)) (node (lf 67624059232283) (lf 9371720694350722990108) (lf 67624059232283) (lf 67624059232283)) (node (lf 65426781003799) (lf 747686058359308302) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104933028083) (lf 9076545758776975998988) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 105014032031887) (lf 1080971124227833896) (lf 9003074068540780544074) (lf 105014032031887)) (node (lf 1564857) (lf 8043618172535514284062) (lf 1564857) (lf 1564857)) (node (lf 122610245066955) (lf 882794047985975322) (lf 122610245066955) (lf 122610245066955)) (node (lf 9372081034555501002938) (lf 9224110705267177717774) (lf 9372081034555501002938) (lf 9372081034555501002938)))) (node (node (node (lf 112710479126669) (lf 3490073) (lf 8707773011286746021908) (lf 112710479126669)) (node (lf 97318390243469) (lf 7379535378184181071888) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 9372080996614564446262) (lf 1679437) (lf 1679437)) (node (lf 1990885) (lf 1157562556342026308) (lf 1990885) (lf 1990885))) (node (node (lf 117108525703317) (lf 3539277) (lf 7231871364596804927524) (lf 117108525703317)) (node (lf 16443154597) (lf 6862972505321892069400) (lf 16443154597) (lf 16443154597)) (node (lf 16174948553) (lf 945844441561317384) (lf 16174948553) (lf 16174948553)) (node (lf 9298240007368015970476) (lf 909801896485928968) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 120409073901723) (lf 3473791) (lf 945863679390810154) (lf 120409073901723)) (node (lf 4094124061) (lf 9297996768450533867548) (lf 4094124061) (lf 4094124061)) (node (lf 122609976533143) (lf 1098966829294845966) (lf 122609976533143) (lf 122609976533143)) (node (lf 9298276040562678857908) (lf 9002902897670079692812) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1319065) (lf 981901280086278228) (lf 1319065) (lf 1319065)) (node (lf 1630403) (lf 9298239963929923944478) (lf 1630403) (lf 1630403)) (node (lf 6241869901) (lf 90170758348836) (lf 6241869901) (lf 6241869901)) (node (lf 139105067245757) (lf 1107963581577904142) (lf 139105067245757) (lf 139105067245757))))) (node (node (node (node (lf 1122313) (lf 9445881521099733975230) (lf 9076743918260092289038) (lf 1122313)) (node (lf 1368103) (lf 9371630615761105649680) (lf 1368103) (lf 1368103)) (node (lf 8412670170696942895236) (lf 9371783753541599313964) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6376087631) (lf 141298384584742) (lf 6376087631) (lf 6376087631))) (node (node (lf 9961593105864873607183) (lf 3408169) (lf 1107967979624415254) (lf 9961593105864873607183)) (node (lf 12819226791) (lf 9298140877041540218896) (lf 12819226791) (lf 12819226791)) (node (lf 130306960629957) (lf 9298239989218691383372) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175112361) (lf 1157562556744679498) (lf 16175112361) (lf 16175112361))) (node (node (lf 10256777044239291973655) (lf 3440993) (lf 9076689887159191650340) (lf 10256777044239291973655)) (node (lf 16577454263) (lf 9298059816646293913624) (lf 16577454263) (lf 16577454263)) (node (lf 64327672045589) (lf 1157516373094875148) (lf 64327672045589) (lf 64327672045589)) (node (lf 1657395039200706608) (lf 7231763265011608305676) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 103914386186381) (lf 878300893584719896) (lf 1099008059235991594) (lf 103914386186381)) (node (lf 8523341883) (lf 6862963501421172195358) (lf 8523341883) (lf 8523341883)) (node (lf 16711885015) (lf 909815645347594260) (lf 16711885015) (lf 16711885015)) (node (lf 1144050661371592886) (lf 9076464695083194810382) (lf 1144050661371592886) (lf 1144050661371592886)))) (node (node (node (lf 756688309946753156) (lf 3514795) (lf 6125057704176870785044) (lf 756688309946753156)) (node (lf 97318121824421) (lf 6420178585559972954128) (lf 97318121824421) (lf 97318121824421)) (node (lf 12101460473106039095364) (lf 9372062976718496792620) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 17114587295) (lf 141300532297770) (lf 17114587295) (lf 17114587295))) (node (node (lf 44531361882121) (lf 3359035) (lf 7748380193164053757978) (lf 44531361882121)) (node (lf 11879702673) (lf 6198817661073102192664) (lf 11879702673) (lf 11879702673)) (node (lf 114912858267791) (lf 9298276025712291807322) (lf 114912858267791) (lf 114912858267791)) (node (lf 15906726091) (lf 7748263089678137262088) (lf 15906726091) (lf 15906726091))) (node (node (lf 84628054252200188107210760) (lf 3178869) (lf 7305793449980110340134) (lf 84628054252200188107210760)) (node (lf 8120639513) (lf 7526983236581629083676) (lf 8120639513) (lf 8120639513)) (node (lf 134705007206597) (lf 1157559254048997388) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023667) (lf 7305604284502109274124) (lf 2023667) (lf 2023667))) (node (node (lf 34636696870927) (lf 878296495940796446) (lf 9002920943954426413126) (lf 34636696870927)) (node (lf 516157) (lf 8043591150937750011934) (lf 516157) (lf 516157)) (node (lf 67626072694811) (lf 1062938032812687382) (lf 67626072694811) (lf 67626072694811)) (node (lf 68727731871803) (lf 7748326143371455447054) (lf 68727731871803) (lf 68727731871803)))) (node (node (node (lf 1946296333) (lf 3195157) (lf 945837291111530516) (lf 1946296333)) (node (lf 6789194545579406164104) (lf 7527046280379342618640) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1663051) (lf 9298140896832749518900) (lf 1663051) (lf 1663051)) (node (lf 1826977) (lf 141304022384682) (lf 1826977) (lf 1826977))) (node (node (lf 7674638256168252833928) (lf 3162439) (lf 8707755000186771390490) (lf 7674638256168252833928)) (node (lf 16241868982) (lf 7379454317788934766616) (lf 16241868982) (lf 16241868982)) (node (lf 7583965261) (lf 725162012505718792) (lf 7583965261) (lf 7583965261)) (node (lf 130307900154029) (lf 675614713715015688) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 32437673631771) (lf 3219847) (lf 9076707902657212792870) (lf 32437673631771)) (node (lf 67623924883483) (lf 6862999529118679597084) (lf 67623924883483) (lf 67623924883483)) (node (lf 119311441748167) (lf 882783596853862414) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104933028053) (lf 909804095509184524) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7010483411371519295630) (lf 954870335466537012) (lf 9003074072938827055186) (lf 7010483411371519295630)) (node (lf 1548473) (lf 9371783745845017919518) (lf 1548473) (lf 1548473)) (node (lf 138003407855819) (lf 1157536165243994138) (lf 138003407855819) (lf 138003407855819)) (node (lf 2072701) (lf 7453232281387094294542) (lf 2072701) (lf 2072701)))) (node (node (node (lf 112711552835717) (lf 3440925) (lf 693636808805924886) (lf 112711552835717)) (node (lf 130304812884133) (lf 9371783738148436525072) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928551710733) (lf 8043708259921224646714) (lf 59928551710733) (lf 59928551710733)) (node (lf 1990851) (lf 1157536168196784198) (lf 1990851) (lf 1990851))) (node (node (lf 99516339626117) (lf 3227987) (lf 9002758795676143108132) (lf 99516339626117)) (node (lf 134702591025301) (lf 6862999526919656341528) (lf 134702591025301) (lf 134702591025301)) (node (lf 50033618231379) (lf 1107974028146950152) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175161551) (lf 1107960283043020808) (lf 16175161551) (lf 16175161551))) (node (node (lf 119859250954395) (lf 878287698908119056) (lf 1126007667169984554) (lf 119859250954395)) (node (lf 4094009373) (lf 8043681221830785957916) (lf 4094009373) (lf 4094009373)) (node (lf 8191327264458147414166) (lf 1157562552718147598) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147479) (lf 9002920912068589207564) (lf 8121147479) (lf 8121147479))) (node (node (lf 1315079681447624741) (lf 1117012567442522202) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 46734412161093) (lf 7379508369780556333096) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241820701) (lf 891802890870751265) (lf 6241820701) (lf 6241820701)) (node (lf 9445872513900345131228) (lf 8707745986390446866446) (lf 9445872513900345131228) (lf 9445872513900345131228)))))) (node (node (node (node (node (lf 9463472261) (lf 2089087) (lf 8707754993589701623822) (lf 9463472261)) (node (lf 95119098552453) (lf 5829855753602429288464) (lf 95119098552453) (lf 95119098552453)) (node (lf 178126521466949) (lf 7822320299542938452008) (lf 178126521466949) (lf 178126521466949)) (node (lf 14832853197) (lf 945846092506480676) (lf 14832853197) (lf 14832853197))) (node (node (lf 918828892453732493) (lf 3440927) (lf 7231871356900223533078) (lf 918828892453732493)) (node (lf 1062946280693858444) (lf 9150485859658302554128) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 100344827939109294114947084) (lf 9298140900131284402234) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1876133) (lf 1157560357452955718) (lf 1876133) (lf 1876133))) (node (node (lf 954848893111279748) (lf 3424597) (lf 909817289648717860) (lf 954848893111279748)) (node (lf 1499191) (lf 7379535382582227583000) (lf 1499191) (lf 1499191)) (node (lf 120410953392339) (lf 1157503178955145228) (lf 120410953392339) (lf 120410953392339)) (node (lf 17114685647) (lf 9076689871766028861448) (lf 17114685647) (lf 17114685647))) (node (node (lf 51129237069845) (lf 878300893047848976) (lf 1107994367903711274) (lf 51129237069845)) (node (lf 12685107357) (lf 8043744272225569259548) (lf 12685107357) (lf 12685107357)) (node (lf 1777753) (lf 738671705165406228) (lf 1777753) (lf 1777753)) (node (lf 136905775538391) (lf 9076861010750892507148) (lf 136905775538391) (lf 136905775538391)))) (node (node (node (lf 1188989886728896521) (lf 1056881) (lf 9224470993237368012814) (lf 1188989886728896521)) (node (lf 100617059377319) (lf 6862891436130552741904) (lf 100617059377319) (lf 100617059377319)) (node (lf 5839069255) (lf 9371864818334892130348) (lf 5839069255) (lf 5839069255)) (node (lf 6375989279) (lf 909818394999078950) (lf 6375989279) (lf 6375989279))) (node (node (lf 95668115996815) (lf 3162411) (lf 9076707893861119770646) (lf 95668115996815)) (node (lf 3288719405) (lf 6198808653873847435288) (lf 3288719405) (lf 3288719405)) (node (lf 8117504253868195217548) (lf 9372026966613175435342) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16712081577) (lf 1126015363751493665) (lf 16712081577) (lf 16712081577))) (node (node (lf 118209782161559) (lf 3195245) (lf 9076861023945032040484) (lf 118209782161559)) (node (lf 135802505322663) (lf 9371864807339775852568) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704738771155) (lf 882794047046451212) (lf 134704738771155) (lf 134704738771155)) (node (lf 16175177905) (lf 9002650696090946486284) (lf 16175177905) (lf 16175177905))) (node (node (lf 121508719730837) (lf 981891931351760920) (lf 7748524331441874059332) (lf 121508719730837)) (node (lf 8523341855) (lf 8043555122140730982430) (lf 8523341855) (lf 8523341855)) (node (lf 16711885001) (lf 1157559254585868308) (lf 16711885001) (lf 16711885001)) (node (lf 13872528070710259286072) (lf 7305586271203111387150) (lf 13872528070710259286072) (lf 13872528070710259286072)))) (node (node (node (lf 122893) (lf 3260681) (lf 7231871355800711905300) (lf 122893)) (node (lf 11879653543) (lf 7822131135164449013776) (lf 11879653543) (lf 11879653543)) (node (lf 13490512069) (lf 9371783754641110941742) (lf 13490512069) (lf 13490512069)) (node (lf 761945) (lf 115454224187425) (lf 761945) (lf 761945))) (node (node (lf 82209907429036952849072136) (lf 3440961) (lf 891797393312661530) (lf 82209907429036952849072136)) (node (lf 11879653521) (lf 7379409281792660979736) (lf 11879653521) (lf 11879653521)) (node (lf 14966972619) (lf 141296371245064) (lf 14966972619) (lf 14966972619)) (node (lf 68727060930637) (lf 639585916695986184) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 119307280507017) (lf 3342709) (lf 9076680881059448520742) (lf 119307280507017)) (node (lf 12416622761) (lf 8855148809891132719132) (lf 12416622761) (lf 12416622761)) (node (lf 9003002018649834406036) (lf 725160913396727822) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 68727597867093) (lf 747674506776330252) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 86440483642843358226989070) (lf 918841536971112478) (lf 9076743949046417866822) (lf 86440483642843358226989070)) (node (lf 499761) (lf 9297978755151535980574) (lf 499761) (lf 499761)) (node (lf 104576584825608357357895706) (lf 1125988427595989014) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140204713140467) (lf 738668407033200654) (lf 140204713140467) (lf 140204713140467)))) (node (node (node (lf 42333143965709) (lf 3211543) (lf 7305793440084505690132) (lf 42333143965709)) (node (lf 1417261) (lf 9297933711458680799248) (lf 1417261) (lf 1417261)) (node (lf 129206509478091) (lf 9371864823832450269238) (lf 129206509478091) (lf 129206509478091)) (node (lf 1777873) (lf 945863679390810145) (lf 1777873) (lf 1777873))) (node (node (lf 46732801187861) (lf 3490121) (lf 8707773014585280905242) (lf 46732801187861)) (node (lf 12416622757) (lf 7600833261072361553944) (lf 12416622757) (lf 12416622757)) (node (lf 14027448525) (lf 74769609531400) (lf 14027448525) (lf 14027448525)) (node (lf 139104127590605) (lf 7231871349203642138632) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3959676955) (lf 3441021) (lf 9224317884044176670758) (lf 3959676955)) (node (lf 12819325083) (lf 9371765730346996776988) (lf 12819325083) (lf 12819325083)) (node (lf 122609976631495) (lf 1157533965415399438) (lf 122609976631495) (lf 122609976631495)) (node (lf 139104664330421) (lf 1125976880844193804) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1318945) (lf 954873085252239432) (lf 1318945) (lf 1318945)) (node (lf 1515681) (lf 9298086841542593069086) (lf 1515681) (lf 1515681)) (node (lf 8191345281055680184474) (lf 1098966830100152346) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672658419804) (lf 9224119712466432475150) (lf 114852675792889672658419804) (lf 114852675792889672658419804))))) (node (node (node (node (lf 10000375941) (lf 14093889002893308837950) (lf 7748542316153569624078) (lf 10000375941)) (node (lf 125906229502117) (lf 6641512492847125954576) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377247941) (lf 9372026945722454507560) (lf 125908377247941) (lf 125908377247941)) (node (lf 16980353237) (lf 1098968476816801825) (lf 16980353237) (lf 16980353237))) (node (node (lf 2080514063) (lf 3227941) (lf 9076545764274534137878) (lf 2080514063)) (node (lf 1433647) (lf 8855355968876922372112) (lf 1433647) (lf 1433647)) (node (lf 130305886871749) (lf 8855355999663247949896) (lf 130305886871749) (lf 130305886871749)) (node (lf 16443547845) (lf 1157540566511796298) (lf 16443547845) (lf 16443547845))) (node (node (lf 1237015) (lf 3539287) (lf 7305793448880598712356) (lf 1237015)) (node (lf 12416639143) (lf 7896044216647034552344) (lf 12416639143) (lf 12416639143)) (node (lf 1089990970819895490) (lf 1157507577001721868) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 139654084772046) (lf 9076707886164538376200) (lf 139654084772046) (lf 139654084772046))) (node (node (lf 85837127537679366701088780) (lf 981891930814890000) (lf 1098989367538040874) (lf 85837127537679366701088780)) (node (lf 16980091061) (lf 9371927859933582409756) (lf 16980091061) (lf 16980091061)) (node (lf 8120901717) (lf 1157516373631746068) (lf 8120901717) (lf 8120901717)) (node (lf 136905775308983) (lf 6124985643284297842702) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 110510650499205) (lf 2105585) (lf 7453160227091591118868) (lf 110510650499205)) (node (lf 12215238823) (lf 7822122127965194256400) (lf 12215238823) (lf 12215238823)) (node (lf 113263121064130) (lf 8855401020266358947884) (lf 113263121064130) (lf 113263121064130)) (node (lf 17114587355) (lf 1157559255793827878) (lf 17114587355) (lf 17114587355))) (node (node (lf 113261375897743) (lf 3506477) (lf 7453223280784909303834) (lf 113261375897743)) (node (lf 3288702993) (lf 7379400274593406222360) (lf 3288702993) (lf 3288702993)) (node (lf 8707854109071898083468) (lf 9298140914424935563348) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136355549839528) (lf 1157562559026380908) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 117659959230615) (lf 3375473) (lf 891803990382428198) (lf 117659959230615)) (node (lf 3825655849) (lf 9372080980121890029592) (lf 3825655849) (lf 3825655849)) (node (lf 121510330785941) (lf 909815644810723340) (lf 121510330785941) (lf 121510330785941)) (node (lf 16174948529) (lf 7305577262904345001996) (lf 16174948529) (lf 16174948529))) (node (node (lf 8117414157133615939732) (lf 900827138327379996) (lf 9224263857341322543172) (lf 8117414157133615939732)) (node (lf 17114325179) (lf 7379481342685233922078) (lf 17114325179) (lf 17114325179)) (node (lf 67626206978131) (lf 1157515274254319638) (lf 67626206978131) (lf 67626206978131)) (node (lf 136905775325369) (lf 9076473702282449567758) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 221199) (lf 3375377) (lf 8707610881700160389140) (lf 221199)) (node (lf 97318121808009) (lf 9297870661063897497616) (lf 97318121808009) (lf 97318121808009)) (node (lf 119310502125705) (lf 8043618184630142189620) (lf 119310502125705) (lf 119310502125705)) (node (lf 729121) (lf 141303082745898) (lf 729121) (lf 729121))) (node (node (lf 114908697059469) (lf 3547567) (lf 1098962979258712090) (lf 114908697059469)) (node (lf 12550856885) (lf 7895918115857467949080) (lf 12550856885) (lf 12550856885)) (node (lf 13893165199) (lf 137449759055994) (lf 13893165199) (lf 13893165199)) (node (lf 1639378441600868428) (lf 9002650693891923230728) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 6789122479188201341064) (lf 3424633) (lf 8707755006783841157158) (lf 6789122479188201341064)) (node (lf 16711622825) (lf 7379454319987958022172) (lf 16711622825) (lf 16711622825)) (node (lf 1761367) (lf 725164211931660302) (lf 1761367) (lf 1761367)) (node (lf 1675407239156768852) (lf 7748380185467472363532) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 87421577519247) (lf 981891931754414110) (lf 9224480031222948347974) (lf 87421577519247)) (node (lf 401441) (lf 7600896314765679738910) (lf 401441) (lf 401441)) (node (lf 138003542139083) (lf 84665214181402) (lf 138003542139083) (lf 138003542139083)) (node (lf 140204578660539) (lf 8707601871202370748430) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 95117487743109) (lf 3408153) (lf 9002902902068126203924) (lf 95117487743109)) (node (lf 59926403915789) (lf 7822230214356251344912) (lf 59926403915789) (lf 59926403915789)) (node (lf 1053955576194228418) (lf 9371927874227233570870) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1712289) (lf 1098986069003108385) (lf 1712289) (lf 1712289))) (node (node (lf 1243039680132513813) (lf 3391821) (lf 9224434971037418749978) (lf 1243039680132513813)) (node (lf 12685058197) (lf 8855211858086892765208) (lf 12685058197) (lf 12685058197)) (node (lf 14027432137) (lf 1157532865501102088) (lf 14027432137) (lf 14027432137)) (node (lf 9298240007368016167116) (lf 9224119709167897591816) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 102815008792731) (lf 3359103) (lf 9224480013630762303526) (lf 102815008792731)) (node (lf 1126004373065261210) (lf 8043618171436002656284) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 118211661586583) (lf 1157540562485264398) (lf 118211661586583) (lf 118211661586583)) (node (lf 9298276040563618382004) (lf 7453376395475658784780) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 270353) (lf 963883583041880142) (lf 270353) (lf 270353)) (node (lf 2105505) (lf 9150566932148176764958) (lf 2105505) (lf 2105505)) (node (lf 9224371956382669815962) (lf 1157562553523453978) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792886373586534460) (lf 945833992576647182) (lf 114852675792886373586534460) (lf 114852675792886373586534460))))) (node (node (node (node (lf 13221666949) (lf 140204578693311) (lf 9224281842053018107918) (lf 13221666949)) (node (lf 1026915284316102788) (lf 7895891089861657165840) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 8412670172896167502018) (lf 9371765739143089799212) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16980353181) (lf 1157562554194542628) (lf 16980353181) (lf 16980353181))) (node (node (lf 43433863553039) (lf 3162407) (lf 909809593067323414) (lf 43433863553039)) (node (lf 11879702695) (lf 7896161305839299887120) (lf 11879702695) (lf 11879702695)) (node (lf 130306155323589) (lf 9371900864724097204300) (lf 130306155323589) (lf 130306155323589)) (node (lf 974887) (lf 1098989367538040865) (lf 974887) (lf 974887))) (node (node (lf 47832447049751) (lf 3318163) (lf 7748524313849688014884) (lf 47832447049751)) (node (lf 135802102669479) (lf 7896107267041817853976) (lf 135802102669479) (lf 135802102669479)) (node (lf 46734814781461) (lf 738678858970333196) (lf 46734814781461) (lf 46734814781461)) (node (lf 139653681889454) (lf 5534662810227242549260) (lf 139653681889454) (lf 139653681889454))) (node (node (lf 86322065875085) (lf 878294296514854936) (lf 1098993765584617514) (lf 86322065875085)) (node (lf 4228341815) (lf 7379454321087469649950) (lf 4228341815) (lf 4228341815)) (node (lf 8120901657) (lf 882786895388745748) (lf 8120901657) (lf 8120901657)) (node (lf 1144050661371822294) (lf 7748299121773691174926) (lf 1144050661371822294) (lf 1144050661371822294)))) (node (node (node (lf 110511187435657) (lf 3416479) (lf 693635709294297108) (lf 110511187435657)) (node (lf 89462576903014139050622984) (lf 9371648630159615164432) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 44535120453701) (lf 9371927868729675431980) (lf 44535120453701) (lf 44535120453701)) (node (lf 14967038111) (lf 141300398063658) (lf 14967038111) (lf 14967038111))) (node (node (lf 44531361898509) (lf 3424565) (lf 7231871359099246788634) (lf 44531361898509)) (node (lf 7583703057) (lf 8855139800492854706200) (lf 7583703057) (lf 7583703057)) (node (lf 114912858300615) (lf 9372081014206750490710) (lf 114912858300615) (lf 114912858300615)) (node (lf 1117024664285675688) (lf 630578717441228808) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 13745439023113) (lf 3482023) (lf 1098969576328478758) (lf 13745439023113)) (node (lf 8120639541) (lf 6641539521041959993372) (lf 8120639541) (lf 8120639541)) (node (lf 134704738771141) (lf 1062926485121409036) (lf 134704738771141) (lf 134704738771141)) (node (lf 2007283) (lf 8707538819708075819020) (lf 2007283) (lf 2007283))) (node (node (lf 17044242358287) (lf 1135014318951071772) (lf 9003074065242245660740) (lf 17044242358287)) (node (lf 12819226783) (lf 9297942726354516951070) (lf 12819226783) (lf 12819226783)) (node (lf 67626341195803) (lf 882794047717539862) (lf 67626341195803) (lf 67626341195803)) (node (lf 2056315) (lf 693632410759413774) (lf 2056315) (lf 2056315)))) (node (node (node (lf 614427) (lf 3490065) (lf 882786895388819476) (lf 614427)) (node (lf 11342749833) (lf 6641602564839673528336) (lf 11342749833) (lf 11342749833)) (node (lf 14027399305) (lf 7896161325630509187124) (lf 14027399305) (lf 14027399305)) (node (lf 1827033) (lf 135247849406497) (lf 1827033) (lf 1827033))) (node (node (lf 114908697043081) (lf 3260741) (lf 7453367395972985421850) (lf 114908697043081)) (node (lf 133053390700724) (lf 9297870665461944008728) (lf 133053390700724) (lf 133053390700724)) (node (lf 7583965263) (lf 1157503178686709768) (lf 7583965263) (lf 7583965263)) (node (lf 132507057873101) (lf 666607514460258312) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7969822190145161560200) (lf 3539321) (lf 7748542329347709157414) (lf 7969822190145161560200)) (node (lf 34638576050203) (lf 6715398554930970476572) (lf 34638576050203) (lf 34638576050203)) (node (lf 65427317907479) (lf 78068144414734) (lf 65427317907479) (lf 65427317907479)) (node (lf 139104664576213) (lf 9224119711366920847372) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 122606218076303) (lf 963877534318641198) (lf 9076861044835752968266) (lf 122606218076303)) (node (lf 1564849) (lf 8855274911780210950174) (lf 1564849) (lf 1564849)) (node (lf 138003676356819) (lf 891797393312587802) (lf 138003676356819) (lf 138003676356819)) (node (lf 9372081034554964132026) (lf 747675606287958030) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 112711552868493) (lf 3522841) (lf 9002920916466635718676) (lf 112711552868493)) (node (lf 130304007577765) (lf 7527109330774125920272) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388921925) (lf 8043681238323460374586) (lf 44535388921925) (lf 44535388921925)) (node (lf 1876163) (lf 909835981346619425) (lf 1876163) (lf 1876163))) (node (node (lf 99516071190661) (lf 3539279) (lf 7305658340891777351716) (lf 99516071190661)) (node (lf 16443154581) (lf 7379481339386699038744) (lf 16443154581) (lf 16443154581)) (node (lf 14027399313) (lf 1157540562082611208) (lf 14027399313) (lf 14027399313)) (node (lf 9298226494919463764140) (lf 945830694041763848) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 102265185861787) (lf 3506559) (lf 1062957271447273514) (lf 102265185861787)) (node (lf 8389107771) (lf 9371783744745506291740) (lf 8389107771) (lf 8389107771)) (node (lf 135804653068439) (lf 1157559254183215118) (lf 135804653068439) (lf 135804653068439)) (node (lf 2023543) (lf 9076689873965052117004) (lf 2023543) (lf 2023543))) (node (node (lf 1319057) (lf 1135023667417153620) (lf 1319057) (lf 1319057)) (node (lf 1663171) (lf 9372026940224896368670) (lf 1663171) (lf 1663171)) (node (lf 8389369947) (lf 141298250367012) (lf 8389369947) (lf 8389369947)) (node (lf 139105067180253) (lf 1125977980355821582) (lf 139105067180253) (lf 139105067180253))))) (node (node (node (node (lf 22541666230281) (lf 2105473) (lf 9224317870850037137422) (lf 22541666230281)) (node (lf 30239724216359) (lf 5829873768000938803216) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412670172895966150788) (lf 7822338316140471222316) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8523604059) (lf 882796790993436705) (lf 8523604059) (lf 8523604059))) (node (node (lf 96217938927759) (lf 3424553) (lf 7453367393773962166294) (lf 96217938927759)) (node (lf 11745419407) (lf 9371927853336512643088) (lf 11745419407) (lf 11745419407)) (node (lf 121509793800333) (lf 9372026965513663807564) (lf 121509793800333) (lf 121509793800333)) (node (lf 16711983305) (lf 1062964968028782625) (lf 16711983305) (lf 16711983305))) (node (node (lf 1252047979033067543) (lf 3473761) (lf 7748542328248197529636) (lf 1252047979033067543)) (node (lf 12282290327) (lf 9371846792941266337816) (lf 12282290327) (lf 12282290327)) (node (lf 64327135043605) (lf 76968632786956) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577380161132188794928) (lf 7305550241306580729868) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 121506572230797) (lf 878304192119652376) (lf 1108015258624950314) (lf 121506572230797)) (node (lf 4228309039) (lf 7379472335485979164702) (lf 4228309039) (lf 4228309039)) (node (lf 14564384921) (lf 945837291111456788) (lf 14564384921) (lf 14564384921)) (node (lf 1144050111280234678) (lf 9224038647673139658766) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 900803498022609028) (lf 3547567) (lf 738671705568083988) (lf 900803498022609028)) (node (lf 101716168335525) (lf 6641539514444890226704) (lf 101716168335525) (lf 101716168335525)) (node (lf 12101460473106039095304) (lf 9372080991117006307372) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 778333) (lf 111055640805409) (lf 778333) (lf 778333))) (node (node (lf 44533509398537) (lf 3522875) (lf 9002758790178584969242) (lf 44533509398537)) (node (lf 16174686383) (lf 6346391613663047041048) (lf 16174686383) (lf 16174686383)) (node (lf 14027448463) (lf 9372081016405773746266) (lf 14027448463) (lf 14027448463)) (node (lf 2056427) (lf 8707493781512778776584) (lf 2056427) (lf 2056427))) (node (node (lf 84628054252200188107194376) (lf 3195253) (lf 7453367402570055188518) (lf 84628054252200188107194376)) (node (lf 12416639157) (lf 7600770212876601507868) (lf 12416639157) (lf 12416639157)) (node (lf 121510330671253) (lf 1107974028415385612) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846315731) (lf 7453178237092054122508) (lf 16846315731) (lf 16846315731))) (node (node (lf 52228882915343) (lf 878297595452440606) (lf 9076707920249398837318) (lf 52228882915343)) (node (lf 516153) (lf 8855247890182446678046) (lf 516153) (lf 516153)) (node (lf 67626072629275) (lf 1157554856673509398) (lf 67626072629275) (lf 67626072629275)) (node (lf 69827243499579) (lf 9002704740385986658318) (lf 69827243499579) (lf 69827243499579)))) (node (node (node (lf 5167521805) (lf 3277077) (lf 1062930883167993876) (lf 5167521805)) (node (lf 32438747504683) (lf 7822194185559232315408) (lf 32438747504683) (lf 32438747504683)) (node (lf 50033081294923) (lf 9372026952319524274228) (lf 50033081294923) (lf 50033081294923)) (node (lf 1810649) (lf 891820489163980868) (lf 1810649) (lf 1810649))) (node (node (lf 1220629) (lf 3211591) (lf 9002902905366661087258) (lf 1220629)) (node (lf 1482805) (lf 6420241640352802766872) (lf 1482805) (lf 1482805)) (node (lf 5436448785) (lf 1157507576733286408) (lf 5436448785) (lf 5436448785)) (node (lf 132507057823917) (lf 7453160220494521352200) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 50029859676187) (lf 3244411) (lf 9224281855247157641254) (lf 50029859676187)) (node (lf 11585104751533025091610) (lf 7379508363183486566428) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 135804250415315) (lf 882794047180668942) (lf 135804250415315) (lf 135804250415315)) (node (lf 139104933028021) (lf 945832893065019404) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 8191075032088930599054) (lf 963877534855512118) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1548465) (lf 7896107270340352737310) (lf 1548465) (lf 1548465)) (node (lf 120410684874907) (lf 945844442769276954) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727732084845) (lf 7748380186566983991310) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 112711552966797) (lf 3473693) (lf 7453178242589612261398) (lf 112711552966797)) (node (lf 130303739076749) (lf 7527172381168909221904) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388872717) (lf 8043735281518988918842) (lf 44535388872717) (lf 44535388872717)) (node (lf 133056612303042) (lf 945864784204152902) (lf 133056612303042) (lf 133056612303042))) (node (node (lf 117108525670533) (lf 3277139) (lf 9076545771971115532324) (lf 117108525670533)) (node (lf 134702859460773) (lf 7379508360984463310872) (lf 134702859460773) (lf 134702859460773)) (node (lf 1522266157846528083) (lf 1157560353292206088) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16175161519) (lf 7305793433487435923464) (lf 16175161519) (lf 16175161519))) (node (node (lf 119859250970779) (lf 878288798419763216) (lf 909835981346619434) (lf 119859250970779)) (node (lf 8389107757) (lf 8043699236229295472668) (lf 8389107757) (lf 8389107757)) (node (lf 9076798002144061571222) (lf 725162013311025172) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147447) (lf 9076707888363561631756) (lf 8121147447) (lf 8121147447))) (node (node (lf 160531650773029) (lf 1135039060579942512) (lf 160531650773029) (lf 160531650773029)) (node (lf 1459212463857270853) (lf 7379517376979811090472) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8389369933) (lf 1157533966891794468) (lf 8389369933) (lf 8389369933)) (node (lf 9445872513900345131196) (lf 9002893891570336563214) (lf 9445872513900345131196) (lf 9445872513900345131196)))))) (node (node (node (node (node (lf 10000343173) (lf 14093889002893577470014) (lf 9002902898769591320590) (lf 10000343173)) (node (lf 125905692598437) (lf 6198790635077291409424) (lf 125905692598437) (lf 125905692598437)) (node (lf 117111747322053) (lf 8855355982071061905448) (lf 117111747322053) (lf 117111747322053)) (node (lf 16980353243) (lf 1157540563961659428) (lf 16980353243) (lf 16980353243))) (node (node (lf 918828892453707908) (lf 3490079) (lf 7305658333195195957270) (lf 918828892453707908)) (node (lf 1062952877965025420) (lf 9298059812248247402512) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 100344827939109294114897932) (lf 9371927876426256826426) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16443613413) (lf 1126008766681628705) (lf 16443613413) (lf 16443613413))) (node (node (lf 954862087519273109) (lf 3539285) (lf 945846087204552740) (lf 954862087519273109)) (node (lf 65424633159703) (lf 7527109335172172431384) (lf 65424633159703) (lf 65424633159703)) (node (lf 8929206034056162730178) (lf 725160913262510092) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 17114685615) (lf 7748542312855034740744) (lf 17114685615) (lf 17114685615))) (node (node (lf 33537051025421) (lf 878304191582781456) (lf 1126008766681628714) (lf 33537051025421)) (node (lf 16980091067) (lf 8855419025868775440412) (lf 16980091067) (lf 16980091067)) (node (lf 5973401673) (lf 738678859507204116) (lf 5973401673) (lf 5973401673)) (node (lf 136905775538359) (lf 5534689832924518449166) (lf 136905775538359) (lf 136905775538359)))) (node (node (node (lf 1188989886728962057) (lf 2105599) (lf 9224480000436622770190) (lf 1188989886728962057)) (node (lf 100067236446375) (lf 7379400270195359711248) (lf 100067236446375) (lf 100067236446375)) (node (lf 1468220762757857351) (lf 7896161321232462676012) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 8523603999) (lf 1157536166049300518) (lf 8523603999) (lf 8523603999))) (node (node (lf 113260302041231) (lf 3244331) (lf 9003074039953478221846) (lf 113260302041231)) (node (lf 3288719377) (lf 6346382606463792283672) (lf 3288719377) (lf 3288719377)) (node (lf 8707800064226900869260) (lf 9372081009808703979598) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16174882985) (lf 1157559260491448428) (lf 16174882985) (lf 16174882985))) (node (node (lf 118209782210711) (lf 3244397) (lf 9076897052742051069988) (lf 118209782210711)) (node (lf 135802505322647) (lf 9150539907251877609496) (lf 135802505322647) (lf 135802505322647)) (node (lf 119311307530389) (lf 1157532865769537548) (lf 119311307530389) (lf 119311307530389)) (node (lf 1974481) (lf 9076437672385918910476) (lf 1974481) (lf 1974481))) (node (node (lf 121508719730829) (lf 1135014318682636312) (lf 8707755023276515573828) (lf 121508719730829)) (node (lf 12819325111) (lf 8855211861385427648542) (lf 12819325111) (lf 12819325111)) (node (lf 14564270233) (lf 1125988427461771284) (lf 14564270233) (lf 14564270233)) (node (lf 13872528070710125068344) (lf 7453160223793056235534) (lf 13872528070710125068344) (lf 13872528070710125068344)))) (node (node (node (lf 221197) (lf 3293449) (lf 7305658332095684329492) (lf 221197)) (node (lf 101716168335497) (lf 7895918111459421437968) (lf 101716168335497) (lf 101716168335497)) (node (lf 110514274869385) (lf 9372026949020989390894) (lf 110514274869385) (lf 110514274869385)) (node (lf 761937) (lf 115459526115370) (lf 761937) (lf 761937))) (node (node (lf 82209907429036952849055752) (lf 3473729) (lf 909811792090578970) (lf 82209907429036952849055752)) (node (lf 16174686377) (lf 7526983234382605828120) (lf 16174686377) (lf 16174686377)) (node (lf 13893197967) (lf 88520082333708) (lf 13893197967) (lf 13893197967)) (node (lf 68727060930605) (lf 7305550239107557474312) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 101715094446217) (lf 3252619) (lf 9224254833649393369126) (lf 101715094446217)) (node (lf 12416622745) (lf 9150296715071022415900) (lf 12416622745) (lf 12416622745)) (node (lf 9002984002601856041108) (lf 1157506477624295438) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 68727597867061) (lf 7231871351402665394188) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 86441664369572614550798358) (lf 927848736225869854) (lf 9224317901636362715206) (lf 86441664369572614550798358)) (node (lf 499745) (lf 9371765731446508404766) (lf 499745) (lf 499745)) (node (lf 121510733439179) (lf 738675003700289562) (lf 121510733439179) (lf 121510733439179)) (node (lf 140204713140459) (lf 7305649321597894688782) (lf 140204713140459) (lf 140204713140459)))) (node (node (node (lf 42334217707533) (lf 3277079) (lf 7453367392674450538516) (lf 42334217707533)) (node (lf 24741897609229) (lf 9371720687753653223440) (lf 24741897609229) (lf 24741897609229)) (node (lf 129207314784459) (lf 7896161326730020814902) (lf 129207314784459) (lf 129207314784459)) (node (lf 2105561) (lf 945863684692525124) (lf 2105561) (lf 2105561))) (node (node (lf 1243022086335823893) (lf 3539273) (lf 9002920919765170602010) (lf 1243022086335823893)) (node (lf 12416622741) (lf 7822194189957278826520) (lf 12416622741) (lf 12416622741)) (node (lf 14027448521) (lf 88519813185544) (lf 14027448521) (lf 14027448521)) (node (lf 139104127590573) (lf 7453232278088559411208) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 6107160603) (lf 3473789) (lf 9003074048749571244070) (lf 6107160603)) (node (lf 16845889723) (lf 7600896313666168111132) (lf 16845889723) (lf 16845889723)) (node (lf 135804653068499) (lf 909815644944941070) (lf 135804653068499) (lf 135804653068499)) (node (lf 134705544077493) (lf 7305793435686459179020) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 270367) (lf 963880284506996808) (lf 270367) (lf 270367)) (node (lf 2105529) (lf 8043735266125826129950) (lf 2105529) (lf 2105529)) (node (lf 9224371956933029675162) (lf 1157559254988521498) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658419772) (lf 882783596853936142) (lf 114852675792889672658419772) (lf 114852675792889672658419772))))) (node (node (node (node (lf 11074117765) (lf 17114816759) (lf 8707773007988211138574) (lf 11074117765)) (node (lf 125906229436549) (lf 6862873421732043227152) (lf 125906229436549) (lf 125906229436549)) (node (lf 117111747289221) (lf 9372080988917983051816) (lf 117111747289221) (lf 117111747289221)) (node (lf 14832803997) (lf 1157559255659610148) (lf 14832803997) (lf 14832803997))) (node (node (lf 3154255887) (lf 3260709) (lf 9224119716864478986262) (lf 3154255887)) (node (lf 25841409253391) (lf 9298077826646756917264) (lf 25841409253391) (lf 25841409253391)) (node (lf 112713566560397) (lf 9298077857433082495048) (lf 112713566560397) (lf 112713566560397)) (node (lf 16443547813) (lf 1062960569982205985) (lf 16443547813) (lf 16443547813))) (node (node (lf 30238650343447) (lf 3359067) (lf 7453367401470543560740) (lf 30238650343447)) (node (lf 12416639127) (lf 8043618169236979400728) (lf 12416639127) (lf 12416639127)) (node (lf 1089990970954113218) (lf 725164211797442572) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 139654084772014) (lf 9003074032256896827400) (lf 139654084772014) (lf 139654084772014))) (node (node (lf 85837127663781805736280084) (lf 1135014318145765392) (lf 1107996566926999594) (lf 85837127663781805736280084)) (node (lf 12684992669) (lf 9372026939125384740892) (lf 12684992669) (lf 12684992669)) (node (lf 5973385241) (lf 81366679298068) (lf 5973385241) (lf 5973385241)) (node (lf 140204310421687) (lf 666610812995141646) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 92919001325701) (lf 3187075) (lf 7748308132271480815636) (lf 92919001325701)) (node (lf 1384489) (lf 7895909104260166680592) (lf 1384489) (lf 1384489)) (node (lf 117661167575234) (lf 9298122878036193493036) (lf 117661167575234) (lf 117661167575234)) (node (lf 14967070879) (lf 1157562554328760358) (lf 14967070879) (lf 14967070879))) (node (node (lf 1187857) (lf 3522861) (lf 7748371185964799000602) (lf 1187857)) (node (lf 7583703085) (lf 7600761203478323494936) (lf 7583703085) (lf 7583703085)) (node (lf 1695823) (lf 9372026969911710318676) (lf 1695823) (lf 1695823)) (node (lf 131956697792680) (lf 1157562559563251828) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 963870386419859607) (lf 3408241) (lf 909818389160345638) (lf 963870386419859607)) (node (lf 3825655833) (lf 6198817663272125448220) (lf 3825655833) (lf 3825655833)) (node (lf 134704470319301) (lf 1157536164304470028) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577896691) (lf 7453151215494289850380) (lf 16577896691) (lf 16577896691))) (node (node (lf 8117414157133615939724) (lf 927848736091652124) (lf 8707773037675025088580) (lf 8117414157133615939724)) (node (lf 12819292335) (lf 7527055295275178770462) (lf 12819292335) (lf 12819292335)) (node (lf 67626206978075) (lf 82466190925846) (lf 67626206978075) (lf 67626206978075)) (node (lf 16712114393) (lf 9224047654872394416142) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 352271) (lf 3408145) (lf 9002758786880050085908) (lf 352271)) (node (lf 11879653541) (lf 6346436645261274316816) (lf 11879653541) (lf 11879653541)) (node (lf 13490512009) (lf 7822320306140008218676) (lf 13490512009) (lf 13490512009)) (node (lf 663585) (lf 134148203560993) (lf 663585) (lf 663585))) (node (node (lf 97316511015049) (lf 3178821) (lf 1107970178647670810) (lf 97316511015049)) (node (lf 16308953269) (lf 8043492068447412797464) (lf 16308953269) (lf 16308953269)) (node (lf 14966972559) (lf 725156514947497992) (lf 14966972559) (lf 14966972559)) (node (lf 1639378441600868396) (lf 9076437670186895654920) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 7969714099905612644488) (lf 3449251) (lf 9002902911963730853926) (lf 7969714099905612644488)) (node (lf 16711622809) (lf 8043537106642709839900) (lf 16711622809) (lf 16711622809)) (node (lf 65426781003847) (lf 738678859104550926) (lf 65426781003847) (lf 65426781003847)) (node (lf 1675405039931916340) (lf 8707610877302113878028) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 105014032031895) (lf 1080971123556745246) (lf 8707809069770579001418) (lf 105014032031895)) (node (lf 96718788214909369626001440) (lf 7822257243650597011486) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 121510733373595) (lf 88521021145114) (lf 121510733373595) (lf 121510733373595)) (node (lf 9372081034555501134042) (lf 9002749776382260445198) (lf 9372081034555501134042) (lf 9372081034555501134042)))) (node (node (node (lf 112709673787525) (lf 3424537) (lf 9076689878363098628116) (lf 112709673787525)) (node (lf 90673421238059478307651596) (lf 7379517363785671557136) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1053962173263995074) (lf 9372026953419035902006) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 9445732885817342951584) (lf 1157559257807093828) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 86321931657349) (lf 3457357) (lf 9224470999834437779482) (lf 86321931657349)) (node (lf 16443220149) (lf 9150359763266782461976) (lf 16443220149) (lf 16443220149)) (node (lf 16174948557) (lf 909815644542287880) (lf 16174948557) (lf 16174948557)) (node (lf 9298240007368016167084) (lf 882780298319052808) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 120407194837147) (lf 3383707) (lf 891820483057057834) (lf 120407194837147)) (node (lf 4094124085) (lf 8855274910680699322396) (lf 4094124085) (lf 4094124085)) (node (lf 135804116164759) (lf 1062927584633036814) (lf 135804116164759) (lf 135804116164759)) (node (lf 9150688575524852891828) (lf 7748524300655548481548) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1319071) (lf 981897981551394894) (lf 1319071) (lf 1319071)) (node (lf 9445588753034933305504) (lf 9298140884738121613342) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1810525) (lf 1157516374705487908) (lf 1810525) (lf 1810525)) (node (lf 139105067245805) (lf 1062927584633110542) (lf 139105067245805) (lf 139105067245805))))) (node (node (node (node (lf 13221798021) (lf 17114783967) (lf 8707809036785230168078) (lf 13221798021)) (node (lf 1026919682362613892) (lf 8043465042451602014224) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 7822338331541218279556) (lf 7527109346167288709164) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1826911) (lf 91262283989025) (lf 1826911) (lf 1826911))) (node (node (lf 3154370575) (lf 3211559) (lf 945838390623158294) (lf 3154370575)) (node (lf 11879702671) (lf 9298113855443775946768) (lf 11879702671) (lf 11879702671)) (node (lf 114912724033677) (lf 8855419052257054507084) (lf 114912724033677) (lf 114912724033677)) (node (lf 581671) (lf 1157559258209747018) (lf 581671) (lf 581671))) (node (node (lf 1252030385236410391) (lf 3375457) (lf 8707755005684329529380) (lf 1252030385236410391)) (node (lf 12819292327) (lf 8043681219631762702360) (lf 12819292327) (lf 12819292327)) (node (lf 64327135158293) (lf 1157515273583230988) (lf 64327135158293) (lf 64327135158293)) (node (lf 1974385) (lf 6124958620587021942796) (lf 1974385) (lf 1974385))) (node (node (lf 103914386186389) (lf 878296495538143256) (lf 1108000964973576234) (lf 103914386186389)) (node (lf 4228341807) (lf 8043537107742221467678) (lf 4228341807) (lf 4228341807)) (node (lf 14564384981) (lf 882794047583322132) (lf 14564384981) (lf 14564384981)) (node (lf 1144050661371822262) (lf 8707529813608332689422) (lf 1144050661371822262) (lf 1144050661371822262)))) (node (node (node (lf 110512261177481) (lf 3449251) (lf 7305604288900155785236) (lf 110512261177481)) (node (lf 10920724719606218145800) (lf 6198817656675055681552) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 48933166964805) (lf 9372026947921477763116) (lf 48933166964805) (lf 48933166964805)) (node (lf 17114587343) (lf 108856349114401) (lf 17114587343) (lf 17114587343))) (node (node (lf 26939175854089) (lf 3359031) (lf 7305658335394219212826) (lf 26939175854089)) (node (lf 11879702701) (lf 9297861658262689251352) (lf 11879702701) (lf 11879702701)) (node (lf 14027448523) (lf 9298239996915272777818) (lf 14027448523) (lf 14027448523)) (node (lf 1941739) (lf 7231754255613330292744) (lf 1941739) (lf 1941739))) (node (node (lf 31337759301653) (lf 3506545) (lf 1107976775717437478) (lf 31337759301653)) (node (lf 3825541145) (lf 6862900449926877265948) (lf 3825541145) (lf 3825541145)) (node (lf 119311307415701) (lf 1157554856002420748) (lf 119311307415701) (lf 119311307415701)) (node (lf 16846348531) (lf 6125012663782550487052) (lf 16846348531) (lf 16846348531))) (node (node (lf 34636696870935) (lf 1144021518205829148) (lf 7748542346939895201862) (lf 34636696870935)) (node (lf 17114325167) (lf 6862999530218191224862) (lf 17114325167) (lf 17114325167)) (node (lf 67626072694859) (lf 909809593067249686) (lf 67626072694859) (lf 67626072694859)) (node (lf 69827377979483) (lf 7305604285601620901902) (lf 69827377979483) (lf 69827377979483)))) (node (node (node (lf 614443) (lf 3522833) (lf 891794094777778196) (lf 614443)) (node (lf 11879653513) (lf 6862963493724590800912) (lf 11879653513) (lf 11879653513)) (node (lf 14564270217) (lf 8855392017465150701620) (lf 14564270217) (lf 14564270217)) (node (lf 1827025) (lf 141303753916458) (lf 1827025) (lf 1827025))) (node (node (lf 7674638256168252850316) (lf 3293509) (lf 7453376403172240179226) (lf 7674638256168252850316)) (node (lf 16241836212) (lf 9371657641756916432920) (lf 16241836212) (lf 16241836212)) (node (lf 5436465169) (lf 725160912994074632) (lf 5436465169) (lf 5436465169)) (node (lf 132507057873069) (lf 7453151213295266594824) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1269787) (lf 3162491) (lf 8707773021182350671910) (lf 1269787)) (node (lf 67624193450027) (lf 7379481341585722294300) (lf 67624193450027) (lf 67624193450027)) (node (lf 65426780905495) (lf 88520215838734) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664576181) (lf 882782497342308364) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 105014031999119) (lf 981891932828155950) (lf 9076897073632771997770) (lf 105014031999119)) (node (lf 1564833) (lf 9150422816960100646942) (lf 1564833) (lf 1564833)) (node (lf 122610245066907) (lf 891801247240732698) (lf 122610245066907) (lf 122610245066907)) (node (lf 9298289549712696230074) (lf 7231871352502177021966) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 95118293049477) (lf 3375389) (lf 9076707892761608142868) (lf 95118293049477)) (node (lf 130304007577741) (lf 8043618164838932889616) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928551710789) (lf 8043699252721969889338) (lf 59928551710789) (lf 59928551710789)) (node (lf 1990891) (lf 909835987185123398) (lf 1990891) (lf 1990891))) (node (node (lf 117108257235077) (lf 3162451) (lf 7453232293481722200100) (lf 117108257235077)) (node (lf 101716973625493) (lf 7527055291976643887128) (lf 101716973625493) (lf 101716973625493)) (node (lf 16174948497) (lf 1157554855733985288) (lf 16174948497) (lf 16174948497)) (node (lf 9298240007367613317292) (lf 1062924286098227208) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 119857371906203) (lf 3539327) (lf 1098986069003108394) (lf 119857371906203)) (node (lf 4094074909) (lf 7527172387765978988572) (lf 4094074909) (lf 4094074909)) (node (lf 135804116066455) (lf 1107974028549603342) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523817079) (lf 7748542315054057996300) (lf 8523817079) (lf 8523817079))) (node (node (lf 1351717) (lf 981902379597906006) (lf 1351717) (lf 1351717)) (node (lf 1728707) (lf 9298275992726942973982) (lf 1728707) (lf 1728707)) (node (lf 6241869853) (lf 882795691481792545) (lf 6241869853) (lf 6241869853)) (node (lf 139105067180221) (lf 7305793436785970806798) (lf 139105067180221) (lf 139105067180221))))) (node (node (node (node (lf 40133852274697) (lf 1056895) (lf 9003074035555431710734) (lf 40133852274697)) (node (lf 3154452519) (lf 6346382602065745772560) (lf 3154452519) (lf 3154452519)) (node (lf 1630279) (lf 7896125292435443646508) (lf 1630279) (lf 1630279)) (node (lf 6376087583) (lf 882796797234806822) (lf 6376087583) (lf 6376087583))) (node (node (lf 113810124972175) (lf 3457321) (lf 9076680872263355498518) (lf 113810124972175)) (node (lf 12819226767) (lf 9372026932528314974224) (lf 12819226767) (lf 12819226767)) (node (lf 130305886822541) (lf 9298276018015710412876) (lf 130305886822541) (lf 130305886822541)) (node (lf 16711983273) (lf 1157554860700041298) (lf 16711983273) (lf 16711983273))) (node (node (lf 1252047979033116695) (lf 3490145) (lf 9076707901557701165092) (lf 1252047979033116695)) (node (lf 16577388711) (lf 7822338305145354944536) (lf 16577388711) (lf 16577388711)) (node (lf 102762974726248130400632852) (lf 88520081621004) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1657395039200477232) (lf 7453124193896525578252) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 121508719730843) (lf 918841536568459288) (lf 1108019656671526954) (lf 121508719730843)) (node (lf 4228309023) (lf 7527046288075924013086) (lf 4228309023) (lf 4228309023)) (node (lf 14564368585) (lf 945844442366623764) (lf 14564368585) (lf 14564368585)) (node (lf 2039929) (lf 6051207674188580175886) (lf 2039929) (lf 2039929)))) (node (node (node (lf 900812294115631236) (lf 3383707) (lf 7453223277486374420500) (lf 900812294115631236)) (node (lf 92919941079177) (lf 6862900443329807499280) (lf 92919941079177) (lf 92919941079177)) (node (lf 12101460473106039078920) (lf 7379508373079091216430) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 778329) (lf 111061479538730) (lf 778329) (lf 778329))) (node (node (lf 82208726765350394861289480) (lf 3350935) (lf 9076545766473557393434) (lf 82208726765350394861289480)) (node (lf 11879686313) (lf 6420178589958019465240) (lf 11879686313) (lf 11879686313)) (node (lf 122609439695047) (lf 9372063014101892137072) (lf 122609439695047) (lf 122609439695047)) (node (lf 1925323) (lf 5460875831733246869512) (lf 1925323) (lf 1925323))) (node (node (lf 84122774184073) (lf 3228021) (lf 7748515307749944885286) (lf 84122774184073)) (node (lf 12416639145) (lf 7822131141761518780444) (lf 12416639145) (lf 12416639145)) (node (lf 134704470204565) (lf 1157560353560641548) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056435) (lf 738667307521572876) (lf 2056435) (lf 2056435))) (node (node (lf 52231030431771) (lf 878300893987373086) (lf 9224281872839343685702) (lf 52231030431771)) (node (lf 516145) (lf 6863008537417445982238) (lf 516145) (lf 516145)) (node (lf 104576584825608357357961290) (lf 1098966829831716886) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1702429936701104218) (lf 9076491716680959082510) (lf 1702429936701104218) (lf 1702429936701104218)))) (node (node (node (lf 5167620109) (lf 3293461) (lf 1098959680723828756) (lf 5167620109)) (node (lf 3154485291) (lf 7895981161854204739600) (lf 3154485291) (lf 3154485291)) (node (lf 6107537483) (lf 9372080995515052818484) (lf 6107537483) (lf 6107537483)) (node (lf 1810641) (lf 1157533969039278148) (lf 1810641) (lf 1810641))) (node (node (lf 29139004497941) (lf 3408201) (lf 9076689881661633511450) (lf 29139004497941)) (node (lf 64324987297813) (lf 6641602569237720039448) (lf 64324987297813) (lf 64324987297813)) (node (lf 7583965257) (lf 725164211529007112) (lf 7583965257) (lf 7583965257)) (node (lf 139104396091597) (lf 7305604282303086018568) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 3959660571) (lf 3375485) (lf 8707809049979369701414) (lf 3959660571)) (node (lf 12685107355) (lf 6863008536317934354460) (lf 12685107355) (lf 12685107355)) (node (lf 135804250415303) (lf 1157532865903755278) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905641074869) (lf 1062926485121482764) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 8191210140627843104918) (lf 1080971125167358006) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1548449) (lf 8043681222930297585694) (lf 1548449) (lf 1548449)) (node (lf 138003407855771) (lf 1157540563290570778) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727732019293) (lf 8707610878401625505806) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 774704907479523460) (lf 3490077) (lf 7305649325995941199894) (lf 774704907479523460)) (node (lf 130304812884109) (lf 7822320286348798918672) (lf 130304812884109) (lf 130304812884109)) (node (lf 59928551661581) (lf 8043744288718243676218) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941733) (lf 1157540566243360838) (lf 1941733) (lf 1941733))) (node (node (lf 117110136348821) (lf 3293523) (lf 9224119724561060380708) (lf 117110136348821)) (node (lf 134702859460757) (lf 7822230218754297856024) (lf 134702859460757) (lf 134702859460757)) (node (lf 185823237144659) (lf 1125988426656464904) (lf 185823237144659) (lf 185823237144659)) (node (lf 17114734799) (lf 7453367386077380771848) (lf 17114734799) (lf 17114734799))) (node (node (lf 1286173) (lf 878294295977984016) (lf 945864778902454314) (lf 1286173)) (node (lf 8389107741) (lf 9371864809538799108124) (lf 8389107741) (lf 8389107741)) (node (lf 9076770979996205891734) (lf 1157507577538592788) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 66528440148023) (lf 9224281840953506480140) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 160532187643941) (lf 1144046259834699888) (lf 160532187643941) (lf 160532187643941)) (node (lf 1459212463857270853) (lf 9371765736944066543656) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6241755165) (lf 909817295487451172) (lf 6241755165) (lf 6241755165)) (node (lf 9445872513900345000124) (lf 9076680867865308987406) (lf 9445872513900345000124) (lf 9445872513900345000124)))))))
set_option maxRecDepth 524288 in
private def p37318 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x155c63552cf8876209c4168c6f105231cc2038c650d8a114c67b52b982ae10ec413882b18e220b4637882918e6207433586670cc20fb41f080dd0a9606b43a18b650f4e4b340c0894d0d8e1b1441b8c1518ca2144256807514e231b615a88df89c6031a21dc67f0d6e1b0c413882b18e220b4637882918e6207433386610cb21bbc37692b90876191432585890b1a16442ca8c6b18d2318c58184070a82150c3a180f301f22d943b5837f0e5e1fb42be8961027e20d4963892f14e20ad4390443ba57220b441486b70dda1b0c413882b18e231cc40e86670cc2196496780dd25a21d0c3a2874718d2312c2a080f901fe0fe4246840716062d9463181eb0c020dfc21d883510f225840c787eb02ae179463685bb0b7a3a3221dc827105a31bc26f882b18e20cec0f5881d0cce196443688df129604e421d87a5021a155c3ba857d18d54b4696780dd0d86209c4158c71105a31bc4148c73103a19ac1f683eb25a22d940f4860106fe4b343f683c906720cec4b0896917fe2c0c41a883b125e21fc390819309be138c02c8c6314e200e406d52d1a59e037441688290d6e1bb437786c3104e20ac6388c6f103a4b443d3894b129a254c41a883710762584498887325ae2c0c0f5813d00364b1c53892d9856a138c39052d79052209c639881d01e603c46348c4b0bf24b561bc87eca5a30cec19a8b0301e2312a967d2b9105a20a435b86ed0dde209c33083ed07c24b3c96892d396ca01f40d852d18d86209c4158c71105a31bc4148c73103a199c1f683e70c020dfc3f692cd12c20f2419c833b106a2ffc581892f02aa1c8401c84df18c54b3e413882b18e220a463986670cc21d0c3a2854518d14b361bf86010f4e1fb4965c94b2593258c4b052c78cd60fb41f5807501b54b169608404a58720ac41686ac87fb0ff4960c8d9257f20cc10052bd91224aee48a88d6a5731adc41389e10e8219f295bc8b5129e259295ac83d10e94abe300837f03214ab67268d3704ce382a665c82707c219841f681b116ca34ec6d281811bce209c4f0866107da0f846658da503622d9400192ad104e199c1f683e723da0024634815501c22c0a956ce531a76209c1f583e1255a383a665c157104e20b4637882918e62784665881d07d60f8406e92af16ca18041bf818f10fe20ec4b487ed0d861b1c60a920105154abe0ca92af2567209c4f08002a5631af43ea52af9a76209c1f583e10026383c72992ad8502099c60a52ab8e7e0dac16d52a98ce60b6a8f4c68f0e6a47a2953c82d10521adc37652a586d605d2951c8951083256442052a18ada10c294fc2df04014a762db8500a537209c31b866ea5330afc101825aa50713b4941526d8cb2209c936529789ce000c92283f108b14a561ec865903c14a4e3428214a5231944404896d122d4a060f8860925014a3e45982e2a51b07c41c283a707dd4a2e1d7822524d14a2693985e4a50f1a1410b5285856e0a1a941c40708b14a06315866ea4f30fc4273862b24f249bc33784630b3e107293fcd251a4e0fba93ec6590cb60fba93dc4070c16129293cc6030c0a10726c4c7372449361e6c48d8707dd49de46183cea4eb0b643a087350a8949be273926f0cdd49ce284850b0e7a17a2938c3f10835448e89183cea4df110c268526d89a21afc387526b848a0caa934c32b24cf1cec16c52658e6e1e52931c83d1245498641b894c9b1b36340c5525f92c622a292ec9631205247e41d891f0ca1496e32a84d0915b17f43658271090e22b4478c92111e1448e460896d92de25b2432c95b10c9448689185b922414966341841aa4af0d9c18b92558e7e0b6a569cad50e8e2b4a929c2bf0712080c68acd171a2a0fba928c2bf0712080c1404e139c2638541f7524f83e648c433383eea49b253c45a524b8d72492633f867c9c370e2415f83ee829b07cc0a641db83de076a6c6c87f079e20ec4644d8b9b1636341f74e199c32386c1f752478682040a922c3f30005490e17b823d042d490633d8002a47f140c474c8e910c948f62d19230a4770bc40814d939b22364c1f752398d0619f291bc6890cf948d639f867ca46707cc2d38152a46307cc0a9522f87e2000a916c1ef0756076a915c89311f548a6342867ca44f1cfc91248bb92de22ea912c6bd0cf9488e407879c88570fcc2155221901e1af4386480d903e203290fc96310f14876412871f24370f3c4998935118d486641088250d9d485e4b1892ea42b23ec4aec94712b9484e347867ca4231cec33e490992de2422218c3f3086123fe28088ff0ea220c44a1520f8d0a0c0410c48679256219a906c66b0cc2000c005920b800a12b2904c3eb07c2005c008828aa40f086c416882707d60f6435e870d0e1e0a84263920700a6015472152079ba2015c6ed52058ada04c2901c00b00054806009800291d3256c47c4893928e23a2419c833112547d6416882923e947fe1fa8011091e10728fed1e711ed21664ac8858a3f7245447f51f980ce34da47ec92b11f947de22286aaa3eb123437651f38022000a8f8c0e31b4947be009810aa3db199c3308013002e152a444c959111147ae41588290a661da28f4c82b10520bcc3b548eb922a23aa8f3c959119d479641588270ad61e528f1c0c9015147860028679000523764ad88dc914f251c45351df8ada143a44bc95b112d477626f82b30e3d) (ReplayFast.packedGroup 6 0x312e4158827194220a465183e707c21d0c3a3874518a2325418180dd01fe03e45bf8b2503d218041bf81930b2a0cec09e8c1590f2258c4364bc78cfe4a9a37bc83912651bce37b86710de5082e1f583e10006082c5b2c005051502260bf82650d8e018c0448d36960720b441586ad00721aaa538c82d1056383c12a86b28ee71e9c21f8951126a238a3b6c7730ce61db24f0c73b0f2d213e33f86aa88cb003c001443b800a000a106c0090005070e416882b1052209c40e86670cc231cc6378c7108ca318c26f8591109e332c5e38b0303d60cec1068c15055e1b1c3908931106e21bc47081c3027a4a3c21f41c3838601644138bc716061194631866b07da0fac00d801f01b629c20e1c827105a31bc2328c6309be20ac638882918e6083460a86c7103a0abc3908933107224744638931106e21bc4978835115221e4665843b1d4e1d1c625837d178e2c0c19d81eb109e16441f383e104e207dc18180dd01fe04e40e18b64841b209c665884f105631c4232882918e627841f383e118ca1d1c625820d06061ad60808002841b20b4415820d04061ad2947c3f9241303742a54c69907a228a632c827105631c45e38b030676332c4168c6f08ca318c2c884df087620a4639881d0cd6198475387a70d8a2544632883911c6482421f8c6907f212b2904c827178e2c0c2328c630036007c9638a70978f213c413882b18e211946318591087620a4639881d07d60f8496792d32412037407c80f318962d941bc83350f4e2f1c4a5828b106a07dc9475209904e332c21d92cf109e2784333866124114b4e9678ccb109e10ec413882b18e220a463989e10cce19843a38c4b01f248262a5920900054b3e665884f104e20b4637882b18e210ec4148c730cce19841f683e707c230543638ea70e8e312c07c854b06060554341800b2507095410a4ccb905a20ac232928298d30164413882d18de20ac638846518c6164426f881d06761e9c4a68837178e07ac4288b6500e229c415a80c6978f0164413882d18de20ac638846518c616444148c73103a4b345e386c514e201d4632484f904e20ac6388465105231cc4f08c690e8a213c92c8011002a4acc665484f9052209c639882b18e231a43a2882d18de1194631843b13c219ac330884f18ca12b49598ea70d8e31ac60a52b3905a20ac941c6810d55213e36283fb1cd5119621d8827105631c44168c6f105231cc2328c650d8a213c63487451d4e1a049414cc9905620a43469282909f213c20592b297ff080c181484f904e20b4637882918e6119463286c5109e006c21d866b07da0fac5ff8cc901b634dc5388065256603f45b24cc9a5a62ffe427801b0cce19ac22c8827105a31bc4148c7308ca3194362843b0cc20fb41f38da102aa150c58181351b7a237e2b6812c88cb10ec41389e1105a20ac33586670cc2119446f8407095a1ab434092b90a95237e413882d18de20ac638846517fe0ce4427801b087620a463989e1103a19ac333866107da0f9c63487450b1a17e43d3894b106a240c46f86c7182a4b1c538801d1606055406e852107f2332246fc829104e31cc4158c7118d21d1421d8ea70d024b5a232c8df08764b3c753866b0cc21a8496b840708ca12b296bc82b10524a0e39a876888cb10ec46f86a1259e3a9c427801b104e278433586670cc20fb41f384072506128c9698da102aa150c5818733026a19f46de846525414b4e41389e125714b3e21d8827105631c44148c7313c219ac33386610e861d1463484070a9612b495cc00d0005237e21d8827105a31bc4148c7313c219ac33086c7182a237c664c4ad18d701ec0014bc79052209c639837f0c0220b463784e3056a07b44158c71103a0fb43d3894b129a20d441b887910a2246c0c880c30ca2055c0de808b252a2f1a46fc827105a31bc4148c730d8e3054664884f003620ac638881d0cce19841f683e707c20fe42038c690e8a16342fc87a7129620d4481852101ba055458180e125a5070e0868829104e31cc40e865907da0f64300837f0ca206441e781c302ae077c5e3484f8876209c4158c71105a31bc4148c7313c219ac3308c6b0d8e1b1460a8c6519924b6c96784ad00b201d403e8a7116ca07b415a860106fe237c427883510f206440c992b90b2a2c0c90692d69993209c4158c7113c2199c1f683e706760cd46648b031896055496ec0f500054b6e413882b18e231a42c6882918e61d144168c6f18d61b1463286c7182a10ec40e83eb07c21e9c4a6883710a24b6c9638cf914e21a0415a877311be0a2c10186aca5b7209c4158c7118d216344148c730e8a20743d3894d106e21444168c6f18d61b1463286c7182a10ec335866125b6237c22984ac91bf016403a8a7103da237a635c43b104e20ac638882d18de20a4639881d19ee4b6c96e8931106e25346648c6b18d21d1496fc58d0f4d31ae413882b18e210ec67b8cc9089e20b463792db25ba24c441b889d1d0231ac2ca8b0300722ffc34b823699930ce419d8bff00722c0a635c43b19ee114c413882d18de4b6c96e8931106e25344378cc9105631c44148c73103a199c33087a70f4a1d0c3a38c6b0a96312c09d80f916054b76413882d18de207438d52db85660ad45ff803714e14b5e41389e10cce0fb41f3815525a303dc0014c6b821a1dd421d88270cce19642278e810b02)) (q (ReplayFast.packedGroup 6 0x209c41689ff1a19230e413882b105a32fc40e93090f4d02de413882d016631744a588c3105233041bf81e9105632fc40e8123024a2fd40e18331073e0f3c05b930901f24b7c65740b7904e20b4415866707da0f9c0aa80b725a22a7c01986b2a5a320b441389ff05623034686c02f000502de4168827006a00e454f82b1181902ce461888310da20a4413882d19820dfc0f4806d105632fc40e866b07da0fac19a92e516564c6c31f85890b1a16446598caf19223434091812517ea070c1cf83cf0396022c06b8a9f016602da686c82d104e27fc33383ed07ce4b440a840b3905a209c33383e7077e0ac40598c0d039600e45fa8123246102de413882d105632fc98d859119221624659863f10da4b9459583351186220c4148cc106fe07a4036881d1a1a048c0928bf503860e7c1e781cb056202dc606803919a14c6e413882d105632fc19a882919821d1c4a5930b903a1e9a972c33503d2165406f8138a55f07ac30080df25e127864158827063e2782036c06d2605227e49a889e964b07ac97248df905620a429787330ed120f64a7886e854b19ac1f683eb01420362036c827105620b465f930b1656003c006801111be1d0c19d8595103a20f43d3894d106e23144a4883f116e1a0445482a517ea4c6c10d806d0386043c1cf830891bf20a4413882d198220ac65f86670cc20f9c1f08b24854b20b441389ff00060034413882d13fe000c008800f26162cac4148cc1105632fc333866107ce0f8459293230e6a1d0c413882b105a32fc9858b2b06761654414881d0cce198432c83ed07b20014008883d0d021e9c3b48b7f129625342a18835106e21e4462806d05b60a9446f81de854b209c416930b165607ac02c88291982055c0b692af171d01b698d8827105620b465f930b16560cec0f588291982207416682251912311c1ba8397079e0a9c1528a9f00da30da991c735105620a498e52fba5f63a0a990c8c5079d4c7e41a894b0f4d4c6e413882d13fe4c6c001531d8d021daa98dc827105a4c2c5958829198220ac65f86670cc20fac1f383e1001e0034002801104b61ab43408b258a960c0c6578b2518b94c6634186aaa62f1334389526d905a209c335926d0e254c560f5813d018e21bc4a78850a62732bc07f8c5ca62332cc08981c2a61f16f465c530d8d0a1aaa985d30526054c264148827105a33044158cbf0e8a1d1c65780f918b94c1e4b788b6a60b199c1f683e7001a00140aa5303905a209c980c9ff00054bfe4a992fd924221ca97dccf9087239ba97cc6b70ddd4bde4168827053a1c3a97ac6b70e194bce0929230a5e30dfc0c952d58e8e4b52977c3350f4d4bb6416882b10521a1c3b486770ddd213e416882b109d214e437894f123520e641c8852a5d703bc00152e992de2202973c6b70e1d4b9609e8c1503254b8e17a876ca56f4adc17052e18d1e1daa96dc13f02594b5e7408e9f0a9e3aa2650c68125a530964168829104e30946508cc0a5a720ac414873505ea1daa967d2bd08054b1e33b8768a3e3036c54f4e0b8d1e085a662c57b0f291dfe4158829104e330c3bf8cb499431b2461e4c9d9052209c4168cc10cd60fb41f583e101b60a2c5508c3d00ce1b2469b4c51905a20a41f583e105021bca612c82d104e3092625c82d10561aca612c6c50d9630da5bfc82d105619ac33384590d552c963a391f095230ca43cd49eb880a235e95e81fe907b1a04961437d905a20ac12586ac811327ac0448bc7104e20a4651882d193a20ac33083ed07d60f841be883d051630943638d3719ee001c0d88b7f00c62a44015802d0d6520f61be8089178e20ac4138ca11052328c4168c9d103a199c1f683e700b200140068c4b19ee33140aa86c7164a30942ca833b00da1e9c5488955056a138c0638831907a215a1bec089178e20ac4138ca11052328c4168c9d103a199c1f683e707c2006c90b800d02aa2c942ca833b06fa2a44036806b184a2dfc3638da1259a037c3a1830318a10df6415882719420fb41f3801b0cce485c0068155164a0cec2ca801100b2382c5e38829194620b464e82b509c6007c1be8c2507c22f1c1f5808905050df640e86c706fa1c847358931080220dc46b894d10621e9c448874703fd485e1f58089104e2f1c4148ca3105a32741f0828b184a1b1c9564e0b803602245e388271052328c4168c9d0cd6199c1f683eb07ce0f8490b828b01b6309454886c7003a382c69b8b2503f2018c0aa8c5101f62dfa90bc82b104e328419c822f003602244148ca3105a327440e866707da0f9c1f0800d02aa2c943568595003a1a04548830300da01ac6288c2516fe1d1c36392cc992b003c94348a9905620a433386610ed61db4399854286fb0abc363837d04e21c8490b88a88113022400789eb904e27ac0014c6f8cd60fb41f5803701b502265e3882b104e32844148ca3105a327433083ed07c231bc62892c7259e080c0448c2516fe1b1c0d88ea701fe1d1464a52cf8d0a4b0a963c82718de3144342882b105a19841f683e1060206c45bf80890d59332e4a887a68113209c6378c51178e20a4651882d193a19ac1f683eb0406082412a8c2501b602245484c718d0a20b441582410d5931be5e3882b104e32844148ca30e8e31bc8f48ea698df0f845e383eb104e20b464e882919461b1c1438c2498cb1004631d2bd03f9) (q (ReplayFast.packedGroup 6 0x5dc0f185c102a2134c59580df01c2317465782cd05a2070c0898cb30f2211bc3ea848d0a961d9c8f482810ddd1e4641588270cd6199c33086590d761e5c2c084c308d610b4001840b095917062d5833102ae116c4148827105a33041bf860103d201b44ff866b0cc20fac1f080dd031e21dc43f883f1076243c4b485c109f21e441438c370006004c00a84ad01691f56036882d104e27fc335866108de12b405b80028f2320a4413882d19820dfc30089ff105632fc40e86670cc21b0c35d87ed08de1d0c3a2848d0a8232ba269c0b3021a01b441688270cce0fb41f381511a12134c595447d82a22caa198c0b3021a01b44168829104e19641f683d903be2fd41988cb902ba187c688847d1656043c0e184d301be31743c88ded0d820b343ea47919052209c4168cc10f760b3464444d3904e20ac4168cbf067616544148cc106fe18040f4806d103a19ac1f683eb031e21e441a886d123204f4328801b017647c223ec827105a0f6432c80b3021a0fb40ef8bf502ba199c1f384d2866302cc0868827105a199c1f683e7066211f459584d382a24c246508de688fb0cc4413882d07b21964059810d07da077c5fa8829198220ac65f86670cc204440878cb30386134c23e8caf0a0a179c2be86c10f221f4223ec82b1052144423e44d3904e20b44158cbf066220a46608409195e11f63a280e11bce4b8c6c14331904e20b41ec8659016604341f681df17ea0f840dc815b191211f465784d31656038419887b506d9134e059810d07da199c1f3923102a2001c981447d904e20b41ec8659016604341f681df17ea056c644866707ce10245958151104e20b41ec8659016604341f681df17ea056c6448409165603dc9814409904e20b41ec8659016604341f681df17ea20a4660882b197e207433386610b2a0cec088810f1966070c282857d0bce1dd43da84090e8e0b3462e440986fe18043f492cb0f450cc64148827105a33041bf860103d201b44158cbf103a19ac1f683eb0e8a16343f4896112ca25a441a8837107621b448c890510fe194429092f108fa485c2318ca509ae134c54f8c9101b631bc01a801b181a2cac19c813c817314142a140b7905a209c00a800b0812103c6488caf016e0cc205ac3e107d60a04416882901121bcc61292ac816720a4413882d19821804059883507ce02d440e882b197e258405c86c325aa31741f0837f0fda1d0c1818745195e040498040b9915a02cc41a887900da20b441389ff0cd6198425688c3241a072c05c8caf080e3242461c8c3104e20b403683e107d602d41458c3704d609b46fa48c3904e20b403683e107d602d41458c370cd622b44ff83ed1a6e018c54f920d01b522b605a806d105a209c1f583e1011222b41458c37184a01a469b48ad816a01b462845898a8232842a140b5816a0024981453f8952309404444838e8e0cd417140b5816620d443c8829104e20b4660860103d201b44158cbf0cd60fb41f580db153e120c3a1874718ba14fc9788063186e080c6258827105a02cc41a81cb016a32ba29fc82d104e072c657866b07d60fb403680db153e23b443c882919821804333866107ce037429f81550a962cac1fc84070112019426e8589090d120e4168827016620d40e58caf12c221e44148cc106fe180440e87e90fda1b0c24180b50a7d16266128cd104060074606453f904e20b41f683e70cce03740aa8b2b01be317433583eb00da036c54f8c91189602e41018063186d120e3da8827105a19ac1f583ed00da036c54f882919820dfc30081e90cc21964978818f00ca055c90b84ad080e3244198853f0a62179c75185bb19710cc6413882d0cd60fac1f6806d01b62a7c33383e702aa336400f8b2a8397209c416866b07d60fb403680db153e25844818879105233041bf860103d220ac65f881d0cc21d142c687ed0d8602dc978852100ca0fe42569216816f20b4413866707da0f9c06e80e1016d02e6413882d0cd60fac1f6806d01b62a7c4148cc106fe18040f4866707ce064c66880dd003e02de0aa8b2a816b31c4413882d0cd60fac1f6806d01b62a7c059883511da21e44148cc106fe18040f486610cb202d41fc84070112019426e81911a36120c0ab920708b6350c2f4930e816b1a14413882d0cd60fac1f6806d01b62a7c059883512c221e44148cc106fe18044158cbf103a198435680b500c6019461b9217040612b462e86c325a902d60f486670cc2064c06e91e90a9502ce4148827105a33041bf81e900da20ac65f881d0cd6199c33083ed07d621b44a580b318ba02d45958595067604ec09c801b01ba038406d8caf153e007400f8c0d192202dc0fb8203186e018c05c92df0a9502e615683f9080e022426e88ac816f20741f383e125c902d6413882d016631744a5882b197e199c1f683eb07ce0f841ec80b502a2493c98480f91b8232bc2c680b70672303401c92b2816f0fb41f386671186054205ac06d104e20ac416866b07da0fac05a8a9f01b600cc01a86b2816b209c415882d197e02dc65985891232220c4148cc10c0207a4036881d25ba0ef419c8331181a070c9688121027e2fd43118651039602e405a8cd0a5bb209c41680b318ba02dc65989ff25ba209c416881d129620ac65f85890cce0fb41f383e102aa4c0c00492e586064b7e3a187a6a5a30fb41f3866702aa) (ReplayFast.packedGroup 6 0x1e4465e8b8d186a0ffc36380b5252a4ab42c4800325da103c252479187c20fac1408829104e0f9c1ec816317222d4c3dd8e5b1a86099c70945c187c20fac1408829104e34446e88ded1b96099c61e8c350f76306a2c6c829104e1cc43e9458987e620ac414866b0cc2130c23584710ce219dc35d842d0ed2101c256455587e61ccc8ef453f905a20a4269c6870ddd072e416882901121bcc61281ca8907378c69b81811b4111f64b08835125e1c821ffc16302b62fc2198c3eb07c2314414542e1905a209c38641cb904e0fac1f08d37050e02de0598a3500d2299a059c06500ce2d4a036c3e100da19841f68827105a02cc5c781b105c2072c0368331016e34ea198c827105a02cc5c783e100da19841f681b1260220ac41480fb01fa1db205bc0b7104e20b433583eb07da01b406d8a9f039619841f080b3171e06bc0d889ff0cce33e40588d7506622cac00f8c912606005425284ad08b21aec261847102de029a198c06d104e20b40598b8f07c219841f681b113fe4baa0e5c3e100da19841f68827105a02cc5c781b1105233044158cbf0e8a1d1c98940b7904e20b433583eb07da01b406d8a9f016e0f8433080b3171e06c44ff818f8006004c14040b7811201b44168829104e30dc3798c2523f102ce0368829104e20b4660882b197e19ac1f683eb07ce0f841ec80b3021a063c06d924f153e2cac05b808900ca334409a801d1a1230346508d3b0e8e317492881c38de6309469b40b7904e20ac4168cbf07d60f641f083e7016604340c7924f16560cec2ca866b07da01b406d8a9f016e20a4660837f0c02070c0e587450e8e32bc62e833124f63244625801f19a20ffc03180dd17fe30da0e5c66b00da02dc33084a90d86209c415882d197e0fac1ec83e107ce02cc086818f249e2cac19d85951052330440e92cc838719ac03680b70cc2129425486890d86209c415882d197e0fac1ec83e107ce02cc086818f249e2cac19d859507da036c54f882919820dfc30081e9103a199c32c874311be1fb44b088351232252c3d187750afa32cc2a985551a6633d405d8650831f02dc059810d1052209c4168cc106fe180403689ff105632fc40e866b0cce198432c801b038632bc0c78b2b0b2a0cec0e5874308fa485c93d84a9094a1b0c29787ed12c220d44a587a30eea15f465985530aae10bc73f447d83d220a4413882d198218041bf801b038632bc198847d032201b41f583e100d230dc143806d08e6072c8f48c50839720a4413882d198218041bf801b038632bc198818f165620ac65f859506760ffc06e86670cc2072a23ec829104e20b4660860106fe006c0e18caf0662063c595882b197e165419d83ff01ba199c330847d0e86072e0e5854a88fb21e441a894b104e20b400d81c3195e063c595882b197e165419d930a8813376c23d8d1087ff07a4269418f866202dc059810d1052209c4168cc106fe18040f4806d105632fc40e866b0cce19841f683eb07ce0f840a8930901f2037462e818f10f621fc41b883b116a25a424187ed03ee1b0c145853e866302dc059810d00da20b4413866b0cce198432c83ed07ce0f640ab81df17ea056c0ae8c89197217942048b2b02a24c2465085311a7639bc74b84a508f202220e1c0b7016604344148827105a33041bf8601105632fc40e86670cc219641f683e707b21d142c681c302ae077c5fa815d197217a42f287b509f21fa44b28837120a147c06e80e108f9070e413882b105a32fc2c6882919821d1405b80b3021a0dfc30081e900da207433586670cc20fb41f385891656054406e818f10f621fc41b883b120a25a429087ed07f212940448ca108fe34ea05bc0b3021a20a4413882d19820dfc300882b197e199c1f683e70662055c05b801b038632bc2c48b2b07fe05422c4c58d03d20cec07084d3827a30540c743ff904e20b405b82e193fe0b460038002838702dc198882d104e070c65c85dd0cce19842c481cb905a209c4ff9202816f20b441381cb195e20ac05b86730d5620b44138331039632bc33583eb07da01b406d8a9f038632e42ee89ff08660b446688cf500ca140400188f7081620bc67688cf07fd0b4641688270662055c0e58caf016e20ac65f83eb07b20f841f380b3021a493c595833b0b2a070c65c85dd105233041bf860103d220743338659026a063c43c883512961e9c3d287470eea31742be82cf2621072e413882b105a32fc1f583d907c20f9c059810d249e2cac19d85951052330440e8745263e072a05bc827105a27fc0018511104e20b41f583d907c20f9c059810d249e2cac33583ed00da036c54f8331038632e42ee81011922007c6688cf500ca140490b88f7016e20bc67688cf0809040641588290cce198420585430a82040498e41c3866202cc0868829104e20b4660837f02fe27fc4158cbf103a199c32c83ed07d60f9c1f083d90b56070c31f86410c36187c30c8ca517ea32cc0f1808b013e028c2618a9f188e15ec2c082a70e721dd40bd80030a1a0b449278b2b06761e943cb894b059a20d462e88b30e8e037c17042d1816604340f48827105620b465f881d0cce19841f683e70036001c00580c502a2152c4288b2b0e8620dc19d894d0f45070e2d5833102fe05ec2d5833102ae02cc086817f00da20b441389ff1052199c330865907da0fac1f383e107b2)))) (q (q (ReplayFast.packedGroup 6 0x4bec64941c180d220a441383ed0cc20f9c1f080dd03620c0c5c880df18bd02d641488271056330c0e085e50382162422984db104e20a44178aa103da006c05a892110aa031c41b8939119a228c499893512a221cc4158cc3103a20d4607803904aa2cb42ca813d0f4e037428d483780da207438f4835845e0164416882b1052209c335866107d60f8411c81f70d5a19fc256828b1946019c61e40b58382114c26d858900da207405a482f838220a44138a01005a000a325c0e10bf62c9226dc01b00d220a4413882b198601b41f6866b0cce19841f5864b0c8e138c26d8aa11946035c01b803500ea01cc02c8c0f165a30f45c8833906f62c9407088348b1301b4414882705660ad4607803715410cd60348829104e199c33083f90a3a20ba0e0c1c1104e20a42c48b2d027e20ac6618c930b2201b426f8069105a20741f383e10d66095401983031542317c15a83350e3e1aac4998683126a146c66545898382043441488271056330c649859100da137c00d8a01105a20740f5833b027621cc43a8921119a254c47387a7087e0fe4359825505a2146e0348829104e20ac66186670cc20f9c1f083030a96317c3a48cb08383209c4148837165a324c00d8a01105a20ac359825503820b4441488271056330c19d806900da2074333866107ce0f841818c5f0a3616246d283f901c620ba0e0c827105220dc596865907b20fb40f18bf91926006c0348a711b5a07046a8451b9052209c32c83d907da078c5fc82df1afe351c0e0c1c10a3520de414882707da280433383e705a2054228dc1e71052209c4158cc30b2201b426f8069103a199c33086590676044465a85810eea1e944a6895112a6253c49a89211236238c4398651087e04f428d83f9106b0374417c54b19611f56413882d0e25135649b820b92422152080c2b509c6030a034c68119421d0c41488271056330c416881d07da19841f0806904164acc26a81b117221f54596833b0b2a1e9c4a6894f10a224c40808c6f0d5904060f4801b00da20a4413881d07d60f84550803b056a138c96c82550202031a3eac0690d022c0a26ac0690d0220a441384d516062cb226ac05900d2006c3a18829104e20ac661806d103a07ac19d85950f4e25344a7885109aa31b455044d5905601a49598681105a00dc356420b80d2006c3408ca10e8620a4413882b19862804036882d103a0fb433083e10016001445481b1172207a426a8c930d66137c2c8802f00562cb4550833b056a1e9c4a6894f10a224c406392d900c61b0c1058c3c89ab20a441383e1194219841f6800503622e440f4800900361d0c4158cc300da20741f58031005a2cb4550833b0b2a0ad427187a7129a253c4288931018e4b64080c0630d860a2c61e40698d023284414882b07da19ac333866107d60f9c0aa92b30202135422c806925861f4c007825b0e6a0c743b4812d0ada150a26ad2b305521f4a080d2b30cd6199c3e9810108b20aa62058cc882031f4c9598829104e20ac661874307da0f9c650866702aa2cb419d881d0b2a1e9c4a6894f118a246c0f5868100da0fac03484452586003c454825b0e6a27843b4810109aa11f463982cd044a322c62482a9072e0f3c1b98371172201dc61e44d580da20a4413881d085214146538cbd09aa186c32885f70be62e4403c8ca28fa7209c41487919402000a3b9c82b104e1e522f2c3390676303c01c8b2c8b13137c2c887728a7f1cbc207c6810cf902de49080b5926e1c7a034cca100d102ce00a800280d3179405a83f3105a20a4413866b0cc20fb41f583e1036202cc20780890de6070c05b80d701b607340018827016e002c01480690ada04aa0e1c82d1052070c04440b38cc217941f083ed0362162405983f3081f14fc346882b10521cd43b4840f000502ce1f683e70cce05441f08661036220b441488270cd60fac04486f3184a36846de8d37016601a434685fd01b633dc09a8a1a8bfb0fcc0058447083101a66128e9f1b42209c33386610a8639ac28a8b8300d230a22c4c5e5016a20b4414865907da0f642fe853f01121bcc6128d371cd611e474985dd02ee16240f1453f8cd6198425284ad0d7614fa2fec68d11bd11f641488270efe11f465a45e587c20fac8f482808b8325a42aac92110fd120e397867c88fb044c6e143318e6a19f205ac3e107b202d41b683f30cd61984398833108fa120c36086b90951120e33586610a7e19f434684ac88fb1cc41f9847d0d72155433e447d87d60f8414343318f6a1d0c650847d23d20cc223ec06d0112136c33083e107da06bc4168829104e20743798c2509062e445a985fd0fca0abc23e458d8d1a19f21ffc3ff171a2dd40b48b4a87ff0ffc5ed815d190d15561f583e10d1e1a1c145441187e619f205ac5550cc20f841f681af07e620ac41488270cd619641f591e90e6a0a0405a87d10ce21b0435c87690bca12a428281cb085e000c01680da816b0f841f591e905021cd433083ed035e20b441488270cb217a42f3800305b20bd420880890de602d4612848316a51046335866108ce14fc256841111bd155633083e107da06bc1f9806d1052209c333865907d60f642c691e9050217043c88c8b190e2dd460d815d0d8e02d45ed92ad03be1a1c976855500064b4c20785428f230f841f591e9050219841f681af07e601b441488270cd6) (ReplayFast.packedGroup 6 0x22c64b788b0919f1e5c1948cc4918b1a4c75848c3905a20ac335866707d60f9c12d84590d6522de2ef87ce916b177423848b39052209c2ed87ce915b000c07b812a8f871f0c90a85029147073409848818f7a1eec034487f9052022463c87b718ed21e668d826b1c55102622d84090b7a21c243acc170f7a3082204c4091bc521ce60c87b9186521c66a1847b1d5921be0498095176521b617891ee90d7326464b86c718411d860f480e1066e04f23aac7550ec219f242bc0fd071e1dfa390c82505661c820d8c6690cba0e2c0d848558582035a429c6330af120ee18c82db075604a241bc4f70592036240ec005000e06aa3eac1c9110225bc426887701860f140c847d389da1814337471f904a1c7a091c1f30246078a3d0c4f501ad1e4641483490eba1eca3bfc1f103611dce16082868bf30fbc17282808b231cec287458986fe1faa28dc125068202c223ec6890831106e0099286881707b403285ff03250fb60f4837b00c6064a19ac8210bf21d2c3f641c38e660fdc299850c83830cec2ca865110a604e2058c59d02a101a6034882710521e440e08005001e00343d04069838201a4414882707d60f8405887d30012001c140851b187a383c69d82671ca502c6414882707da19ac1f583e101b62a8405881c3066a0a1a0e1c8271052328c61e806703850cd65e380b18cd607040588661094a12b435d833509860b8219ac66b038220ac416866708b2162434586aa83831f4c0348829104e20ac66183ed0cd6199c33083eb07ce0f840058011002e00540d880db060605545c88aa118be2cb406f8da519b21d2400f8cb10816324a05ac41708361a2425440b1816a02c405bc82d1056111498c40b1816a20a441383ed0cd60fac0588aa101b2006c2278590816302dc3e98511038202c46a88d5f00d235d428d8829104e001c00680f701fa33546828b2d1722007c00e806302a7318c20140b780d202c46ba81c10a3602dc05a8829104e20ac6618a0107da19641f583e707b232c43a48c5f0e82142c2b681e31a962fe43e9800701ea3354596801f003a043c6498c0f18e610a412d82250fa902de0588d5f00d235d441488270cce198441b8d6c8163070405a8829104e280441583ed0cd6199c1f583e7066a113c22280d915421e8405b815308fa048c0908c730f361dfc67e80b1257234fa23ec1c1016a0cd422784450f420fb41f38827105219ac1f580d9154228043308bf90126329c23e825b2586130433f84a319464ae464e447d9052209c5fc8335016a19ac1f583ed089e03645508093194e10a41f38667016e054c18e8130816f209c414866b07d60fb405a8335089e036455084450382199c32c83e707b22cb405b883b003a303c12d89e10ee6078c2be8bf908fa0244639822518911dce0e083e707d602d419a844f104e20a4596866b07da03645508445016e20ec00e8c0f04b6086c058882b1986165419d87a101ba07b432c83d9021a0c7409c8c73025221ac43781e112de253c0ab88b710f60c241dd83950316322c0b68b90816f20a4413882b19862cb42ca833b038202d419a844f088a1e8406e806d0cd60fac1f680d91542138c15a81ed103a1dcc08680b702711dce41388290cd60fac1f680b5066a113c06c8aa10cb20f9c1ec81e317f202440498c49194e10a465a8773022211f466e8c73003a0cac1128c0e907f003408447a180d220a441383ed0cce19841f383e10606055428d854b18be2cb46d280e3196102de05b8872866b0cd42c8c06d1052209c64984df1056330c2c880b5083e10f4472892112a60704034882d103a0f9c1f086ab0d061e84181851b25de317a3d0c82b016a20a44138a01085e01b464984df1986164420f843d11c624d443888e5124224dc4a9806907da199c32c83e707b2037441f81e317f2079c42a856b10ae33e40a98cfd165a1e8409e48579052209c50082d090ab20a4413882b198601b440e86670cb215f43ba87a507921c7a41fc82b105a02d435586831052209c500842f0ada0b4441d43359052209c64980b500d220ac500882d07da19ac333866107d60f9c00d80d9154202c400f8335165a054c21786ab0ada1a0c2a08cb1107e349c69d85131a6520fe414882714024ae20e0c8271052070400987908ee71ce43b9483b99da01a467c8829104e199c3308cf5106f15042898cb0906b0ce411c41c1816a20a4413882b105a0fb433583eb03822a8406c844f2619070605a81c1089e070400480af0bcb095401f41c19052209c50084650381136e39c91e4866b209c41483ed07ce199c0aa8b2d00d220ac661806d003e179467c833519b10706413882907da0f9c3338155165a07dc034866107c206c441a8b9101c2037c6588c5f0a961a440e08063187a080c96141c187f220a4413882b198601b41f383d919a2179400e8c93181e101c92981c2816b1f4c26d80b50382005400985898cd620a4413866116fe19fc2568c9d1945070626d8827105219ac1f583ed016a036455086670cc20f9c1f0815503622cb45c88589002e070441acd0919b202c46a344db816a20a44138a0100064ae426d482f891e02022f2c59509c60ad40f6801f018e10fc42b88cd11cd1626413882907da0f9c3338155165a01a4335866108b2152c6498cb1003e038466c44db80d220a4413866b0cce004400784590a36)) (q (ReplayFast.packedGroup 6 0x39ec34b8e26a5cb1a1c33e5273a4e620b441383eb07b20a8435b84cd0e194b8e35b867ca5bf20b441383eb07b20a84263870c929b253435d92d491671cf445940fd87ea19841f085dd02ee143400180fd0efd4b763338661000e4b662a5850aa5834b0420052d5905a209c260870ca5a715344b152d188521aaa966c68b0cf94b2e01b80d8a5874b2446452b382ea01ac05252998b6e140a94ac6971c314a2e11f8228a50f1aec249846c929b253435d882d105620a4335866707d60f8433f86ab0dde1bb4356845909260954140527b8aa22dfa4a6c689129949ce416882725cd498e15d925981ae10ec06c43c983da246448b8839107a03141e4813ca4a7197432a85a30b3a4a22927c60f24870e140d752398c0617a290bc73f05e20b62909c0170831483e1c78286a41b092411551f980720d2c0aa4d5f8b3e165c2154d5d9aba357c33751f58e7a177c28651f188661aba8f7c2bb01b547ae0998040a3cb10cc21751df825216740aa51dda59249da891c55309fd41fe120822aa09f14446bf4eb1847a0c341154ea387ee000a74fc1df015939fe1c482b707dd34ce3ec87d10c0e346a698cd331a620fba6efcddf1bba0fba70dc47716fd384e39887650fad37b628987509bcf144c8274c3d8e7e0bac61e4de3a4c21e9a64ec5531939376e274842c9b97448c4054dc385e60b5a6e0c301083536f628e8d7e9b5b1a1412a844f0d5d369627f8da1886615342174d8d848208a2645c4531915352e2b692a1085e139c6a54d838d7a31b26bfc4770809352e2178ccb0896175264bc4b9192d351e3ec87cf070e200a69fc2250d65349e00280409a370e344014d118e061aca684c44f049610b421782290456156c38186b31a0b0d0c3d94cf7897233b6224842c996310b4658842e99bb1a0c222841899b314b42864cd58d261a548a545d58b9217543374cd1819602a2665c73d0a1d3326065807e998b09241144cc38d7a328a660c249062608aa65fc19b02e932f61b58934953f1af454f4cb9852a32d612282289967419428b91a8996313242be4caf82ee07c40ce866e994f1ecc3594ca58a2e13fa651c731081d32862298a1a993b0c1c08f4c97888210b2649c4450859324611881fc9917002c50d4c89888a10ba643c6830022286c20c85970c1619ba63cc6af0d560d34639c59b0f6531b61f8923898c7001c0204c5f8332006262ec26904013146064803e989708bc1154c49847e0842623c1cd014930f61b082d8986f1bdc38f4c2986c630a23f9c7310d7a1f643eb88130fe60fba61ac2f9047a382a614c36907dd30962d4810898371f1433e4c178c2a0e4c3bf4c0f852a08ec114449d893a1072606c47708012ffe17a894e97eb153c2a9907e972311dc28a8404971f47ec4484b8d853a08a25c1c4cd08591fc639887f10fad2dfe28a894696eb090c1144b53863a08b2596c73f063a0b6a595c31d25552c0e469891d0da52a7e1f887310b1925be35e83f31275258e28984fe8d9b1f6c38b86cc92b71a4420e495985e6253e39f836b05b1251e27f8941a3fa101249dc731242524d60ca817a92570654006810a924f1c7437b89188fab07a43ea45f9871217e2490c1e91b1902d61f880b4838307ac0e04915867e4a2a472c3f724e5192e2c7864a8ec3163c3b0458990421622466c3451c351e9e41187a68f4b208c3d2419183d206420c5c1e9031506360f4818c832707a40c94809903e2022405c81f1015201e40f8806817f07b405f40c183da03023d1c8230f451f9e41087e6818f07b406340c383da030a38dc8250e351c664128718827b07ac09e413983d604e209dc1eb02751fa641087e88fdb20843f647e590421f923f5c8210fd51c76412871c917b233445e48af919a22ba45fc92111c9221e490888690d322fc4344861917e2182424c8bf1091217e48a885e908f245442348ef926a23ba455c9351155242e4a7890a920b253c48248e1929e2382488c9631221243e4b7890e924724ac4a0485d9256217248ec947124d210e4ad88429237256449d46519246194248cc91d0ca1245e48d86509193246432848c7922e19421e7c8c9079d215e46383ce8e430fc48f941c783ce071a0e4c1e7039107160f381c4818b07b406244df89be1c82091c635024520760f8881c80ef01dc42b485583ea21523d0c1f50f4120be008882e8b230fdc2c840b183e602c223ec3f108f90de61c19284866b0de419a4a718026483a080c1ed0201299e41292d8946b0d1494c4a1b87e24962500c0132485036e0fa80da81b307d406c41ad83e206b220cc3f10831035e0fa80d6835707c40d541a983e206a20d7c1f1035d11b61fa846c83c707bc0f141df83de077a20bc3f1082d10761f8841c8a170fdc285450987ee1422283c3f70a0d27fe41291dc882b0fc420a442f87e610ba216c3f3085914361fb850c8a1f0fdc287447187ea11c20aac1f302a9053e0f9814e82a307cc0a849618e6647aa235c3f508d511be1fa846e929b1aec8fa48039052200a3d9c82b0f6507760f781dc83c307bc0f0481b904e206a400c82910011ffe41487fe8ffb20a43fe47fb90521fea41bc1f5106d146e0f9851a913b253c44e48cb879e194493188ca9297184c25148c191820f3a499c3cf119a232a481c1cd014d23b6266843091cf032404148e3839a05f246fc37d16fd) (q (ReplayFast.packedGroup 6 0x2c841be8cf118e23804416882b0d5610cc356822f109e3a4c721826903fa222c4218025015e0f841f5828301052f1e0348b2106fa33c46388e01105a20ac35584330d5a08bc4278e931c8609a40fe888b10860094446891d0cd6198423984a90da2016427182b50e3e24dc105804f01852c8e95d840280db390c5918bc700d92c8e5908e43053a01b2590c069105a20ac41383eb07ce389c5908b23051a4b9c34a8e99099a136c35686ab016e113c1708e8d045e096c2198e630cee1e5c182822323d2226474b92bb11652f1e4168827262d00de3358667006e31bc390845896472c84713882d104e1c4c2668e7a96430fac1ec82a1105a209c3878e2707d60f64150882d104e19dc936871300d220b441588270d2a3a649688794951b08bc356487f990a056c5c5406d809e35a2034c06900da19c441688270e1a21fc6b484cd25ee4b9a43fc06900da013c72147818ada143a036c05700d90a964278bc71d5901b63428c3910fe304c71a866b00d2198442784a300da3934338882d104e1c3c3868781000a4c141528ce918ae2c8c3638b21151a007c00e8c8d0d42301a591c8270ce220b4386870f054a19ac0348661109e128c4148b23151e007c00e8c8d0d42302262bcce907c20fac427828314b62b8c00f801d25d5304e1f383e107d60f6433a92b91b26213c726882d10521a4434680111ab237d41418e5306063a8c20682df1c92145c62b8c590d8e304a43fc06d109e01a433586610cb20f841ec8d371ba2396c2f4836d0b7a21fc34184a290ff20a40448c990f7221fa036c84f1c9a30e4034882d1052198432c83eb07c20f64239847700da38d4348868d00220a0c7298d3b1cb61f746ac85e906da37442de8cb70d9221ca6acc3e107d6213c348828300221a34338882d104e1c3c38680690cd6199c330865901060a94050808709a206542238ea30a8a105a69dc6730ce220a441387cf0fa234dc0b88086987319c441386731872015c41487d106d634de33883eb07ce0f841ec92071ba2386497b804d1ab121ae416882910d530e669b8683187134de3428d371a76350e0258d429a77213c69d87dd1bfb015c7264d3b80d2213c335866109520f841f5828b1052345c6114d378d02012c69d4c3b80ae396a61cc3eb07ce0f841ec8c3908f649fc23b8c39909e39ac23c8d36986311dc6324c2d863a04a2473c00511cd30ae4278ea704d2394a613d261122d233e21984029167144c20140f7832a021a034c8b301ee19cc338882d104e01a496a870f1c764b7c4678c1f8d26395a034c67125aa01a2462c00d0f0319d4001441391120802034c0f70ce619c4416882b104e01a438792df119e3a1420988c50f021dec61d48c5909e3a0413486851bf9104e32c866701ee19cc338882d104e01a438792df119e15e44278e810826198434186810d0a397c2a08e831bfa144c1348c2680d319c441688270e1e19cc07b867125be233c427877900d203dc339867125be233c13486930d0a3842034c6590cce03dc339867125be233c2bc8069082620b4413870d098e23142a791ec918b209c338882d0e1a19cc4148c2d186230e43628c1f08c61f3c61587b7118930e642787798d263aa2034c671105a209c3878829105a3a6c4158c3900d203dc3398671104e199c32c92df119e15e461787790e1a131c8f6c04f1af13a6e3428671105a209c34186810e1e198433380f70a82104c3398671109e20a432c92df1d3639ac7538513119e15e496b8caa919f20ac41386670cb2233a74dc67125be09a44f086931c21230e75482691c2122ce42783eb07c21a14141441381ee19c4413882d0e1a131c6b6804f1c91083e0ca810a80db01b4362806881ef104c33888c323da03dc45986750ce6199c32c83e707c20f641b684c11d360b642c0850b0d6a000c3b3820f060547b62ee846e918719c44618e9b905a209c4f092ac9187230c07b86590826118c33986670b02143a647cbd1177e044c56148c38ce24b52456c7b717b5104e33882e081ef19c407b82e081fb123c23640f781fa19d4339850b0006104c34086750ce6143c00185dd0a16199c330865907b2152c45691ed25ba03dc0f0812d09860c7446140fd81fa323c07e856d0ce222cc339882d104e0f841ec8e9b0ece14342ee836d25520c74956d2df0e1d03f633888b30cea19cc1f083d905b20b5c1b681270bba03f40bb800300f211ba74dc6751d36083c0014e9b8ce222cc33a884f0cd619841f383e107b20c0c74d831d25520db42ee92b9095a11ba74dc67505a2230a647c67507ce0f84348868d01660c0a646c82d105232343638c8e9a430fcc9124d17a55a34846fa826b1a2d3486134826d1a412536004894c978f3a6c23b8e72929b08fc10a484f929a10cc427494d905a20a41f583e1178e1a2405b86b70dde1bb424f828118e2253497792f180ae38ea977c3eb07ce0f841ec8697254f015c70c494d87d62f1c05b83e1105a20a434486b70dde1bb424f828118e225349734e7b8d2e39ea939c2df03fd2f1e416882b105219ac333867f0d5a1aac1178bc711be116412a86b7254e1bbc239826524e631946f786971bf949ce46f8e5f0d2e38825e3cbc708e625349398e6325db015c71a5273905620b433f86ad24e631c4117882925da099497c52ed929a4bac63280571c014bae6328df4a5cf) (ReplayFast.packedGroup 6 0x30b267cc23f007533d600981f103e648ea678ccbb080933a62a08a710a8532ee8fe8500996f19a40fa866303e600ec00580070a8532be3a0850a995b39dc34b8e24993f1bbc378838d193718443ff4c998b2e32363188088990f1cfc16c4c77875618bc0b981de98e30bcc16a4c6f8e7e0b5a62dc78d1a0930ee3638c3a98b3165c282857c98af15bc39c850a988b1804964921f24be1fac0c8835b04dd310e090815098770abc38e4c398c660ecc3c9881a986716a41a78154986316a40a84c2f8dfa19f2615c8010d7a30a66518802983f001c002877e982b0684609c00d0205302660a8138978f1a1410947578eae0e3433e86bd10012a4633a86ac91bf176c23748cd8e4622941db870c914b1c8c38848818c0a182c286484f810e020416080d8905b19740d1852d1057042c0828347246120a639186f0904f1afc248846c8493092418a822a806f00dc73f47f3806e352a3e9c0370fe51de601b8c868cdf00dc65745d5806e1752335c0371851199e01b87d28bf300dc2fc4659806e49e21f7c03725010fae01b88cc87c300dc94642e1806e49ba044c0370cdd01a61f78037806e022436083f500d248d2044c03700d220b44158089178e19dc96a82e1095e229444083e11c760fac72b87391c92196428188f90d56237421984268cb30f845e383eb1cae1ce47248677006e4b5471d882d104e1c3c96f854d0aa22a446d943eb806e2f1c33b83e125aa1a4c71d43e18ef200dc5e38677105a209c38792df05c2131c96a8089109e20a4333865907d60f8463882830e821cd439d85790cd6013c6b28d751af235b43ee854f185d19ae1f083eb109e00dc5e38677105a209c38792df18e20a0c17084c700d220ac35586ad0cd64b5446f8d17091e00440414779806e2f1c33b92d5109e3a0439d8778914b2f1c33b803705c2131c42788a51c9a013c6b848a5806e2f1c33b92d5114a38ec349873b1cad22965e38677105a209c387828d00d220ac356822f181209a413188a5111207f2604c82d006e2f1c33b88270e1e4b7c63882e1098e013c6a84c0790fe2fba335c66b07d64b2a5b9c15d16e52f1e01b83f500d22a3635f867c91af310c62287b7188122a62028871a576250a26dcb8f0a010a9646b84028113022474480370d7e4b52044ce5b006e1a5c71786bf25ee013c6bd406d847e08aa01bc4db00da00dc0448d43054a00dc0448069002200340078e731b5238544388a8d08022364419927303fe3abc16e88a8951b01a4416882b08661aaa438c069105a20ac54642a5806e0224036884f054a00444384b7d89522c8600884a293c3189c1d2929092c30fcc8f948c38a26251a43ac96d101521ce5be8be102b631da435cb31174a058c5cd4037806e01a4364c73f1a411986064803c89b7491401b43e78e42128a0e5c191020202de41c887c811301b443a81cb08ee0224364866b0cc2213c01b80b709461ed4414865907d60f84141886b18460f9c13488c309b6178c5908e0687cf072c435806d10ea11dc044866b0cc2213c01b80b709461ed441486591cae136c2f18b211c91072e044882b105a01a435683eb0d5600dc22783e70d92096c05b89e11ce1022601b80b700da4bb4415803710ea19ac330884f016e128c036882908ee02240e5886b8d9220ac41680690d5a0fac01b806d10ea11dc3ee89610cd6198442780b7094602243db822f0f6a20a432c83e1050621ac2f1873310e61da416e851113d6015c6fa496180d220b441586ab08661ab41178e0f18563192364c87518e247a43648961178e1f7434a8e2c978f19ac330884f006e02dc251806d08ee022441588290395258601b80b70d2a3882364d1e918e221d43358661109e00dc05b84a300d220b441586ab089e1ab43da806d1052199c32c89611ce239bc26d87dd0bc6150473485b7193232dc65d8cad0d921d246198a3518b525860368037016e01a4416882b0d561ab411784330cd6198442784a310ea47a423b89610cd619844278037016e128c034882d10561aac22787b500da20a432c8cfd19f2136c3ee85e319ea2c862db8c9892c311dc60688d11086009c012805712c21f747294961905a20ac4148c9b12c2327a43cc33b0b2a21e24b0c33b0b2a138c15a88798f4a1c7c37b895090eb01b44278dfc90e701a44b088a88813005c10a43d98a9a386a1bec95d0f810aa60028ea283971ddc64f4037806e01b434b92f0806f01b4335865907d60f9c1f083d9178e134401b86bd25ee4a9a01bc037187601b201bc87900d220b441586ab0d5a19ac32c8bc709a201b442788290cce0fac1f383e107b22c841be8c7111be0a7401b828307e21c840e58003014a005415481cd02aa015c6c98e531b66393467487dd026a2bc20e5c84f0cd6198425487b500da20a432c83e107b20db42f481af039621d4204887290f301a4416882b0d561ab45e3806d109e199c1f583e707c20f646048e1910f2301c0078255252d3026034884f18e2237c3908d16978f2f1c590c3d907ce0f841f58b211c31301e4278e2b00d220b441586ab08661ab411783eb07ce37bc12d826908a630c47104bc780d220b441586ad104e1c4c17082250cee1e5c5908c1f1c752c8602b806c952320ac4138a909187213c461406d978e01a40368b211c86237c0088c08978f390c5e38c07181301246974c0780d2))))) (q (q (q (ReplayFast.packedGroup 6 0x86c334865b185a33f418f8d3d1242160462c842d04661c2c1d28b1c924307cc58a842f0aae34aa119c1f503e608141838b01142207bc5628b5d15ea08940218c2f1a4a2c4c11980dd0a3a039469c8018846707d40f98a11040a0c1c58081ef158a2d7457a822515b60ac40218ccf07ca07c41ef83e907ae341c00981071a2a0b341198b0502b6341c0098cc703de07c41ef83e91a1e24840ba837706f60b341408c10860f08141828c4b03e607bc18281291a160c1c1028c2f1a4a484c11f80130412333c6838135004e2bf442180e51be9484e0f981ef060a04a46858c2f1a4a0f940fa83df07d20f5c68a9213199e001c683922d14222b149038115162a02e458980e503fe222c46e8c05811a3014681522d81c2037c1525213985e34941eb83e907ca0f7c68a81f303de0c140948d0b0036006444c88dd1086009c0898c0519d3340c0278d1e980b07d40f780a7095e347c21380571a56130c696489983e207cc44588d118090c1e0f781f3172a043c56d4205985e34941f281f503de0f7c1f483d703e634641028043199e0c1c68380131a2a08c45288b9515b62d7444c8223060a043c0948d0a913307c40f98899112a4aec4448c05880607fc28882dd020d2d760fa81ef19d10c1e0fa81f3040a010c6678d19185e349433483e50cc60f5c06e8019060e2ff4602868524260cac35887a916b9484e6029207040a07d40f98043185e037400c8d2503de04ac05c8b130a3a039469ccd3905e62bf205cc6690cc602e2903c1f303de2b140f88177162e05746874c05840a07d40f98043199e346461780dd003219a40f7866301c2037c09a8d0b0256481c00e8c050d2e150c2b68d2aa40f19a40fa866314fe29ac179854a97fb07d40f98bfd16020074537430781ba30bc692866903de198c0f983050252342c18381351a7a1cec16b82f316bb152c69c851d1625081668c800107ca07bc1ef81f316ba341c10283050252342c1838d3d0e760b5c10483030d0214fc3d491fd8f2e313e37c86aa840b08bc0fa81ef03e608145088ac5189e33a61468091014a340a627cc2f1a4a0f941ef83e907ae313c66780091a2a088c44c88952576222420180e503fd313e01392a3044508161178c2f1a4a19a41f281ef07be198c1f483d703e6038406f82a51a2a00241028209199e313c09a8ce91a1604ac2b686971a552d761f283e90026001c12d4b23803630bc69283e503ea07c41f481f3144e2ab400e8b4d23da0a348f98305044a096c68c80130412088c6838b5d1132038c59151f383e607c455681ef167204a45b0810f1a1547b60f881ef167207d48f68a26985f0f940fa81ef03e20fa40f980170016004400a8d07199e30bc5138b39155a04d400e8d0b169a04a412d822523db02948fe8b56985f002c0088ccf07ae0fa41f283df002e34548f6822f046230bc68c51ed8016004466780151a0e47b409a91f2a3fb024468151f383e607bc0088d0b025233f419086951a7947b60058011002e19a432d83e503ea07bc0f883e903e6284456d8ac504b630b4685808d02b2340c68780a7014a05dc1128d1f1602015c08a8d2d162a387e23485dd08c639c42bd4c2f800219a434186af0d6208a4115831f1a0a1cd46174df9826a33f202fc3e503de07c41ef83e907ae07cc02f80170022005468a825b1a0e333c68c8231169a2e5456d8159026a037c6878d0b17f605d4166812880bf19a41f281ef03e20f7c33183e907ae07cc93f8e1f19d6003c0068df904b6365c1188b4d172a2b6c0ac813501c2374c6da8c0502ee02e4095405d83ea07c402e805f144d47a639f83610fa138ae2758e2a9d5f0d1419e822a9d5b003c13e82189d530bc420d4ea786be01a274dc1cd11c605d474cc6090efd0a26227842c850b0a141ee82889d2f0f8c1ed833d042e084434582869d270b1415c80a88b070ad4271871e8aff160c32a857e9d1b0fdc1f983f50c62134433285789d130fcc1fa84e709a11e8e19d87a29d0b18ec0f145698e823a2416d922d075607842b48e849d131d041d88d3b03c23a16317850e9d0719dc740c22d04560b5c16d83a905720d1417780689cff167c2cb842e84f71594218427584f609d4034427984e609e40344e7b89fe39ce8fe84029ce3130c2364e6f88621c4438986bd187139ae964889a9cd31afc263846c9cc71c041134e5f864608b272dc55109fd395e43088d89ca708fc00486851b1a085c4a68e4d84560ebc19e80369c931a4410b4e43868208aa71dc3b90c76078271ac607100138be10482289c5b09041a1822a9c570aec05080d69c4f144c67847cd8c5a1f3440d4e21a5621f6439888029c2b18dc708c3b31035256e23680170d22256c23792130b3e18ac30184e70111383e21684310ccf18a43334e07a5861fa2700c6130efd37f64218df591a2100a6f7c60f0efd37460048251042d36ce2cb85809b53002411f8d749af70a741164d719ae200926bcc60b011135d610a8389042d12ae2bb812c894f12ac32f84a6989300246244d7190922362425c841109535b621c84009ad313ac06c4d65869604a26acc135004d354612582288ccf16643334d4b8c0a12926a1c33f1a6d34ee1d881270c6a078a69bc2bf070601a2697c51d0805348612086b09a2f21844804cf983ea07cc67c4cfd9a3230b46854cf9801233e2616c1ef03e6) (ReplayFast.packedGroup 6 0xf941ef83e907ae017c66b8d971b0e071400e8233031a191c2fb85fb054a054c1bb82ad011e02340ac80c3016e062a047ccd7003a0f941f481ef172a023c5ef418d840a003c006800500be071411981ef03e221f40c6817717be05846c0487d840a003c006800500be071411981ef03e206340bb81591b0108ce66b801d07ca07bc0f883e903e62ce45a6825b046608940948b61021e35f2119c1f103de2ce40fa80a504662d5a0c6c205001a001402f8cd7038a00741f2800f07d230bc0f7818d172a023e12d86690cb60f940fa81ef07be0fa41eb81f3011e08940948bc11afa044c5ee83071a8a029c6c9805300ae360470f8d9a860f013c6c8408f83ea07bc0528bad011e35120c6cd9707be0f941f483d71b0e07d40f781f10cda198c04681591a8a0634053887d115623bc1838c6504ca0dec156808508c6128c6cd86c300ae09ba183c3e503ea07c41ef83e907ae11cc26e80851b260a0c02b86c3090907160f781f103e62ab45628159038908ce0488d44838b07c4102800d00be07bc6c08177038a17746cd80571b2107160f881ef040a003402f8d8102ea05dc0f98aad185e365c334865b0cc6367c2a18b130bf6144c0c6855512d208cc0e285e284671ed43e48b1b06fe1fa20e2c1f303de2b1404681ef040a003402f81f51a8a039626380a680bf08140068c2f0cd2196c0fa81ef03e219b433181f300be2ab4562808d02b203940e282331aba374c18380a71b6a38cc02b8e610bba130c7338e5d0af6154458a40e583e607bc02f8ac503e22ab4617820502b2003400780e51b9205dc4908b130a2a22e4702492183de07c40bb86690cc6150c45cc5dd1bfe072602b8df281cb07cc0f7805f158a07c45568c2f040a0564002800d0cd2198c0728cdf02ee22e458981c90a8522e628a8cf303931774677805719cd03960f981ef00be2b140f88aad040a0564046892102ee05d456d85fb01ca2bf41668b01073e22e41bd82ad032221dc43e92e91072072432080c2917307cc0f7805f158a2bf4102800d001e0b34580839f03e22ab40ac808d07ae2b84100807b11162c4442184dd004e1f541178627163a22e43e64adb8806234446c884310c2009c07582b106ee07e4570807b162217fc26e8a59832202dc061492183e607bc02f8ac503e22ab4617820502b20234006800f000219a41ef866307d2248452c8b130806150c2a588d111b21ccc4218861004e03ac11781f915c21a0433e86af0dae0a0a52cc1f503de07cc02f8ac503e22ab40ac808d1a9a029405383df07ae14442fd851d0a2a37946ee87330a1a29640c8837f16361f241b64a5983e621f441c81010e062c62490c1f303de2b140f88aad040a0034582839906e6248428885fb0a3a14540c88de51bba21dc3998caf25d222ec16d81c906ba189c3da8c3916392486334866303e62c4c20188d910c203ac16e9274860f07cc0f88aad03de04ac09480b9162603941668afc846707cc0f78ac503e22ab40ba8b0502b6374a0e2c1f303de2b140f88aad02ee2c5c0ae8dd280bf07146178205000a33ac09a8db5185a017a0e2c20503ea07c4007800504660c1c06f80e108062364419820104ca02140e2801d03ea07bc0f8892119a6029c673805300ae337c677846302ed24860278ce691730f941ef873b05ae0c0c44cc6810f521ac2183c205001e00140e2801d11320c1c616832119c61a5467d489983e207bc59c86690cb607d466d811116f2023466980a719ce014c02b8cdf19de387c0bb488784ca0802183c1f103de2ce40f9812916c2043c66d41c584660f940f781f107d207cc9168b39169a096c10d8307044a04a45b0810f065e0e7c18488b9110e02346d880530389225639a82d6860f07c40f78b3903ea02945ab809119a604d46168d4884670f940fa81ef03e20fa40f98ce1026a00746d5812904662ce45a6825b044a02941838b56846707cc0f78ce1026a36ac094801d07ca07d41f480df04662fec5dc825b044a029461f83078122353a119c1f303de04a41f281f107d230b4166825b02ea30045ca815b1b9108160fa81ef112a29040f88b39040a0c1c5e0823315b62e541128bad014a023c681489583de07c444a835102ea05946874895924208cc0fa81f1112a289c539830701be2ff45374895924208cc6178d2507ca0f7c1f483d716ba2b6c44c8d19040a47cc5918305199e088c00488951822345244cc23315b624846178d2507ca07d41ef83e907ae07cc44c8ccf19f2010c68a922d23da08948f948999242226411981ef03e604d46024921913208cc0f781f31a0e001c6678b23124229646258c059a1604ac2a68c04989704446024a599a0e001c6678b23060e07d45378a7314b22ff61668a6a94b3001c6678c2f1a4a004c0f881f305ba041c2888a591ae2100a52cc3d707d20f941ef8d1503ea07e41408a58913308cc6178d2503ea07c40f988db23ce22641178adb0086289c6678205060e248410d8bfd14e637e468384030a220b34083489991ba236c1198c2f1a4a0f941ef83e907ae22646838c111a2a00246678b23026a342c61682049823479c444840301c607fa44cc3e507be0fa41eb80131132345256dc1f503e608bc00e8043199d08ce0f881f304662ab2490c1ef03e20d440ad81751a1d08ce102830703e62c040fa8a1103de2b145ae8af5240e)) (q (ReplayFast.packedGroup 6 0xf241a983590fbe0c2c5aacb8902b62fb2185cc270eea07d40f281f110460cec2ca87a5129225444aa93070dee24cc67188d719d2056c3128623037228c45c08b8506160a9c385879316a933a60fa81ef1492160c1538beb0e022eca671c1f503de33840ad8a490b06135c5f586ff17c533860fa81f11462160c26b8b870dfe2e023efc35b0cc60f7c3da880103de07c466d8b8b0fbe392a66dc15b0c022fba613c1ef03e207cc567815b1565235e411833b0b2a309c3d243c983ea07bc0f281f103e62f4c53b8c8516da2c3c64188210c020cec2ca87a512a2254c37b858319021bfc63d862509ae247a060c66307be1ed440081f503de07940f881f307fe207c66b8cd317a629dc6428b6d161e189c3008cdb056a0ac41538c811806235c35286a70e06320c63a8c7b0b2a007c270809312320f2441c81810181336e0f88b6d0cc60f7c3da8801190a18041bf81ef17a6189c1d281f3161e07d453b881f03ca336c4998977101a3384640877719061a8c63a84e10b26232a670c1e5126624e40fa858314ed336e0f78bd30c4e07cc58781f514ee207c0f283370676300c64186a51902138c354871f18ea24dc2c9891e99af07bc0f887bd0f72301a669c1ef03e21edc5b9cb7317b1333e6ec8d0f08f6378216ac31f0e760b5c39d831f101e1e5c1a4822b063e1cec40787970d7a333c1b382d51af61a7c35282450cfa1c34034927d07ea0fcc33684d0999f0c7c656c73b05b50b561b091e9071a0b5264cc33d06551fc630287f098b33f1c625c6971f8530fe21684310866153473d4c2f86be0b62616c1e903da079c50e803516713046314857a9813154408c4c0582de300630481ae97fb330c40d4bfb824e18d40ef4bdd81ae349c06c453b8a6a14ec0444bc1891a11ba5dcc42f09ce10c25cac72f25c92de61c882b705012dde39b86b90fb12d8623784e508e12d7635c87310fde1f5a5abc00b082d2c86042807f0c0a2c825a6c3dd07aa05cc1b64b238a2a100c46a88fd16212c7631d881a96370bcc39a8770893b004424e4b1985b20cf416d4b178d82351a58ac3a70432350c7054b1389ca1cf4440873d199632642864b118a2a1402580c56b08612bf635f847095b721744474a898b6e02e628092150f81025e18882e905a9016e02d809701712a1e22286830d5d025e0fa81ef014e0294266829d012d2a0e12086ae94a30214542828281731d9402dc0b900b607d40f8882f1511023613681fc80b72a1c541841f0172118c33481f503e219b45288081000a116402d8a6b083e10e4669804f01192a262638a50950f131c05c4a8583ea07c40078080950702e426380b9150613046b14a838172013c2608e3894df29bc022804d1a1d29be68180471a9902e653780b8950300340824a6f83ea07c41ef83e90d76119c02e8a51010a0204007828280b7016c02f40b987ea02e4198c681066102e605c81f503de029c528ca5119d102e62368473017207d40f781f10b5620bc0538a6e94fb14546784a6f94d6389c728804f1ae529ae334865b0cda198c6ae804f1c6529a63ee88fe94a301240228d56944f19b43318c6d0cfa19fc256405d83ea07bc053405b83ea07c402e8a7d00b62dda508c1f503de22e626180a6910b1f7428e82df0ea1220e34c870c90fb1304236487b8462319205cc0b903ea07bc0f8887d10f622e40298049142222144414a1187ca0f7c1f483d71a62177468748838cd207d40f883df0cda0fa441788830506124c35d80811ce2001422c805f1422374c2ee8e66942324842ee8e7d087233ca490cdd70872337a45cc87d10f602e433481f503e20f7c33683e91c8e17746e780471a3e20bc71988b911060a0c24986bb010239c40028459011a017a441c1f503de07c44418084917317746e780471a3e07d40f881ef110b003c040888388c6029a43ec0b9009a013c6e785dd1c8d21ee05c8d6b1aae17740298d4c817302e43b2c7650ecf015c0288d568ecb38fc0278d6687871a5c68c40b98cd207d40f7866d014e062c02c84cd0786015c7238e391d461c8400284591c6602e467343c380b219a43368e8b1cee3a8c39080051cc2116467780b98872017a04bc0970171062e0c6818a860f08cc71f80531bb108ce02a820580ae373a0e2c7a90ed5063602b80491a59062e68f804b1c7d02e61f283df07d20f5c05bd2951c71025e02b8cac811f1a5c73b408d9c7210e4673405f8cd207d40f781f10cc607cc6178205001e003402f8a271422290404680e101be29fc535854b0ebe1d943b38743150a2a1c19d859506fe180404780b9150605740c88de310f5023e0fa81ef148207cc50881f1144e04ac54081111b5636d4916822f0d6102360fa81ef00be29040f98a1103e2289c102800d185e0f5c04680970172023c53f8d7d0bf6163c09480b7031a07140e38d810c4e05d40c58a88838b07d40f78a4103e205645134193907a4c820c6c883110a487c41e8193078604e20c5c7930f9902de1dd83bd1812064a04bc1f503de29040f88a2702ee2a0c0ae8d80811f017c102800d07ca0f7c1eb83e9001e361c0028cd7011e08c46c5822f0452025c14e8d44812f08140068306811f07d40f78a4103e628440878a6f07ca0fa4528825b044a029453480971a8902360fa81ef148207cc508812b150204446be405f840a0014006800f185e) (q (ReplayFast.packedGroup 6 0x4540b48163037206dc0f781f11352060c5a483750bea20840fa8a1d03e62a8c05e866907ca079448f8651122e25a445092b511c21fa43a181bb1672007c21f83f9037a2d1c35287b3008633fc40792b0837b1d0c0f781f303e22a8c334866306761d1409e9209167d06ee3a181b903de07c44d48183169207d450e81f315460f941ef86a30d4e2d1c597833b0e8e00741588835166a04f40fb80dd060506e60f781f303e22a8c2c9859516721a8c5a341b7822a07bc060816902c607c44d4818316920dd441081f5143a07cc55180bd03ca190426b84e1167a2ce437f87030d460ffc5998b4707360a9c19d8dca83274ad44188192830b203c334865b07be198c2bc873d0fae0614286416189c613845ea86a31791045606081ef03e204540b08b368313202c61b8972830f0f7c33186bd1c4106163aa8802822b059c060c1ef03e203045e98115190206141d283a107fe1c04620418583e203045b681ef17a6278c08a8c81030621fc1bf860103e62c3c1458c830b2a0cec1cf81f514ee02f40f2818507fe189c405897512ee247c49984d7054e31ec3818c40830b07d453b81ef17a6079438086ff188231ec153862509ae232a0c1c3df0cc630aa08ac1f301822c3c1458c830b2a0cec1cf81f116da07d453b81ef17a607941ef866307d20ad427181b710fe20044018115030a0ddc1bd8183030e313460c9315003a300c1018282822b278c0f78bd303e20e9408a83fe830b06e427182b511960f3c0c2818904164bf408081b5027106e615a81b8836f0ad42ca833b06fe06dc0dcc1bf037a06e41e7820b25fa0d4a0dbc37f0c02138c15a85950676232c32881bb036e20c4080818103810a2e1cf80c113c607cc58781f116da07d453b81ef17a602f433483e503ca0f7c33187e305160cdc19783331806318462686a50f1632041ff84e30c4e202440187b30d5221fc3ba8c750c02164c4f0480983e62c3c0f88b6d03de2f4c0f287430ebe1d7463e887f0bf6163c703439f8182278c0f78bd3017a07c41ef8663103e208466683ff10fe1f1c614428b81820e7c3f1880903e62c3c0f88b6d03ea29dc0f78bd3017a07941ef866307d20f3c93b932104164bf425992c9113a31d447a8c03003a1d8463e88c1100621fc35186010b1208e464081f709c61b1c0638c1900b20a2a47ac0c1073e1f8c40488f4873f278c0f78bd303e20e941cf83ff0f1631823f1c1f101822db40f78bd307be198c1bb837f189a1f8c43f48f583e62c3c0f88b6d03ea29dc0f283cf09661aa463a44b3a5fa082c2c984b291831d0c3ad887f0c021fa2404c1f514ee0ac415a8c030d4a3202403c1ef066e1aa45cb45598cd20f940f7897712d620243ba87b30e861d6c2ac47898cd2196c1f283d70f122ff43d9439583de27340f8839507362f0c0afc78b07fd04ee19b82b1003a0f3c09d820b02bd1f8e3ae88028b5f07bc0ad81f514920dcc33487911a0a336c5f787430fd216bc4b3478b8cd2196c1eb878b17fa34123f0c115100516be37b85828ab31fa45f744b3803e13840c9c13d02bf060406340c182be030209dc01d0562064c09e40c183e2030409d8b8a86171ddc404413b83e2198c1ef8801100626cc66141158cb60f5c3e3853f17f903060f781f116860e640fa8a31184e1f6c1ba80c117120cec2ca8115256204ec15382b516b21c045c3413b8fb64ac419d882103e207d451881ef1686079449988c111ea24e44588ce1243a2e1c37f870117022d64312809309661a5c148411583e207bc05e865b07ae3aac08a881b07fe07bc0f88b430c4e20840fa8a3103ca04ec5c382b509c624cc46589550fc61e9a09dc1ef03e22d0c313882103ea28c40f2880b12e225d44bb926112661e9c15387e316b2247c38184d71701045641081f103ea28c405e81ef03ca1dd43d2894912aa25b449982a7056a2d645c38701100e0ffa089c2db0f261642060c7db184e030495880bd1d5607c40fa8a3103de044c5c386c50d8e21cc5a8811519fe007c00e8b7b0d522d3a08ac1f50cda198c0f981150d52114c905803a822b07d41ef83e903e6010c01e825516c9044e0f881f5146207cc35286a3169e010c00e8cfe81831f6c334865b07ca0f5c060881b0f661af439887d6818307bc0f88b43184e02f40f9878b0f122d8c097810f101e371205ec65b03de07c41eb81f30f6a030440d830b0f161e2409780bd02760d6c613811302b62e145b181151b61044e0f781f3025e2f0c5f481131b6104ee0f781f3025e198c1ef87b510022f4c6428c7f18c204546dd87dd0f5236fa05ec7b50cb60f5c40d87750cc60f7c40081ef03ca07cc2d785bb0b6a0f243ef8b73104202f40ae8aab191e2f442c589171216156205ec82103de07cc09781f503ca07c459b8a2516be2dac087832f073e162c2ac8dbb121a24243f092b51182231c05e813a879307bc0f88b668617030433183df0f6a20040f781f106160f245b3c16902c61eec5a443c98f6a196c1eb881b0eea07d40f88b7107922aac0ae8a2509c6135c5b786ff16cd0f261e487de97db07d40f78a3f056a2f525b8c1ef03e22f5c0ae8b7096e707bc0f88b72955707d40f78a3f09c6135c5ea86ff17991f7e0f781f103e62aac0ae8ac2879316d42d781e511ad0d4e080818102710c2e3da865b07ae030440d87750cc60f7c40081ef03e2) (ReplayFast.packedGroup 6 0x28a40e08dea812b0f7c1f481110506030402181ef03e205e40fa8663012a20046f58185022606243dd87b714f5062653c87bd1541044e0c38185008607bc0f881791bd6198c1ef88010cb60f5c40d873b0225061e336866307ea0fc425141138182010c0f781f102f2378433481f50cc607cc0c38de50fba28cc50c8cf5022636042a280e1152d061e1f283df0cda198c1f483d70d1e19f435f8dd9094616dc6ef852f0ed21e242834185808607bc0f881791bd6198c1ef8801018237840fa898d14ee2a6c3dc87dd153a379439a868f05e631c43c5876a812b04441ef83e9050602540c381890d8211c436080c103ea263402181ef03e205e41f283df0cc60fa41eb880f098237a46eb818512762a64401854f0fae1cf46ef4095822206f41ef83e9050603040f781f102f2010c04a800f1b9e19a40fa81f10cda0c1c027882f1a9a374c5088353124211645394095812a187c3da8111037a0f7c1f4828300b2030402181ef03e205e433181c71bb21b0471081bb0bee0dcc0c885c5121e21da0ddcdd907ea0e6430f87b5039606ec0fa81f107be198c2fa87e11465072e0fa81f107be198c1ba836f1466288c1798802838f07bc0f88179008608120e0c09507321ed40de8059008617dc1b9819110ee045645d835c822306f402c80c1008607bc0f88179012a19a432d81f503e6282452b8a61143e0e6430f81150bee0dcc0c887b510ee4ba448781c70b86043408884f914be061c407857c837b030402181ef03e205e46e78de103ea0f7c336866307d2343c143826b037a12a46678a5a837b07bc0f88179008603041f483df050e37846e78d0f04d607d452b8a61022a1ed450f83730bee025430f839908b606ee2e28913117a0d7208ac1f507be198c4008deb0f762992060c04303de07c40bc80c10466376423986bf08dd03060f781f102f2010c6f08dcf03ea0304132826904d637246878101801e01fa060c04303de07c40bc8dcf018207bc0f88179008637846e7809503ea0f7c1f481bd050e01644178dd30376337c0e5861f0516116c04581151422375c6b688d3114e247413186d30da2070408088311225072e02181ef03e205e40dd8cdf1bc207d41f483df037a0a1c4178dd300b2373c334866d009e35345088dd7124211646b68b7b11a6247436986d10c02072c1b98c7483770fa41ef81bd050e0a0c0dd807b06a707d40f98255007506f60f781f102f2010c6e7835303790176263805c86a707d40f781f100b220bc03f800500be22e4145c04f1a99017e6e986690cda248422c805e822b07d40f78114838317d43dd85c48377010c0f781f102f2373c0dd81bd8092343a0ddc1f503e20f7c1f48a50837307d41ef86630f6a1eec4008a8e836f1a043d486aa83071a043d486ac812b02540c483f5030506260f781f102f2010c6e780c180ae376204ac0bd012902ae05587bb0f722fc2055c8ad17a502560f781f102f2010c6f58de101821f746f280950d8e196c1ef83e907ae02ac0db8bd313822e6c5d587b703122f6a0dbc65b03de0f7c1f483d70f761ee44e68ba517662fc40c4c81b0e0e0622055c1ef03e205e40218deb1bc203043ee8de5012a1b1c32d81f507be0fa41eb81b90f761ee44e68a49174a2fc4055881b036e2f8a0dcc1ef03e205e40218deb1bc203043ee8de5012a1b1c32d81f507be0fa41eb8bd3138228fc5cd87b701562f6c5e6881b036f1c140c4c72f0cfa1a3c14140c183de07c40bc80431bd6198c1ef8801012a03045f78bd90f7a0dcc5fc8189036e0d5c6e741b783de07d40db8a4c831307cc0f78ad513a20cbc19d8bc50f162fda055c28d03ea07bc2578188812b010c0f781f102f207d41ef8663012a20046f581b903762fbc5ec8a4d0f7a2fe438086ff015606245da41bb83de198c1ef80951002010c0f881791bd606e46f0865b07ae1f746f281bd17a627043db81bb17b506f632d81ef07ae1eec3dc89cd17e206ee40d86f90a7d06e65ea8beb0f762fca04ac187012a030402181ef03e205e41ef866303e61af40dc80ab15a2273c5f981bb100502ae0f786ff138e060c5f240958182010c0f781f102f206e40c384af03ea07bc0de8701015635340e08a4d012a2ed20e0c1f503de0f7c3318803038202544be8182838326f466141bd83de2fcc3e381bc831302ac0c441bd8cc60f7c0f78bf31006273c0f98ad103e206ee0dd8755177a041c06f8d8083731f6c05e4115851a0292060c1f103de010c0bc80c1022a2d220c4c0951a99045633183df10021af440181f103de26a40f98aa303761d5459a8b3f020e038c6c040c183de07c45a18b3702f2010c3ed87bb1bd602f635e873f0fad010e0fa81ef03e202f4060811502d2058c50e8043168a0ad427181b9037a0ffc1cd8188837b06e40f880c1022a05a40fa81ef02c628740218b4509c620944d481e507be198c0de8583126e247c2fa85f116922cfc40088030f8e1d520dfd2c90fd506f60f881ef135207cc551858b0b2a2d043c48b46837307c4060811502c605a40f789a907be198c0dc837506de2d2459a880303771d8c3ab41b9822a03040b4816303de07c430e83ff0c362cf43858b33072e07cc55189a90c322d043c48b47067607d450e8043168a06de27182b503ca4872021c0c1022a058c0b481ef03e2010c30e861b07fe1bfc59e40438182)))) (q (q (ReplayFast.packedGroup 6 0x192c33e8759179d02ae0f781f5147e07945ea8bed09c6031a00ec1ef179207d451f8595104600740558b9281c7040407180c2825f1ddc3d14095818604040b381ef03ea28fc080804303e202545f682ad054e21ac5d586e317961374380813c812b030c0f781f1166e17dc0fa8a3f00ca04043ef833b1046010c36181e5012a0ffc097813d09ba138c26b8bcb17aa2f3437186df0e0621ac5b98bab06f61fac1d191dc827b040406181ef03e20ffc097861d166e17dc03287df0b2a208c02186c303ca0f7c331891f12d216245b987ff0d721cfc3ec412f87be198c3da87ff19a502ae0f781f5147e079435380aa81c3007c27080c78326194204ac0c303de07c459b85f703ea28fc03281010fbe165441180430d86079404a8723015704445ea40958202030c02181ef0c821b0c04a871d0e462f5204ac1ef0c362f342da81f1166e17dc4e086c307be198c49792c90b122dcc3ff826304090196061810100861b0c0fa81ef03ca07c40f980e102ba17dc0b18a3f158627045eb80650d521a945e4816117aa2fb42c9882514ce24dc259891f065e18740af835c80cb030c08080e102ba07bc0b18bd7138207cc56181f5147e17dc02186c303e22e4c00e80650e861a1c5ae80bb012a0ffc5b98cd306fe1fb467f8965107a1d845e7875f176e037c6d381c3196d019608080c301c2058c0f981ef02ba2b0c0fa8a3f003a0ac45eb89c100861b0c33483e503e21ecc0b0813d018e0164031806510d62f2c37586db144e2dcc3c187870f0a1cdc0558c8f025e371209ec1ef03ea28fc334816103e62b0c00e82b1066e198c428820b107a238449b87610e3a2f3c5ea86a31792164c21f928f027904ee2bb842e81c3040406180e101c707bc0f88167166d0386061816b0201030e0f880c316da04040f781651685030e08080430d8607d40f780e1184e056c524813b02b2038c1de8359072a0dbc2ca80c306ee336c2c4896512ce20f441c81c1027a060402680be83830404070815b03de07d45248c270276056407183bd00861b0c1ac80c319b60ddc2c4896909662f7c4b386f7003a2e5c3538a670a0d030e08080e1184e056c09d815901c60e541b7859503de07c41cd83ff072e2ecc1aa81f514920dcc02186c303ca1c0428384e3038221ac3758be100ca17fc0e38937041623c448f80c3090a12c43858be2838f07d40f78a6714910706271806304de497c497871c82b307d40f7810101c2056c524804303e22094410850717de1b7c3708be1010a0194663413b83ea07bc08080e102b6292415382b51766141c38081f503de0404070815b14920ad4283804303e20ab443586e317c201943708cdb06ee1b7436b89cd06e6309c36183e507be4ac405585891a8225a413e855508164abc33e80dd17761cd418140e383de0404070815b139a0dcc61381e503e20f7c33180e30c7e19142c5858f0b2a164c5f48be706de2f7c3c4880707fe24cc2ac87b519ae1d6c3ff40e383de0404070815b139a309c02186c303e2038c197833b06662f0c1b78bbb0f160ffc09d837719b6335c2c4896902b218845f4878d038216bc283415983ea07bc08080e102b629240f2891f09c60704283413b808619a41ef86630f221d745bb87fe81c707d40f7810101c2056c5248373184e010c36181e503e2215c4999277079e22ac47786f712d6487c25980e30276056413888cb19b617fc43986df038e141a138c10101c2056c0f781f514920dcc02186c30c7a1c74283827106ee1fac05586ff0e0221bc5f1427183ea07bc08080e102b629241b98c2700861b0c0f886e10dbe21ac5f0806304e20fb4916848682b30794070837324ee038c42b86f7107207d40f7810102b6292402186c303e2030c031806510d621cc37181130a0d038e0fa81ef020203840ad8a4906e6010c36181f109ba138c43985070dbe1b8c1bb886b00c63112070c10103de05645e940bb8cb60f5c1d0881a812b07bc0f8810100862d7431280bb02ba27041cf83ff0c3a207c0fa8a3f0bee1f7c3a181e503e61d6c3ae8107179e2edc2c780e10666025205dc1010c4a1f7c0218b5d0e861b0c0fa81ef03ca07c40f989ab144a2cdc1cf861f07fe207c1d2875b0eba041c5b48b5b0be2163c19980e3012b369c2de85bb1b36147c35d8095120e497468392b5119202ec09e43a583de07c459b83a50c3e2dcc66985f50c4e1f92312c04316ba1d0c08086c303de07c40b1816913520e7c1ff87bd0c3a0e6c3128b4906ea1f9c313c87512bd18960f781f303e22a8c3ad875d020e2cfc59a80e31b4d141e0f781f1170e056c5f543a18e5e4b8a1cfc65b07ae206c1ccc6b717290dbe080836f19050dde08081ef03e2301a1b7c1ef03e22d521aec10103de07c46308bbf02ba2d7a1abc67f0e461aaa1a9c80f0fb10816385820484c71ae43728c1a84671c2c95842058cfe1ae4391924903961f14376410183de07c40bc81011b9d072e35b87230e1d071e15a84e32436044a0e0c723008506f62638afc83771cec0dcc6b7249106262638470830b1cec9244113856a1c72088c2b509c6249a080c049008607bc0f881791a1e0c1c060c6bb012b124c237404383de07c40bc8043037a025413281f51bc2373c13481011b9102561ef83e902220a0c04a81bd08e62a1204ac0c1008607bc0f8817903ea025453a8a8b0372) (q (ReplayFast.packedGroup 6 0x27ac46c823110663b2c62e8ec486fb0df47f644918cfe3f7a21fc1f303e2041c6a243c9901e10fa1bdc43904620a921bbc49101110ace1bb82b30d2e19cc16b926706360f241bd84b309ad0f2633982d706360c44933880f129e0d8421f83c900a63eea1bec269202d0dee1a8831b0ce2135c1bd901920064074260846d250e11c423990170b5610143ee837d11a5135e338836d07ba121c1508491074613041cf84710e2a205c2f344b38a220dec80c851d12563e52258cf950a3a4062243c3dd07060e14031c6750ce211b40318084887f176c10280c109222c5a205d2312466167421543ff89824a1a1e4cd571fd201a4260872924410ef633883bc86ef0acc33986710d2e0ddc407894f05ae0c6c1d184c124421c5439482a086ef19c405d8697077a13e4339837705ae499c18883510792144428983a5200e003426081090216209c23882892462065432a85e687db040c91e810a879319c41e484c1079f11b423884730b5633c21e4c671200e3fa433f900504d21f7405c85ab08de11cc5818404878b247446943bd9f8e3f3c260846d08e211cc2d58e26874b144c28a8f9887473fa41d0c0531f6d0dde34b90252016144c1ba42b38ce63f541598fdd05ae0dec1bb439f89822c021bdc6730ce217740e08b610a1e131469d855d0cdd0ace7ea8fe11f8602ec7d0877506f60acc7f243738b560dca159cd530ce20acc1cdcfd9072f130423683959c1e11c2159c5130ce6154427f867f11f223ec47b8fdf10ca247444491e712360b5c13487dd080610143a683050d9e07f426c811d056621e21bdcfd5129e0dde0298fb286eb130461f437388e611ba1b8c3a71d4d0dbe0f588d686bb1a3c58a4359801a20b21aac01d0fa50cde19f8e9686670014330401f8b2a007a197c6bb17810c2e3478b1a85631d0428742ad8b2a1e8a07bc00d01ed025e39a809684e31adc452426f8682310a131c6b71199082e3428d20840b1b0446f41c78e6e488a0e0c3f71169064e300858880cf1a2c033418187622fea0b5c68b1d5905a61dc8b1c82cf0ee4742416599f2394a0b1c59b18b505861a78c3082bf0eb43e6415d8b4e47e20adc74105b505663a082d880ef183c03b413d89d6035a097c3910227183440041118e461ab2080c68f05fa084a070c31d01c2038e75782d681c30c7416b82db07020c0a06fc5ed0ca617aa063c2950459030e194822c81771cec19082d681571cd43b740958c0e1ffa033c00f04fa0852032c2b9075e0894150406389d64962021c43b01ad007e19d87a4803b07bc0f880430d860404061801d02c605a403183ff0176007c31e86410c362cf40328b4906ea1fac4b386f703e207d40f78a1d0dfe044c5a2406583de07c4080806307fe030c00e816902c6010c05d801f0b66190431e806503e62a8c19d81f5143a26a441186c303ca025435c87c504c619f459d86e710d60214033848511e6347c1aa80aa812b0f7c3318094817707bc0f8816302d226a41ef86630f6a0f2404ac39f0ffd007e0f781f10202018c1ff8065018600740b181f302d22a8c2ca81f5143a208c02186c303ca02541dd83971666031c00f8b490fd625a448f84e30e022d1200fc04300ca208c08080c3003a058c0b481ef03e607c45518595012a0eec03183ff018e037c4578355077e07d450e86c303ca007c48c86f701c22cec07180bb10d5038e033826e81c3007c36181ef03e20382063c1ef03e226a41ef86630bea17cc2f88b4916762cfc36c82630eaa1ffa04ac1ef03e2040403280c3003a058c0f98169154616540fa8a1d1046010c36180951272031c4358371055a037c32385f50be62d2459d80e18dbe1c745a240df92d61b0c0f781e503e219443f5801f1691031e0f881f503de28740f280c70ca213742718b3b0dc62d12063c1ef03e2031a04ac0650202030c00e816303de07cc0f8816915460cec0fa8a1d1046010c0f280ab10d60254063c5f50be62d243758b3a812b04040f881ef018600740b481e500ca208c0b181f5143a07cc551833b015621ac2ca80430d8602545a480bb8dc204445a240ab86e20ab4499409580ca0404061801d02c607bc0f981f102d22a8c19d859503ea287441180430d8607941ba87eb126625a415a82ad123e2d1443584dd0dc62cea031c0650202030c00e816303de07cc0f8816915460cec2ca81f5143a208c02186c303ca1ef430e839b00c62d242fa83750fd625a44b5891f1266137427182ad16762d14371886a80c700741cd80c30c3a1ef4032810102c607bc0f981f102d22a8c19d81f5143a208c02181e500c617cc59d86df0dd62d1443582b506e2372a031c0430202030c00e816302d2007c1cd861d0f7a01940f781f303e22a8c2ca882303ca231c4b6830a803f07c40fa81ef143a13742718b3b0dbe2d1200ec0651046030c08080430d8607d40f781e503e21f7c2ca833b012a1d0c3438b5d01c605742fb8a3f138202ec1ff861d003a007c27080e10156247c1e282ad12d21fb443586e116e5007606181ef03e2040402180950d0e2d74071815d138202ec1ff861d03ea28fc2fb874300ca1f7c2ca882303ca007426e891f12a604ba00ec0c30202038c0ae81ef03e2010c04a868716ba270405d83ff0c3a07d451f85f700ca1f7c19d859510461b0c5e5801d01561b8c36a886b06f6018c59280df176e) (ReplayFast.packedGroup 6 0x19cc2b5842f08621a7435087950e1608a2058c8c5016117ae7f484878d263fca058c20f0ce617ac33f8487041e02c409b478990c203aa3c3c8370d651d8e0cd80688e3b22043b184a2816302c438e4783a0021a4c809477b8c0e1fea0d1c5e90caa18a496c40b18ce6056407082d70dd6068c1ba82df01611d66158850d0b2e152c329858081630c5c18686730ce232e41b883e100d20d841c18777010a1d64002824b01aa1dec3c182b1016230e444180408f0719d4338815f0e1a1a645ee925302a11dee268862b0c620ac23bbc3f908e622044f584a3045e1d8e332872709da329a3acc67101b220dc32b84eb10361c32243c20f0ce6121c2f5d0070d2617aa243c20f026e19fc243464784fe09dc03444878e3a19cc0ac82d7061a1bac18b81a306ea1d5c3ac8361090e11cc20288d911aa20cc4918647253d1d6665c80688eaf401434990208c8f22141348ff486eb3e443498f9a834735dc3498d62826f083c09b83750eae191c1fc81a28c8f40647ca8647201a19fc80b8d7f11b220cc1be929e8c8f35ac28fc671072d0dd633a92b906ea147c8088f990ce603847d586470cfe407a323c67308ee2dfc2a985eb8dd6408a2c2d0130b723efa28fc3f90a3e068e00686730dd61d1416b830d0b0a113c2259233107e040c0d185408b0b10bc21686310afa165c323451f86ea1d5c33f867301c217ac2c2851f1f523e1c20289eb0eb2235411788f7124608ac3b1874e8bd719fc339877705be17ac46c88d510c223f407584ff026a15342a986eb0bee3b3a2f5c2df080a100c219842f0a9a13fc47b88590bd603ac002824b23d51dde7c98f971afe235447e84ff0aa61bac7cd47638ce6038418f8fad0ef613fa3b0c40508e621f22f5c85905be03ac2f581351d951d7665d84028b0b19cc16f8584826f083c339813720061a4c375901a826f231409b475b901e1e5a372c8d511fa396a209c413080a185e46c8833040217fe1348fe8882719c4239846f0b56140447f88f70d96104a21ad2bb23f61b9209bc20f0eae0fe42a381370ce619fc21a8f931f223e5c6bf88d511fa396c2c2c0e11f0d10d6310867301c219fc33984352002401423b875b16fd10d616f867f0dce20cc94f82650bfe10d42c245ff8dce2184076817f01d61a4c5bf84ff08e617fc47b808523ce246c201874f084613641b78c530c2e13ac2684137841e1d5c33980e10ce204dc7c88f870aa213fc47b91e7080a100c2398433087211b43ae8ebe826f0fe42a38671026e401c7d5855116fe13fc23988f708da479c201843308723b343aec005049608a4020870302c21aca09bc673026e1d6e37584848eb3479c2f584048b0b40142a88fa8890b12147d285532011121634985511f5910d6373855110664a7c1348fa2826f0b7c33f845b0ce22dfc27f8c5508e623dc2bf846f10b2479c48d85eb0eea304407680eb08061d3c8028fa90b0a17fc09b84350f4a121447789508eaf186c3388d4f072e1c7638e8fc68d3f203c115869f0f2d1d1618e82d68e3b1a4c7e886730dd502e63ee80b88df31a743cc46eb863e0b5a373c90111b21b9627f842508051b867e785131f951b7e21c84028b9b173423746dd8896158421746d78f3e1d3a36ac6030c1611ba325c00d24890e6e0ca80551f7d083e107839b0c961b3e34a85888cc31a542a686751fc210bc219840311aa248c33082df25723e32363c0551f6519863bd874e8c97404c30ec0571fe50ffe809901b09fe23dc8f38d7f0cfe40821cdc61d041e0e6c325869507fd10fe2888d730a3a10fa328c675200e147495c8f9087ff144433886410ce6354c7f08fd90a2613047ee882708e2142c2e983fe8c9719c43208d772046402432585130982406c413856507ff156c044439b8c3a083c1cd83ff0a9a1a54325c6710c8235dc80484c1104e11c4215844b0d320224316870c87ff0e6c32886950ce219046bb9023201213041ff882708e240842e985db0112192c81346518ce21a54804901b098211c423685ab08e6250427e439b8ce2354c1cd464b8ff6156c6af87dd19551876107861c8c8f167441f46458c521602320c4b7091611b231fc133004d18f633a90230a3a4ae47cd461d8d2e16d22fac675087516d63498fe28b5f3f0c34a8fd0840b176c1028b1308e1083e33f820e8567180c044420f8b5e0acc339861b041e187428885f50ce6189c02b85b51fd9189e02b8fe88c3b083c2c4861d0c4a16ce23b8d7f11a6224c02b8d571fd23fb42b585b30c3f01547da461da002403c7f5900d04d215ac30f420f841e1874310d01100ae3fc230ec5890c3a1884312c0571fdd18866bf88d511fa015c02a85011f6a16dc4a78ff48c3b40048078feb04d2187427f854d0c3f17dc764823123ca054a30ec67511ee222494f92b91f25186e7e480571f8917de227842e8beb144480085b52019083e2888513074a40440068055041e3ef22f8d1e50805117e95d91fb080a117c28045ed80aa16dc7e045498866113c15282311d91151e2a4865d0a8d17ae16f888912364a7c3658dec8b6b15ac28545b38ce6142c28786030b56175c23084af0856357c22480888b5f0acc2c54593840215643a8458f8fba1b4a2c5c6970b133f5402b8fda8ab3248c44745558d2e3f8228fcfa708ee3ea2283cfdb1fca3f7c26ec5b709af11dc71344b3880a))) (q (ReplayFast.packedGroup 6 0x14043308584887f10fc2178431177204b422584bf03c619bc2e78088887f19c41b6842f08622ee422584bf0922173404443ff896217dc16e830307ba0f7c1c5838d07120e0421784311772112c06c80850922189430d42219952302c63382210efa3f8a1dec67525720ef42a682dd0ce612c430b86cf0eb60c0c1a28349067a4aac2838695087e0ffc201879708661acc37f842c8eb70e2c1c082db1a7605d2367c3bd0ce61d841e983db06920cf416d836d0a9a1d6c36783fe8ec315341de861709620b7433a867306060f741c5838907020b6c0b18003000a096c3abc5e7087e11cc201808508661e1a312c6750ce619c40018cf7000a03640428b2108e61f5c25985068c2f3f2c7e48fcd1c363e2a1dec6752572107c1de854d05ba19c4258843f0ec1179e202843f91b2235441988fd040213fc1be43bd877a3f2a1ffc3ff087e406a283cfe10a0e3f72248c4bf06ed09ee1c48282834702c40d1827a890b06542f441a38cea4ae40d14413868e167491841a38826068c41084910d261a7a0d1c67f03450dd60f881f500fd068e16e8375090a0dd416e81a31f9e407c8088d7f11b220cc10082691fe1131633986711f923f347e88477080a235402a89231f621d443ee8fd3101e22da0d1c375098a179c18f81a28bcf1e0c02b85ea898b0b741ba8693098a179c312900e8bcf179c2c9c7dd0b261d447f58943257635fa2f3d01500ae3fd2043c38b0712021c2f3458b90e22212262cfc91f9a3f4423b82d5080a3f4c46a87dd12461d421bac41305ba19c42628375200e358c102858a86eb19d495c83748b2709a42c943758d26104c1ba902309230c7c0ad838109210dd634984c5082619c4757830307ba0f7c1c5838907020814031815b08e60c7c2028375204e235449188850ead179e1ee838b0712036403f44c588260b743388fcf1a9e3f1c7e682051fa61f743a8893f12ba19c46a782051fa63f3c33986931fa20c7c0ad8351104a16ac238846f0a1a143c262859706ed16ce4238890886b11b431585e68827104c46284b0882719fc20982dd086a12167e39001200a185c6bf4435918a104c33980e1086a4064808901f1f3212147d54435882619cc07085b3086a20de80680571fd910d633980e105ba10d47d387a380ae3e8a21ac6930ce6396c21a88f71122250c8f381ff0e9e100c3d1822f0f3e10cc18f87971cc61aca41ac5b714d116ce7e58fc91f9a3e2c7cf848588ee49ea209c67f0cea4ae42098fcf200e406416e86731f3203843738fab0d2621844198551090a03b41008b7f060605fc132847307c6018a209c5b3200640147e382dd082517fe0298fbe8b6719d495c85b28b271f742c945b38ce603843498491090b19cc1ee838b07120e0403182db08e60c7c80d8375090a2dfa248ceaf06050f2672d84391ce509ee058827b079214442d984911f8e401c80085ff0cfe40122ffc4770bfe47d402a8fb68bff0b7480587dd0bfe207a248c697092120963ee87c0892316cc2888fc31fc23f6c24886c788ee20948fa86c6904b0b747f287dd1046207e10086d3123a22322d9c6730a22142c28686290ce2171c2d98fd91ac61a5440f90088b671444339850b0a1a18a42e386970ce2354c349881f1fc50f26058827b09f20f247e38fd9200e209433f9001200a1a542d99008904b358c16e8671040a19fc2c5d00b200a1f743a88fe9128a09a495f43c98b1609ec33f80b105ba312c34b8fdf1fc219cc3498fe307923f943ee8751128a1c764198823040109ee38e827b104a1a5c7ee48258a2615523adc6730eb51c7633f871c904709a47ea471d8162209462c871d104620c6313900090470b744114825904a3f84416c697200d20960588c5905ba209438e48278d2e4022412c82308264012411c697086a3f7c7ea889118b91c767ee820f8d2e400a09bc6971f8d02c610780b10cfe231409b443f8a26408a13dd0070a26400a09bc4b104f61c7413d84b107f210fc28886730a1604dc2864821a00e14747c8469fa04614747cd41a38ce61a7a09bc67302b20b5c186813702c619742cc81a28c7b3e2428e8fbc89170edc3cb4087810e13c403f427b896210fc338863d0f8a09ec1bb846f08da171c25a808886ef122c1bb427b897e09ea40fc55d0c820222328c24b045518f633986eb0c7a1a4c32844b1874a12c2404c3a70fc11fb633987ec889b1134217480785be40423f6c55b1cfe142a3f3c47116c232323f1c3131aca08aa3f0c3a904591f7e32986550a951f4e32f86650a951f3640787ce8f7b0d040a847b981020e3c04147598a161ef428741a38346091439486b283470e9c034837106c2068a322c3b503c504de33980e10dd619143ac40b1826e083c05887b9001a1f7c3e6855b0aca15b42b587d28fbf07cc0f881028fa733dc684835901111f36339850b08622ee4287852d1cfe18ac1f7808903e6040a3dcc67f041e02c409b87b90e391f1e15d80d88f2310a4688471d87f21a7433982d7061a1e4438e88810d42128c272842c8f230fe43e28791195e0ac43dec6030a951e4633a8003000a19cc16b8159074e0c343c886630cda1ef23e2c55b089610ba3dcc3f90ce61ee424588810f7a32bc73f854a8f7b0fe42b2855b0a96022402d850c8f7319c443e47a3a04235fc809479199ee32e406c806907c21e2e1c180848d3b) (q (ReplayFast.packedGroup 6 0x35fa5a3c241042d2d0e34991a089071afc2414b3f898e250259dc72f0f521da259cc05323052c6e0298b1a966f014c0268fe8966b015482c4b2584aa019a58ec73b15192c6e02a917c962f1a5434b906e962b22449394b138fde1bb2587c27d14e12c06179816a95fb1c8c3574aab8d2a465a4a9c72312a5250628a846d08e211cc2d5894095431fbc3b84a9d8d820e52530c04d14c125064a08b10953704d408e4a9980ae2a5e0258f44951f1a548974a8b84820852511c72f14452a160248f1e9503345c27f43fd80a20ff2248c513092129ee02b90d08cc316ec3304a798b72457253bc4330462054a534c2df14d129d60268a7380a63faa511c7a914461dac306854294cf130c21846e185ba1b82532c4cd171a254c353842c94c3014c7ea4a5f80ae410a382c79d0e0a10c252dc0532269295e0258f3694a344bc02990b8929b33e44a64a3380ae28c60288fd49453013c8974a278e5e288a46bc8d71f712896027909494471ea43b74a1f8d2a463a4f1c72f0f521e524a4c949215927864f0805700a23f124f0c8df1f91274638186ae89831afc260412f8f5208643b7812f0ed5273e3609234929b36a4945823f129a08ac10b82b7075e3abc03449c78d2a25a24d5c057219d25de14486fb1b5925d6029912e92e71334144496b9b1a090410b8e4d042925a602b90b292a7133414e8e6f1af524be4979130872f1afc1cb494980ae42a249dc0d300d1038624c80e09267204c3e845ed826a17b2497c05722a9249e2b588ec924319fc8c0491f8cfe3dc248dc67f2381246628e905a922f04d407548578cfe215a489c67f0d02407a486c473080113061cb84c1119b016c23844cb8cfe233225dc4cb09760222485c571099610c2484c4331705241e0318f2491eb05fc07648f3811215c4478c4c9086123862f0846e91bf013c88248d7809e431a466c6812391232e33f91b8918f012479e48c18a2a22da28fc1350a3d22f6026804f218922ee1c887d0917303240404233846617da45bc4cd187d22d62a688ec9163015c86248af8d023e62456c3af05410e5650883949157240446c849086e710141b98500914f1a048dd48a5834a041a449c6812305220e225855f085d11362af844c872b39c4261839490ff145c280487d8756077a43cc057219121de2a888c290eb4354439c05721851b3e34186ce852322c4148486f83d207ac073486b8cfe21aa41cc057107121ae340916690af1a048cd47838cfe1e0a428c67f0d02429a423c67f0d0241e241ec67f21c920e633f868123a5208e34090e69043092c5c647918cfe3e023c4c63903bd1e1e33f868121d51e0e34091da8efb144c72d477780761e8402047598a2a1d623b0c67f1e9d1d7663489388eb744cc1368f448eb3144c82f46e78a2a1b9a3abc3af0e1d1c7634b90b28dff013c89846e58bc211c2370c7db103d1b3e340867f23691b1e027912a8d43014c895469f819201fa34ec7dd1bd91986289875c8c7b00f401d8433045e3192312c3290455187e28981528c370b7c28b85ec8c2f2e3c93945ed81d62b6c93945e7887234ba2e6c515080516be21c85130b09164e21c85150b0b1b9420145498b3a053a28fc2df0a3a03ac72b84048a0f053401d44a1857601a21dec5130a2a41b21cfc3b503bd08862639286829b05340a885a7007d068e2cb85428163194c32e857a80c702c40d182210cfe018a1bec22f05490386250808880c703841be80630a220ef433985110a160bb43ad863d00aa0e7a031c06301c11316315923880c70fe41be838907160f7c1ee8eaf0fda0b7433982ed0d3a1d642b2823300c6186c67b877701b202121fec0570c3d0e7e7f580531f710dde02b8fc880c70ddc031437d9d5e19d495c830281c319fc07042338512092c114822b02c61e42070c39f01c23abc16e86750bea000c00684b106060f741c5838d07120e04283842f08622ee421986a101b2100c1148b21010a2354119817b08e623f41fe837d0a0217b426245078ce60e0416d838907160f7433a8003001a12c42fa82dd0a9a058c2f3875708e61a840428d6908591316806900f1fd609a410084bf912212ce95d91fb09233694201439f9d5e19d43388003001a0c0c1ef839681c33f34370839f1f920b7433a86730bea000c760800d1afe03847c588d91f3e04d43c4439f9a9e147a110c1a3016219fc110439b8ada10ba110c2210ce60e7c288850b0ad615b41de85af0bea0e6a1ffc19502090e6e33985110a16104c1ff86950d3e404c006839b02090ffe2888fe11fbe1b1c7ed43bd8ce6142c2ad85650ada143433885c70bea104c1de83df03e20f945408302877b0ddc04484b508d90e7e110839f09220b742fa83bd0d2a12cc2b583fe8967404c767902108ee08c44f543bd844217d41cf849105ba3f7c7ed84770779124616e86731f863f3c34a8fd10ad6142c28786031a3613121cfc22105ba0e7c2fa8671098211b423983bc873f3f0c34a839f1fa10ffe1ff842e887f15342fb43ff88660ef420182a511b220cc10083ff0a9208c423b8eca844319d495c822087ff208c7ef43bd880a12cc46c871d1fbd08861fc83bd05ba19cc2a384b107fe0f4c1ed83e5068a0d1c1a4833d05b61e64110843f09224aac28386952042408c7e88593204d1246258842f0866186c20188d911aa20cc47e820106fa) (ReplayFast.packedGroup 6 0x69e1aa8c3b01a61c040148cbb0716069a654c9bb0005069e1aa8c3b0e0200a40698cbb034e0e4c0398035195132ee1a081e503ce01a41d789bd000532a665485a30bea000c20c83f70a8532a60f38417195232ec63889c99392000a65dc51b195d32a62fa80030cf61dc261dc1a903560f7432f80d686ab1c041a081ed03ce30ec654851b035206ac52383dd070a0e4c1c5860f0c1228fc5268a3d148a31d4524874b09f61eec75283551d4132a661d81ed03ce202c51c87010682046c00380f101e632ec0328a3b04ba28fc1c283e1035e32a43098a429977079c0f68a3d147228dc1088cb783f2014c6e34c67800a319a655c1f91c0532a60f681e7148a11cc01c82431482105c1fd8d5b051e387242ac6f309f63a72405c701071e202c42a8c3b800a2b5e0f681e718cd25c6714828f1add215632483cb078e07b40f381a9180206bc06e80f101e6292430a8a3d148a29343a58971147e0e9c1b687b510a925c63a5864907960f1c3dd8855a56e1fa2380c1eb03da079c502870110170e3c03888550cbe06ba380c1ed03ce07ac502811b0c9e0f341e583c10c86079400d8abd19522b0c12e8abf00ca0ebc15d82a11576086c186806907260e2c56a8ac103f208d444e8c491b8e25c4498835b101630ec3808ad69953079c0f581ed140a264c1c282cd194e01ac001485580e22152653c1a9249e001c0844bfb80e62fea64ccc8f01ad010e06480d30085323e15d8712991b05bc3048c85903a000a641c03b067e114a640c76d0a1231c450940438762078432b80428e031c045684c7f8c2a200a5fbc4f717ed31f60f681e70c2618245218a4918f70fec27d8e6498eb146c0d586090a1131c66388e651b3a14747504c7198e2365428b8e6c98e3144c28a8da28b7b07e42de4c6792fa000a630c3f12405316e2178e3697e71cd41798bf28237316c72a811b1b5e0c7434a8e1698b7046c1908dae9277034c49d82ff00d1114e1c78069057e114a62cc2bf241d305616082c5042124ee60a893a970b35540228d1c88a70b0401d411b823639141828b851b1e2d54431885916c6144428a85171c62393c005868d08a649c25c2c007170a000c1fa8e3d00a220846aa4b859c2e2e4c569c6971c6d2ace3428b8490df07ac0f38ad31581046e08d83f705a103fe16687e701fe05ea0bcc38b0efd046e55982dd1b1e1d040f581e903ce0c14437885b10ca316c0bc850b0fce153428d85cb023631646d78127154505e662d82a91a3a05e42ee804b1c7931661c58c5882f3316c6c78ab305ba21bc42d8865059a0fdc0f581e7060a0ac42a6811b1b5e10ec093817918bb0e2c6f74c5b87ee316a559c3f71566316e6e6804708763472559c15907ee253c72c8c5b156605cc55c8002956707ac0f481e503da079c15887e71872146c2cb8a0315462acc69d86350c1a03440444c5b82b21d0461781710fce183c62ccc1f1d45310e2958bf0957307ac0f481ed03ce2a8c0148a1c956f0d046214ab383d607a45598ab70f6e2ae262ac7351d01314e18882e705ad314614d8e5e976b19ec16b82d9067e0f824bbc2410c491e161f986850bee25dc5da87850cf9313608181090c1e06ba625c73505b1311613a8378988716749794c4181f205422dec5bd216242bc2db90ac8b7b44842de85bb223930fe00b8e48986f455c89e847f1e9529e653c9165217616f48aa4a7994f216ec2db90b894f329e486047e78e82143236ac6d50fcd30c61728311180530ae179868f042530a62b78c27864204c2612c15b1932056260dd23f023d3066608913f2286145c8224c119822379c8254c118a3a14548b04c0b861e0d1c0944c0782ea0ec416d4789814a1e240544c038e820b5a5fec615035d2fee30981ae97f303c40d64bf78592035a5f9c35d05b12fc6399850c97df0ebc15e806897db1bf46c647ff8cfe1c8c37886ed072218343ff4beb8e6614bc28547e78b2e1f9a3e6c6bd0f992fa630185970c5202225f3d2510d5d199e333927097cb1ea43cc4be3984a1dba5f0c33d06861daa5efc05521652f765d5912c97b706540bb4667883a199c2864bd9a4e210642cb8d7897af11246ed86aa97ab205c3cb46d78dae1ac25e9c051225d2466289891897a30c141114bcd8e7648a22c7c4c7079d03ee23f858e80f301e407d8e0080c7016403148f3910623ca5afc00f16bd273e1fa89ce840b1b041024b7b8d0a2dea0e2c68103892cee3408b3a978b1ce437541118cfe0442320c6bf0c812f0e0028c50872f0e5c8814bc1832a05d25dfc6951ee92ef60279102977701240228fe8976f065408146e5898e1b923e7c7ef0f9d2436219890c976b095422786b097671a4c88f4bab8d2644da5cdc69321f925ae342896a8afb166c2be4b9780a644e25cac69522592e4e1f982d097171a145c4c3f515192e1e1f98cc291e733dc4794b8584aa2e06004821696f700044b543979be60e5a5bbc0471e912dce1fa8002838b1cbc0e24b718d26463a5b7c055225d2db6349910a96d71a5c8784b6980a645f25b3c7db16cd0dce48088d90a260dca5b3c2650de9238636088e08dcb1b043724b658d2a46f25b1c1e903d603a25b0c69721712d7e10b8219047a09e214cc325053208b25add17d16b3012c7ac4b5583ce07ac08b4b498b6e2d225a8cb3f20112d3e34a918486df13641b74b499976)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd0409081ed0302077c329862f0c7620740d581af01e203cc1c7838507261424958926909022dcc6248915000625fc4c689850b7a2602240c0390762048402181df0c72076c0f28073015105e61718e0904ce34d2039c12106820ec4019807303b6033c04e806907c20e2c2904073806604841a083b102da01cc03484a1019e14840f180f10ca605e2039c16d02420d041d883dd0716065c290826f013a199406b404380720ec40f280430682048403980c901a61d8c0ed40738072010c0908341000a0ec408d81e503da01cc0ef816d0336065421d898700d2053415f82b9130209744c140738072010c0908341000a0ec40f281ed0caa18bc31c86350f7a065407880f30342076c28480690876478c33a89891d26262c4c68985056e086427d897f19562602021c00503d607b402180c912f2000a021c03907620794240807101a601cc2df806903360e4c0f085f50c5e18e4235804303d619e44cf89a5132e269c4d086f50d96117474745bf823600e424080d30b7e01c469d8005076207ac19e833f04221c040018ea307e6268c4cb899513361d2c0fc82a11bf6380c18a83130aa22fd4840474b932e09744cc4701933a000a2dfc3b102da0f8418781da8903001401c83b1023607ac0f281ed190600ec504833f00ca282c12e8a0f02da0f8471d81e1058e18e4389435583d62bac5728ae915c62b8422e84211ce9063e0f5825d160a2b6457d8b0d161202d60fc875c807307ac05a81e7007200140c74039807200242404039823600e405a81e703d61d2c2df8abd06aa063a2dfc38f05010d560f381eb03da28140158abb005a2b14003800b03ca006c171880b0b7e067c1c2838b158605f4560825d03f22afc6c287011c562b4456484f706aa2b2c5f48acd08561d762108dfa86ab07b40f381eb140a0fec28a8ac71c0617741aa45bf83d6079c0f68a05005a2b140038c1f1c0216fa3a5c1ed03ce07ac05a8a0502360f741608abd0902002c003802d183e202c7008ac50b7f183c56383fb159512060f381eb016a063e4c98002816b00e408d80b5000e06540cc80f101e61d2c0c785bf09011d2e05a800715ad1c061e683cb09be1d7411c45bf80060fd41f8835489430ebc250435589e2129205ac0b5182e16fc0198029016a0d5438088ef0e96305410882170d16483a477c1e70c1e23ba3a5c3550b7e00d401480b5007232840f3874b11df1dfc1c78ca88e97146c3098609033e14243a5885585820a023a5c1e717462e745cf8ba518f62e82380c3550b7e02d41a08039023607940f3838b036238040a88319059a0c740348e9b05820aec1648ba9173e2e645d386f30d8b1b144b843558b7e00d40198029016a0d0408d82650e020e2c0bc81b11c02183c0a88b57252607940f3880b06320b3403482bb06a91c062df802900721d2c2df80b502361dfc700860f09010d56482835507f61c0208ac11512bd1d2e9208c2e8b7f02d428d83410072046c0f681e70b7e28ec42a819f071e0e141c9838b14721d2c2d1927490df08d473587ea8e97079c0f6897d0006079c0f68a3d149a29143a5800b001200bc171880b146e07e46c28e091c1a14543438e030e661dc22e1c6490c861eec27d85c290ab0ebc0f381ed148e07943bf8e011d322fbc034860f0c2a290c5248a4b056e29146578a4d0d8a21522dfc0b50a36046c0f681e710de16fc520803115ad16fe3bf860f1c0210cc5ab85be90df0e3c1c28a3904ba28fa2dfc1e703da291c3bf8e990c1e29142848c7c866b1a0435841a7874e0caa05ac00515ae00e41a080b5034e066c08d81e503ce034c1f08069075e10ec4e0825d1379069e0028c3a816b07b40f3807118cd00e60f681e7034e00e405a8335000a03240528a39051a0adc1c78cba866b00e405a818f03da079c0d4838f147226ec663418f83ce001c0788ca915ae0e3c160807100661dcc140868b042d02d601c81a703d607b40f38993140a2af403880cf071e063c0d44039834e07ac0f681e704ca00e41c580b51326281406482d1035102d61c580f117f206a430988e68073069c01c800501922b5a01cc1a702360cd401c881d035603cc56b80d1006a12045b980b480730cd408d860f0c2616fc0d28481007116fe309860f066a046c0f681e70a3631d4240897d148a291c001800b006231f4520448184ca079c0148033006a084420b880b090227241fd89c5000512064e18002866b069c08d81eb03da079c5028ac1019e2594561825d157e0ebc715886f0902183c3098acb066a2b1a240c1e703d6264c642433583ce07ac1c98ad513261b2c19a895f12ce243c4778c8508e6079c0f5839315aa2b2432786490c860694304846b159e11743dd8d990b7e1454240486f83ce07ac56481ed140a07945fd8c01035e01a4563846b159e183c30a834308ba1db44378e9492cb0e146534905979209745d6480b9a46099c6fb4701979e09745d84521a4ce08a41954355975e09745e542e384d209ac68940398c9a19241e583c703da079c0d481af01ba03c407986130c2a28f45228a43149a1b2c3a5833512ca493448282e30a4207e41fd8a370072290205ac6130356129407980b4834f202c3808355006600a40d380f10422046c0f38ca9199a26e465b89be999b1c041aa8cc78052000a0d3c70106aa00a4405811b034e097c61dc1e71951) (ReplayFast.packedGroup 6 0x193c1e683cb0782190c38f892d127225b4634880d0d2a08da01cc02d005e07a40f683b10242078c32a826f000e00e403b804392f6000a01cc02d02420ec40f186390cae059c0398039086600b409083b103c6195413780071a7618e4218802f03d207b45178a2b084200fc6b0802f023607a40f680650496010c5104077806a26b40014073805a01cc03b83b1024218e40f1407783d200bc0f3802d03da28740198b2f01a630b403b801b013a07a40f38b2f0c9e19341e683cb046e228445f84250879027610d88ad043e2cca039c07300ef07a40f3802f005a01dc5a0851b03ce07a44d492b880ef0ec40908d3b03c626c432a92b904dd01ce2a68431005a00bc0f481e700e630b459e84211ac2013c08d40738a9a10c40168341005e07a40f281ed076204840f1816703b61954317826f126a4ae44db897b136626bc01a80d3135a01a43358421070e3a1c3db89b480870a3c711403997ee3262016c11b005e00e40f481eb03ce2a8c69d8ab1005a2644001402d83d207ac0f68a030c9e193400d8009000a00ac0168bf7154a2ab40218aa702f219fc357404397ee2ad41608285027a1b0c55784df084224dc45f843c807307a40f5802f03da280c0f38aa31322046c04f8aaf0072049c0e68003156200b4556842b0842014c6ea403983d207ac0178039154e07b450181e715460274554825f023500e60f481eb03da00bc50180c900720f6c0394039805e07a40f581e7154607b4501809d019e0ec44c881e500d20e0c1c4800300561482017c02f00720ec408d81eb03ca01dc19e838b00d20b3405a82c1035e00e41d880770716079419e8069016a0b2406784a1058200bc021811b03d600240038c1f1c02194c30a81e30de60c7424040b581ae00bc01c838b03d607b408d82cd0762079419e8069066e114c05a40d7805e00e4021838b180a07ac0f68a17067a19241e383c10012001c60f82cd060606a430a8a0f0e86055c50c87bb022a1fa203bc02f008600e408d8649079a0f2c1e381eb03da006c03b80d70436312407883850726063c0798979141a28245078a0714320b8c0fc8c8d046a285c44d87bb037d03ce0c780f301e20e141ed8039076202742908127039a06020c7c0f1070a035c03b802f023607ac0f68225031d03ce0788393070a0f7403b80d71892086c017811b03d607b40798065031f02d401581b081e700e469d802f0086046c32483cd07960f1c0f581ed00361ddc0008c8d0b7a28345048a0f142e281c50c82e303f21eec43740f180ee035c624802f008600e41d8811b03d6079460281ab01e634ec0788069048606bc0058007183e0984329865d0c1e18540f1850906520aec3d982c9005a1a0435740f187620f8c19f831301e103ce021802f04ba00e40d580d7076207940e680f3067e2e32079c06904860a4c29040d7805e010c01c83b101e6035c0c781ab04ba0734934418f81ae03cc03b802f008600e41d8811b03d607b41c2839324d2049c0e6818112f2323400182d10016002440e860f0a120aea0c0c077005e010c01c811b03d6027404f81b10002002c004802b103a00b4307861308560604646846b06a906060f5818f03022bca06bc077005e010c01c83b1023607ac0f68d3b09f60f741c28393115a02d406b865703c205bc2de8009036116f65fb80d70f4204f4278846b08561bcc0bc835489f700e469d80f300ee00bc02183b1023607ac0f28c05035601a40d7800b0012001c60f8e010c1e185428482bb09420b24379848182f22b745718af10d8a2bb215dc1eb03da285c5048a0f142a284c50c817909f631c43dd8b5d1d4906be38081af05760cde15c803a84c300e4021802f0356301403b811b03d607940f6800b0012001c60f8e010c1e1854284876d18e2284c5738b0b094200b40c040f380ee00bc0218039023607ac0f683e307b60d0c19f8c0501e634ec3bb800b000e307c32f860f0c2a035c64040f3835603ca12ec1a9000e31320d5c16d194d03ce60280f3013a027c0f581ab03631c040d7c74b000506ae0f5800b0012001c60f802d1c02183c30a846b0eda06ac4058181160a2c1c1fd8b0a83572bac56f8ae515de2b845718ae708ba1d241fd91b0830307ac405825d15ee2bd41fd8af881e707ac0f68a0904c2283a078c1e30ca6195c60f80d7007502d65058a0904ba283a03bc02f008600e41d881e5071e01cc22981e500720ec4021802f071e01cc05a8c0503d607b403482c1142e19241e38009000e01dc60f82850352284c30a86c302ae05b450c9269141e1eec3f5812712be285448785c2816b0e3c03482b716e901ce1f1828100120cda017c04300720ec40f28341024203cc0b680f124d200bc1c7806904860adc290402f80720ec41a0812101e605b402180f124d2086c0f280730c9a0f341e581ed003602d452a89810006001c017826f02c2293c2d18a6314ba1d243d3823718d2255205ac039008603c41d88341024203cc0b6926903ca02d41c9806904860a5429040b58236010c01c80f107620d0409080f302da49a4624817902de07940398181016903c607881b104dd02d61d88341024207b4001800b000e00bc018851b04de0584290842f0caa168c3b681e30a1231c40518a9514fe294c53680b5152506061fa86790cea0fc437786f50c2613bc25240f383ca00e402180730762)) (q (ReplayFast.packedGroup 6 0x9a41338f708ef31ce42b3850e8eef0e041d480688edb0c742df47678432085c16987e107bd1d9639d92e2836306c409447638e464bd23aeccf70f8a02242b288f08e97148c04447498ce231e23a3c6bf091e0f5a38fc4eb019d1c2e33f8afc8e03073409446338c661c32375c5050ee11ba631886330e291b6e843908d0a9e422a36ac44b011112e625c80888d8b4b3c100407380e60782337c055206919b648c91730a2e4152335c75922ed19a61338f4e856b015c7af40c5856a0312333c0150a6216f2331c5df255603fc4a741c9825604c42d181c88cb7073409544c5985215bc0f9817305610f2e95087810ada0f2c36e862b098a2ee42e580888cb3015c0248f4a8c9f18bc31a82b0848f10c4217822d04561aa4385879a8487090c123806886a71cdc35e83528c9b1394324c451083114f6318841909ca14f2262c50b098a143a323c7330a5e16f21e1c6830832125c1e1435d80260d72321d24105b5185631c809f03c20f5430a463da1721a54874461589d603645c984eb01b213442fcc3f505a117d602690c48b7b16f428545d589ce13cc91045c585b60b5c40485c3870201a200ec01d17e516fe00e8c548b7b007433344a1803a128229ec01d17b1087e00e821e80ef007403b453b803a2fba290c01d0da9146e00e8c44835700740d541b1803a06c227dc01d1275137e00e88f2897700745bd4481803a2d7a070c01d01c111f600e896a88c7007425d4205803a0812210c01d0c8d102600e853a84f3007413c4371803a0dc213ac01d04e90d7600e835c87d7007474143df803a34da1ebc01d12b500de00e8036879700743f943c3803a1de21e0c01d0ba90dd600e866a860f00742fc42e1803a1962159c01d2535097600e83ea847300741704089803a0222034c01d00d108d634b910283eb0074218862b1772142c3f682b283e70c8465641f1839a228c0f7c12b03930d040aa4189888e0e6a02fc73d1b05007602f801c81cb1a44204409d80162dca00ec307003a07c40fa83d6811f123435d86ec803b007402fc1ef03e20f7a02ec7230ddd016e004809c803b07cc047866d0cc6016c00e84ad14de1aec0c4401d80ba07cc04780e5003a01641e5837500be28440e48dce80bb014c0268d5700ba07ce331866d011e1294251823501ca007423181b8831b16dc53e40e583ea07bc11c80e514d5062e3a0853305ea1dc2047c08f03e61b0402d846e811f062c0fa81f1011e0f04042818c831701640c541f384ba0f0c0f98d1e878307d40f883c11a3d0f0e02c818b03de07c41ef8e6900b229ba12ec049009e07cc68184211a5609741e144219422015c69641f380b607ca1e5c00508420f2a231c00106e9114e35c83f1246d10f634392e2885710cc1524421803a0dd21f4c7dd103d0f963a38b2887bf016c0bb43d7905e017453743cd8a2a39ea1e5c1f503e2001404043c78d0a2a2a1e0c08f01090d56246847c866f111450d4335888a04ea171c31f20fd0aee2f1817684c31cdc925408f8eca097404740b78482089a047c261011e0f941ef83e907ae015c05b408f9c4a023c130c18b04c20a3e007924484df1adc966426184c20fa41ef828103ea07c4040800107d20f7c140826f05050a2e000867c84df08d40dc4261803a0f7c1f482830502127c11cce6100ae38ca0c3d29f0a3a4af4202407b8e6e1f3200ec3f903de07c41ef866d0cc60fa41eb807b050e1294374823908c6061c00e423987be0fa403d82870db6198c33683f9119a12920c3c177139e0db203dc07b04fa061c63541f3803a19a432d81ef07be19b41eb81f28393014c145407b80f6072423983df07d20a0c24986e90dc608e20e4c261039109760fa81ef04b909860fa81ef0ece097614e80a4846b19a432d81ef07be19b433183d70e7e1d042f1801d03e719bc1b641c98cc619b41fc845b094a01ec25186e30dd209f423981c904ca0f941ef83e907ae07cc12d80571c3208d467341f384ca07ca11cc2651bfe07cc6ff924519de0fe4334866d08b239dc21c8c65045e1aba0f9c1f503e618f211ad1f110f5087e29b853d0111081e39d82d683f30eb41b641e58e6a370a0eec60b0a89076e34186b0837f14442c241b1818e08b41da8068835f0bcc34780aa8357005c61f8d37043106a62d28d04831f0ac43f385970c6216020c0c7fd1006172430687e682f3090c092c2930451046e3fe8e351886200208ac38706d903ce2d18c4081e31cec37540d78482106a067c2c501b502d610182070ee10276342928280ef165c306808880e70ec409681dc8087139425284a70c221bba01cc361190d00c62dc85b721c100be46489110b8900b60f681e9023600bc016803900e6048404e897b1a1a046c017802d007201cc090809d03d207b4021800b000e00c403b404380e600b4090803903da00bc0f4811b008602760f48029006a032404f800307e60fdc4d689af013a10844d886350b3a15ea04ec0491a5101de28d826f02c2168c5168caf066a31c2039c02f157207a40f389a9000500e6016802f023607a40f681e7003601cc01c8a1d185a00cc5fb8b2f168a01dc59e813d1c560b045998b31013a227449889fe813b0f341e5823704720a3c1338d0080ef079c0f4864f0c9a0f341e58077169627fc1d98341126e24e445f8c69087a08dc210821b168204943c9832a80ef) (q (ReplayFast.packedGroup 6 0x1047188123034a37c2091c123063a08aa091c22f03d6186c3b68e4e81df01b471b85510a9e36bc72a81230c4a08bc09e8d8f036203bc6f841b18246010471881a5802e11f209ec041016638c2091c06d0c1e38da077c1eb03d203bc0ff8adb01cd03be16e80ba8137132425c406d808238c43908d1d0096130471e404183d607b40208ce500da363c28a886710b6216442188f70136261471b409b99ca07ac0f68da5004501b6020806d1b5e07a40f681e7024606c470b813d1c6e0fcc21784310866026c0d28d5514ce38f402a8dcd0006073432d92b901de287438f8b2e834b011495c8d1c813712bc67281eb03da079c117822b04520c4c191828d01421b740d28d550046212c04d41a583d207b40f380a30526118c50e81a500d104f60368daf0362385c091804119ca07ac0f68439027a153c0118e5510860ca446882591166393a12cc72f17c906c6569804119ca01b46d782591c9e0bec6f881eb03da08c40108843111632440ff82dd11a2048c0d885110d2a395409d84330802018468e88c5144d0bee34b843e84b30104672812303d607b428981b11be225b471b84391bfa008a0d8c1eb03da08c4010884311a2100c219843918b5048e0368daf0a9a04f471b85771caa1a540368daf0082153409e8e370246385a050c4eb0141048e2b98561198233dc65c8c51011201a40d28a6503d607a40f681e701b2280c0918a1c827b0104672806d1b5e07ac0f6843900462114421884111fa234446d84ff0d261a5c21385131caa385c72787a90802140c194872f01861e5c239845d0b561c1c12c404180da36bc016813d1c6e13ec02085110a26393c3078007027e042417f82fb036101060368daf005a13ec96d854d09fe23dc8f3806d1b5e13ec003813f027a38dc20184330082092c307c6971c2d17c617a80ba89f7363c09e8e3710ce2184373425988de38f209ec02d00da36bc09e92db1b1e1454433885d11aa17c209ec60f00da36bc2a6813d1b1e14545408866827b00b409f8129000e04fc2278289007a010404f861504ae096409e81cf09f5183e4c48df100da36bc0168e4f0a2617dc2a684ff1cf623dc21988591112219c6c7813f000e04a401e8041045e095c14481ff013e185416e8bb70279091e307854080db091c6f881eb03ce01b46c7886710b621943c68989181238da4c4c00924891e360368d8f10ce216c432884303d607b40f38ce50f1a008c08c8da11c6d01b61238df100da33943c6843f92da38da036c24700da37c2123c1eb03ce091c672802d087e38dc2a8811910c6219442c88f910ce1df46c78e4f130f0bd444a443f848e339421f886310b2219c5c98d8e887f07ac0f38119048e10fc67248678a2a2d8a123c1eb03da079c4c3888b0f1a38dc1238e17046200840ff884505ba219c08b8c9d060a081c72a478d83d607b40f3855108720464011857d9082218a123c98711f2234408684f903d607b40f384911c9e091c08c886310820084011822f086608ac216842f0d0218c4358878d0af9091e0f581ed0a9a154c2178e550866091c0118305108a219c5aa498783d607b40f3884310ca008c08c84330872153462d406d805a261c0368e16930f00b417882d70e761a5472a49858872008a4bfc3f507e63c0a1f0c2f10e760e1400182d70cea0f7a1c2c2f124cd09ce17880ba834306841f6421192fe3ac4178874505b20b5c1f683a707be0e141f0868b126e084411482732509260e17a80f09303031c034497f85e203c23a2c2f10e8925f61208279105e0a6c113497b8c5217a24bcc3a7076205d24b8c19507d925b61f9920092d7303c0344965914604a42b1815492b701a413c8955849e085249dc73d07ee489249cc24f00d124de195823b00d124c63499196925b45f402a90c4918f015c02988c69233199492d4915839a24540348375197d245614b80cb014924462b5890f8a1e142c2188bb90c56180c73f80888e0b19dc38244ab8aee0c843cc8c33095524161c2817117f923ce31584e5011119362d287b28bfb1a0c00585f7191617f414485970c1618c4326808891df1ea43978a270c1a1daa466c685097619f21efc3a70432085c19f83de91931a444a648bf8d2e4602456c48f1cd122862198d58913b0a4c113489b87a20f74150486f88fe09ac369421f9912324c2228631043d1f1e39c850d0a16171c2ae808881670fc405940a181421f1a417c315064a09e210fc015083249c4272821e903f10cc013463b82ee18ec0bd481d8cfe3e12406c6730bba2034287481b8b963362209c4130209203633986710bba148428641f58ce607d4287480b8bb614323f9c2b10a421f9a2b4c4c50ad230a23f5c2d9163200da0efc3b903bd1fa6163833f00d1180640786bd0e1d00d601a923286ff0d9c3ec83b305b50646300837f03211f861db881a8f9b14a43f347bd8dda2de4378434d8d0647dc543834d18e632223ddc59901111ede1d383de8c5b0e1c034458385be14744ed44d587ee0fd431685e2818b160c26a80c4803b00740f246ab8cea1abc35582b9069a01a23d3c7330a66142a3d0c2c9191d1e6e34184148f2719c4963463b8756078a1dfc12103bf18ec0ef43bb877e0eec52c478b8c1613b404444e3870a1e2a1a7c5a9069e1eca062c4e301891e063c98781230209b47ac4793a22e3d0413591028f03) (ReplayFast.packedGroup 6 0x19d410641038212040c73f824690d7013c7af48578aca21462958088908f210448848399afe11dc58147878ce2313a2f0c3d107ba0d8435e890a807306041c6803880f30dac4a788e10bc201e40bd443198723854218478385da30ba07fc7e702b605640bd80ff18b9146640686d883eb15ac0fa44378a3210dc20144cb90ae132c41c46cf800a2dca265c67112be244c1ca84cb10d619d442b86cf12ce10ec02489568d9f19c44af8913072a132c4a6885110ae2dcc367893712ae0034423859300a61e0c406878692cf1a0433f8f0e92bf013c42b49578cfe1a047c1494d863a038a435c69710d524de0248856902b154c4614777902a0b5a316c3a90c590d161a28776806f0d1c01b457b8b3215ea477c3d511dd20a635b867f105124ce33986711a8d171618f80e3818e19cc07185c4922300e4637830d00d1242e39f82db0fae0b641c6833d00d123fe221855b085d23ce02980491e7523be162878891b749cc5c78ca491930d2c7214393872631fa462c48f11c12276260913a9113242c5c185d506a6174404446178c2e21fa433c0471ecd216e02b913c90ab13048b843ab87560292425d0d300a645ba209c41302151b362e38088880311dc6bf84010a2210cc366481583d60b6a405c7290d59183e16c83df040d0e1617883851d52081c30782188fff1ea434081830fe31ac427984588fcb19c48fe45398a722f8a3eac68114451ede19f89368f5f1adc3ff43e180260f8226dc51709b50dfe39f837e89070fd4241478b86ca301a28dc3a90a3506ae34881aa8ea70fd423246eb801a1baa3a2c68111dd002e00588c88db71cf4405421f8d06087a1aec30106b9023e344808e8db30fd458e463580122532319c681144d183e19f87b68bdf0e1c30745c38e7224422d4c60511e516562cf878a8083010472243bb87761f522abc7a90e5e1a043b4838d144d14f633e87530dd904b618e812c827b04f4339874481631e743cb80b10a7a18d427dc59b011113d63499144899313c425484a300de49c2252c3b5075e04a224cc69722dd0efe34b8b4e875b13a438a43758b3213d404443698c6218ca19dc0572205087605384cf04390cb602b8eb8803f0cec00f43098d2e3dc2151d00f1ff611e4791428180ae4002131c6db04c645442a8916284c7154c2ab914a843b12f4044407d80fa1cc40dc40c5875200da05ac65d0cca129203ec7230e621fbc27d86870ed20d242ca83f107ea1ae4376807d016a09d403386af09da129430287f1075a132203ec7ef0d0e1cc43b487af00fa165427d8349018905861f883f309da1162062c7ef0d721a1c37683f107e60fd41c4816110aa494406286d882c3108413b80e104c618ac0b040c580361fbc35c868700020e2436187430f6a0a0492883d505460adc357803b0e1e09c427388111d120acc04580a50f1217bc06283bf021a1f944af8967260e1bdc38d89df13a62764196821d073a0c2203ec3f107ea13ec2ca83890e621a1c3f7876906921ae41ba86ed09320da410185a900fa1084252836b0fe103164fe80c5131d080e1c4825d040601f22d4cdc104ea019c70083ad077205d203ec3d5075a0ee4140807d02e90da61f883f50d721fbc39887d109920da43028421094912663f786870e621da427d83490b2a0e241ba86b90dda13b424c8be686eb1ae43f7873105860dd449980688b2b1ae434387ef00b905862648b5d102a170a09cc5a902c204c43178088803f007c2ca92ff02711b3659d86cd036d21162eb808888bb2f1418f845c8bd318a42c0865d0bd11c161f983210e761c1433e46438b9614b428440f5863a07343f18129108a03d41b28069113a0a4c16280a481eb0b4c07a8642908b065c1af8174862b0c9418a80688827104c285484185d20bbc034483f800a4912404c5df23ea253c1b586bd1c2505c617a8c4b0f4e14cc0e18107107e05c4304924286ab123434483550b3e10723e7d2bb23f6124212cc25916ce136e26d929e81e70d1c07947c9841a1f2484147c1944e07140db85110fb610cc3e0840323ce255a3e4c3f500ae42223c6c0c90f111de62f392bd24e504f6009813c8dd7065403f46d9894e1c2c08884ed0b4b169422c4123888a048a269c7ef09a50e7e053839f015119b61fb873925c5191e34686468cd740ac818854f205d0d8e1b187d08c8b19b433591948c2b3d6c7bc82691e85184630886d91001183e3e48e3480f30e2c03c45738e820c7422e82d68ac316642cd83568a7b195c332857a89f71cc43438aa0858f485c17883df18dd096e3d48671036e1ac406cc2c704b5028606c80a1058a08a2264c7310d721f3a25ccc0308bb07ac0ad41c18ba6195c32981c108d61aec256443f8a5e2fc20f5c3811012031c0f543c38d06199a194c2ed00710c8e0ca8c1282e314140b881068627143c28682ff8aca0bee294808884b3145c16f88fe83db145c53441eb9d5e01a20f4c7330f921baa0f3c31f255506c627384f5014d048e341842f0a7a10b2051c6390146191208cc011078503be09f812880db175c3bc404183d607b40f380411c620fc40368e3701de048c6d7811910c6219442088f90d2e1a4c72d85031c2e3954288868318c236246728e590042008c2db822f086638f45c68415091e2e12091c06d1c6e183c0208e31024602cc6c7413d94020c7417887668247)))) (q (q (ReplayFast.packedGroup 6 0x1ea4397868319121a1c5eb82490ae2091418a84090aad0236856808d21d20cd44d38683012e439c1238c89088a087c2a6903911b608bc11583430d61023687489a7066a42b412380971912048c2a680111e7a1a1c117849b21ca023444891fb0f0a13fa24dcc93088a322434683f10d6e1c8c1ab85610a7a126c04d4687992608a43818a86866b435430f83348c7b495c42345c58b8a484218ac31500d2122c116418384521cbc0c186fd1351187e04b84b38e760c7c3bb44ab8d0e1cbc1bdc3f325c50cd6856824721d212ac1bd90e70d26435c19a822f0c3d0dee874837b134e18f4448809709661e1628883f30b820cc2259c4b3048d18f646381fc895743a4872869321ae025c4a988d683531c2c0d48110889b2104625437b845e0cd64d9809683f3075c052409786f6025c00b90b90d2e048c86b4097a172113404b41db87e21cbc3d4853f04b6076c19f87e4812f0cd483e90b9215a3b84118863d06f6091c2559039026a186c8738097088a26b204bc7a90d060fc4908873b04b6076c1ed833f03f2025a255d0b9135a087c1bd4335a17218f41bd8335135911361bd85fd13590dee85c837b0c7a11343c289ac889b42b44d690d50956113487344ab848e144c5c990390f9e22444a19273253e0b7c6f6874f045e1e7c2fb844f0a9a1ac45bf86cb1079113612384f909560c6c411844d0f521a0422787d50d62095c42048238e860bd441187a90bee18cc0e28bd70ae201da255c73b0f521a0422787e508211246288863286f718f486a8ee12172091c1bd90e710c642b42488305064241f42d783e121ae40e436a854d136112467708863215a081c17889ad048e40e410382dd0a261cec77084ab20fa245c42e885911aa23dc2484863848e1cec1188863064241f42d790d707e606e4872861fa18e09a4027861f12123ee2431c2470a261cec10382dd047a224444791fb12461d3c3cf92d30f310dee31e8ee1048e435427c837b05e6007405d801320fa40e428a83c921ae0e6644187d486f70dec190907d062242e477090ad04621cec123868110c60f2486b83f31352096c21982a505ba36241cc9267135f18cc08981c490c7091c28885150c660bd481c437ba1723b8485682310e76091c103898705ba0ba481c851506f60a9486b843304b626a23e5c2411d620bcc00e8c2b02b2003c28d8d8c8a630ac465783211852071c2984247848e1f2c18f886293331a3c31a8241034a1ffa123c247135e435a49bc30520fd231e13490c690c7438c25c87cb848e2d8486b41f98f2e1f2c0fc4851933210b2123d0e3048e43544c88565126e3cf402288a51f71091e87189b52172091c85683cb88fa003c46390c6848f12e41868317060a26442b2854d0e821f141e5907d10a21d0c65c8cf700d208cc0448ee1156e091c81c82df0a3a2a6c48b885910c521464c885650f8a0fdc87383310b8233dc42849b98fbe48e24dbc017024526d6871869521d215ac4d849b3971a235a4d8c8ed11ad26be34990e8935b1a5c86b43df98060f7c0ac434f98c60d3c35849a98d0210424d3c69321ad2686292844683d707ac16b4505a4d601a20d1c505034513ee31484fa933f41640258f2a8f7718a43dd499d809e463a4cdc1d5014d26662ad8462932f01247a4499589d21c3a4c9c697218904ae67b808880e701cc09545218e7214342908590881718dc20547c7a48a424a298c64f247107be2b681ee829f05540a783412409111e39c87c70ba61432221c3af0e25044e1c38112865f1f6c37643138d121aec047832f06261bc2220c45108290ace27382b2882f1bc4376831387220252082c0150a62264c20b8447002a110c29885650ada105c20e8441085219cc18980890c1204124c9c0150a621074339850a93231d0448748458b3e166465747ed8b8e1f32284c6bf08da11bc25b86cc8887148c22187ed082907be0f78130880f2394276840708862114284495f92be14c4302862b25112396302860b0a111d2e1588caf0bae1d2a278c0890b36168447240db858a13c4037802b01b5263e3ee9018930b0e2414349678db247124afc5310a110bee2cb82fa88d71b34044888108d5255e309863a92ab022434185298a5212722beca9b0afa356249bc445023123a61cf80db23de0f5474f478f8e6610f236aca9b11d232922e7cbb90daa10ba238c5cf08e1102e3c78e10820b042c2058104923f0c0c16b438185b60e0416b491384da09a47ae48e1a3321f748ca46cd8ba61b32205c347081512064aa8068847b08c40ff423b847608f403442fd847608f4347848105fa01a2452c44517051ec618e83ea8dc305fc042434382c60d0c326842e835f18cc3708b3a834f1cd417981af03ca0b6431987b1034d1706340873507d632e4186831700d2210416c83870ee1064e17a8c4a8323064c2e0819083bb49c40ee841890fb002410a486b8d7e0cc240ec64f10f91e463c88697177d1e467a986931e9107ee13481fa8ec31684657452d8c62029a108c0130421090e3c1824286130c1460142b585b20b6c612833d07a20c0a106c20d0ce219fc15a8f79072a21ac79142b58cfe0ad2123c2ed0a5a2292106c24706121e4448f867f099608344a68f350b5e3af4328831f0d262072106c67f04190c26184881d0cfe1a4c7b8430988ba091e3b0867f061108363418f6a8213) (ReplayFast.packedGroup 6 0x1a5c016445589da2f0a1f7c0c9000a4aac4a7833d06d62f0c283845708aa0734471890307de4a92016d2ab005a253c16e801b02ae1ed44638b9310ea0bd48d191b71cf246ec2898049005e3db444880c90402099437548c7803625a44d388c712e64aac016894f067a0b740ab87b5236e39e47b68515000a032448a8507045e161c0ff4915a556253c19e83191229269e4b9804922f925ee02980471eb515ae34b820500620154102897b00622da402991890e7a243c2b58a1e92f70814018805512f60814018869700ca08144528b6892f725ec10289a580aa00c24bdc697040a00c40298205006201948b8804722fa0fcc4768b8319863d6c2a684330c960a2473d46018e5218022a7c54f0aa2427a165c2970e520b2a4b4c97320d1257e02980308857096c16e842a8def1bdc8bc49538d2e3fa245dc051231122c602880451ed121d68be881197263bca3f7cd8923791b2644581fe8c3336248c245f38d2e3fda2c3c02f11211366028917087bb1a5c8db4393801a3a8a017d2bb23f6101420184ff005e140218ac69722f900be30c85f30b0e136401741a98d2e468a095c6bd0e6e203c45d88d680cb06a4032869700a2015c35e820510ea00c41b5894f0e7e3fa44d4812a80cb081443a803106d64aac4a7873f043606e4391831500ca0c6c1a986012442176444d8e890d5504ae69988131022203c4a792ab067a0dac10d832b02562d3c36e8cf7011217440cc817a8257253c955833d04360cac35e836b06060f7448585d1169e1b740954065889e019445843158d721cfc18a87ef07661f42170c5df1012253c955836b0cc602f419e83030fee00e20d4c69705c1019603281a885c3081443a80310726400439f894f06d60fcc22786bd198634cc40782e087271b24102887500621a0433f86730ce2081410d894f25560dac19e8d3307662044407832b16ca1b7467b80890ba21f5c1c9817a8d9308143648949809e45f20f4c1c30f4e1a040c982f503d124962d08794875b1af440783ad0c01243619381c691af203c39b86bd06a6200e3e886071005231e8d18f69107e3bfa458c73f0372072c138881112323a241a4835689a71ae42694875809a081402a8a7290e734cc16c46e58d2a3df2170c69520250a2628a851320e9083e28a8513198641d2102c2e10dca081414488730982083a439c289009e211e260869722fd0b8634b82e1051208144234871898245fa423c4c121b10a2603c8289108e22b436080fc908f1a5c170887110e60b8436083f5072a211a439c2e10d2e21cc02784c11f6d0a26463869705c222c443a8a9d0d821a5414490de90eb21d4463c6e5116121d634b88b105c21b041fa839521a6211e423887491631a5c46384c111623d62463c4c1177522c60278f1c91433fa443cc0451eb121d666190dc80f30fd403c800290e7130486248718982434a269c8410e4a134a431c4c11f8d052622b8149066507861e981e090bb3eac29f8fac90af1a547f948518d2a3d8a170c69705c1208e790847f202d123e34a917885c313041704419801a2dca170c82307ea1b0465188510e6e31b459b8b3900a6211c8b740fd8022123c07e846f0d060b8420c485180a62d3a423c5130b1d20f63f7830290470814260878f80a645fa3c2c30f05ad1c6e0c581c303261c6c1c38e348e37062c0e187a70ff225ea38cc04b00ae3ce21a4c7b31a0a0d2416b42898e6e31b2018c08d00620a2418f8d7b07f91c1618e87768df3154c94c46f78e7e360a2fec47313d50a26144808d0d2626aa2bbc29319690a2604682891161113e1f98576851317f4018423384963544119844f05121a044e845fd811a29941fe45c185da0b4a2bbc73f2495137607086f088eb1c9c26841eb8e7e0c740f58b2c889333dc22487c51322215c2e044498e6626a21e5c47310510abe1fb878e848f022422483ca83eb35fc4388750806300c44b4808c82bb210c45040318d2e02344588031011a11145c183fc822b17f422281da80630234439857703ea091c4a4808d006204542db8a7a822b04540ae805721961374866415da1da135c8774115822a057402b90cb206a0ab628a8b4882bb434441c90ec8063023427c80df0376057434b803082bb1cec0ae81b90d2e43742898e2713e611cc3d7415d8d861cec3ba87430f52045439181b906ae04444fc89fb086608bc0ae89a5055a254437b871b0e320abc23a8c648aef02343c2887882771cec190857702761be43824785848e170c3c247e586a21f923afc2dd110e327a0ddc3f3037504560c982f5130e071418d811483eb21d40fa808d0ebe091c411808d170e015c86590cd08ee144c4a388b507f920e613481ae90471cdc04686b90cfe10443af45318ade14c23f2c2dd24cd07d60fa8879011907d60fa8785811a1d7e34b88b083eb091c0fa893a8e5723444928400835f11dc0d7851110724b143ed82dd03891ac62a488ec8ae30fc42b84687820a0fc42b6895f254118961f8868925c5187e1388e15039515c639a843c8a7b1c2c486882889370fdc3a081b888173b7c21d8f3a87972144217433588661e7c1ab43158d7201f417488410ebe1cac2698a9108424942123c08d1356271c04641838396102c13840978482060a046c08d0796025a122ceb104ea30aa046c61f0119030e31280c3017607cc1228344843f)) (q (ReplayFast.packedGroup 6 0x115c09280688bb31d042ec82b48ce325cc04d465380ae442a261c2710fc21d8a25ac057048d0936126887c88d7004c23e43bb8f7a326c37743958f8a026c261839514ce12d433b856508d5089602b80491ef9083e4649230840b01140278f4481371304112820501360eec10745c3802e3a8a123c0530119081610282250b861a544ce4205844a026c1dd8a28820b002400e409b89820814082822501361f14123895f1fd512d625a8cec8c8717743f945598ab22212311c799112e2f42102c09b040a1304112820f9fb61a542e19012840b08142608031044a130453a409b8b860894260899d044a026c260804f151d026e3118225041e026c2608a24841f188c0278225021a1304022820f1eb518ee0228f5a8c4713041a4461d9e8a4ae482146198e7219f2307c64d0d5917ee0248f7e88871d0416d8c251872110a2fbc32b123d17662ec83a706560f6c1b642b58e820ad22ecc2d707020c0c1e9836c88370ac44dc8cae820b15b447881048737085c62c821885ef0bdc20d41e18a6624aa0c4c04f2215053e33f866c820b4a841cd856d031223fc08280730d0e053c0f08154844b170c11280510c39089634a82248ba30afc11445cf8096014402b8f188b0f014402b8fe68a0b0c3418b8c0f06e201a417582d880731d04170924b0071089611283bb0a0900e64ac85df06d600e405e43bb8d0a0fcc12087c50b861d043e5867d077615ae5f686ac8ab71e1c3ca4531801e0072282c2250096014478b84e3801e3a8a270cfd5009a42ca112c22508b601541708030851b3ac4146412f8e5e04ba231c6810e35025e04b899888af0cfc2824313891a0c4a22ac37f1215112615c88ee84731cec307421f8ca608e208ac21f022910c692b89108853015438c41a38c06068a208c4c50a61062e340818a880f1a14541434585720d12200c73b18a500b60fb802c87df1a043e042598a2e0962146c0e30ecd04be342812e827313ec09c41178ab6045a0fac51d0fba07d2102c3f7013608cc3ae86530b960814146422580ae08945184349809a00c211cc60700ee1f9a112c5c303df12e421889910ab61d04224834903de10a411287031a7d08962148229044a1a6c37d8410844b1d2438741ef885a07bc34c86a708221bf411441ef9cde1c3411286710d5904162b6818911fe101c08281ef0c7208e204dc56d01350eee3d98d0524190bfe050875c851b000c62f863a8143172c621409b8bee15b45dc92a10142026a11cc2390b961f3204dccc10ada32243e283f71972026c62885cb0c862394034819f051a0064001428d89c605ea123cc970d0611146448c930aca0bfc04d84150b96255a107c75d040b194c0ce85cb0c75047639f8872804304d4010402d8ad60b8401641178aca091a032c0491ed900b601681170d2e019410280570d060fc434a88a50fdd045e34b802d00ca1a0c1f888a50d2a1862073c0491ed101ae0258f56805f01247bb402d805e00b4032856b040a01ac34b80e680d7253c1b5832905ea1a5434b91b32346113c46b402d805e00b42b58065040a01ac08b811d0d2e15ac02b894f05ba0bd411e88910096117c28991830c963d8208ec697022e15ac102811d0462253c955836b06520b7417a83050d2a08f44458891112e088c146820f0776192c02487cf1ef50eee46b91bc841f113c8de880f039504768be83f3089e192c4a786b52316129c1428f5b05ea09b423f918d0a26307208bc1170d2e15ac02b811c83f71e2c08fc421199201a208ecef1089e192c4a78ef71d6a0b7417a847704da3be428992c4822f15ac102894f05ea3c2c28986971de63c0c4bf844f0c961ad47848eb9094e0a14134847f183900be017856b00ca0814035c697022e015c8bf836b0d2a01ac8cb4117a36e0dac34a806b23a1010602b8f06805f00b40178697008215ac03280e780ae0dac8b786950dee01ae4418888808308148b881a90ad64aac182894f05ba081477f823120ce01940ab808b07e6113c00191af003201ac0fd8059213a222c44881351086219442f8021022e039c013811d122e138431185fb077500be34b802f00ae00bc01680650ad6083c1f9800300320fcc001894f089e01ac16e84010a2a010428a92ab060a253c16e844f06d63bdc76d8b9111a22364432886101da05fc95283ef02f606cc2e8811f0a9a173a200c94f05ba3b5482e8231047a11dc34a8891111a27ac83092bb123a10043ac420f9de2415c28a894f05ba0106463823c805f00b42b58205008201942b58205009211540ab894f25560b74182858707e6113c922806b08c61ed422b82690402222c448888d10ca24745aa9219041e00ba22bcf0920e63a44747845688c7253c16e81570f6a40b476e8db71b72115a035c36b039a1b7447192a50ba201ac23189028b0f253c16e81570f6a3c0c8348e791cea115e11e85150b0d115600c92451ed901060ab87b500823bcc72090590a2a253c01782dd112208f21f7c5d903aa05da0a4c60b0a8500b634b802d0ad601941f78b930096052402b8f588293001c4a7873f197a06540a480c90ba217643c5807f0102022412e845487df00b402583ef00ae3d7441f917e87df0fbc02b8f57107e45ba1f7c0650ad6115c02b8515129e0b7443a83ef045e07fc463c45f112121d64b98f5888af015c82b883f1e5500b62b58065040a) (q (ReplayFast.packedGroup 6 0x14323b3c6931e4e01247f9476388fe3c7a3aec4870d261d2602b90128e3f161c7fc471b8a7614d238cc64d0d5d136602784d88e0b013c45d46fd809e18ea37dc3f125710a56340855683070a540c180c68def012c78d46f180923c9a36ec727036d155e3d487330ed2155c08d46cd901a2e22306c07b0c1a24ca2b3c6830acd162e2c585e68d6b1a4c7d645278d26408a290c5270a410c4e39183128d4f1a4c80d467187ea19ae3408a8c8c931ccc1fa868d151918f60228f628c1313044f045d180a2237a2e2c05112911546346852f23fd153e027916e8a0700445b9450180ae3b2222ac05715090cbe239832f0e991126008864683431ae40d0440f80923c721bec05122f90d8e1be87fe8653012c7b242d187ee1ccc2074299839a05d2149cb7122f908a68ec8693237d036e23384410d9900a6532822900520b5406d868704520a4c014868705aa1a9a149c609045300a40f58293053208a4849429980520a4c0f5868705a208a65c6822f005207ac35e8d7b0966495c14982290e7e15dc6c184570c7a10c41b0832905ba11540ff85ab112247ec14c86710a010b4602b90a0853312cc28185530b8a21fc8374293845200a439f8b8d045e07ac35e8d7b0966495c2bb8d8308ae10c41b0832905ba11542d581ff112247ec28185510a9e2c44335424384d21b4a114c22922061a1c112422980520b545b6802905aa1a1c02b8bb2841f2c6c01841a18fee0d8a06dc93122fd00a606d80290d0e0a746bd8b8d198a00c418e8317032e00343c6844900d20bb40d041d58d26433a0cbc05512f5036e01480f501b60b446bd8b8d0cf60c5c12140f5a57200340ca867b0f161ddc3c1830d00d20a4c2e88cc881b700a414e822903aa35ec18b829d198a2e3407a84b30aee115c1b882ed032e036c0bd41078096462206dc29d198a0fb406d85e30cba180c1078106845302b4052871f0451092614c85770492155c034402994ca00a20d9c2df122d00a62598687036600a48bf860980ae46da014c687036619248c3905722fa26942db9185220600a48498553253223e4432829d1af62e346628305062e08bc54d86171de218248c146498d0e12d434381b3044a192402b90688c93015c6bd8317063a2e34117829d198a46f4850855311b646ec65c860e8c1305e430745c58c92472a112c057222506ce259868703660894018805516e1089634384b50367208425982250d0e24c46bd8317060a0a745c6860916e22d0c2db81b30b89182630486932135089614e8d5109660892017c057005d089634382250d4f015c34991d0844b1a1c02b8224836706cc05680a50e3e032c35342259af60c5c30483050d6a15dc35382248c9315dc2df40298c120c7401480030cf61c122dfc6490b7d1a9e18683710d4e01a235ac69321491a9e0cd817b02ea16ac0d985c48d47032400285068d370324002803a844b1a4c112469980ae4472343c0db16e519c61de884a8ccf09a42acc559253d0fae19883eb0c930c5c186860f86e2113229ac60f0d5d11c6346853481b7131c14e80db1cd111b623884ad08d914d629a84148b8b154460d40db8152036c11445978d1609d437842a580ae0a9224ec3f30b890e361c6883c87a71a3424e8b3b0aae2002187c3d3061d16461fb843b0ade315c0e692b90391159e39c80110b7a148c08c85910bae255417dc4970c9104662b382fb0231143e2ee8520861f0f8c187852c85631f9c6d982b083831774286850f0b2e160431881c08a5b210444a4029839a04a40988145005214b42bc418587ea1aec0c242fb88a20bea329c56f0b21182607a831d039a228c3f191de8bef1a3439986668bdb177421f4125862204922f0c6bf0c8214844d086cc8a4f1b34293844688c702ec19081cd18160bd44b241e983d2118a2b6c31105d2300a2b2c01100963d52261c04b00ae3caa1cac0511fe90bfe1b484c2854b01247a1419980923cba08bc04f1ff102f600381990215026e302860911710216042856d1321021604d8927010a229404d4085872a02f41f9808508ca045c112918e822f021405e83f308ca15aa042c671022e0e5405e8085054a463c8d98f0d223e429483b823105fe475c16f851d0bd90bfe17f84b4854b02f432980bd022e02142b28671072a026c02a805700623bec83082ff0462467c16f851d12120a922b2c05722f1045e04d8741121e045c2b28671099a17822ecc2250ad6463a2e4c057236515ae02b804b1ec502f634a80bc82bf012c7b040bd87e602f423287410f8a0e54342867d02be110e54c82b59e9607be024912e833f015c035415f8d0a3ac412087cb0f6615aa092c2e905ad02f634a80858ce21d0404d83f3072a243c2b28117110202f40f785c9099a2e0c0dc84330bc2049475182ff0b96067c00c82b50fce06741b285110bee0f8c1418085015e216c20188d11086057c02b8023211204d4824415f80ae3b9a092c65f043e17641988c430a5604943c986a30886057c1b6829f0e25178632f87410136192c40d88e88b9307bc05e87410136243c08b839507e644e489590f1225e2e0c0dc843322662dbc606803111aa0bfc40d8923226a221482141ef817a07ba0cfc5cb06be067c0bd41258e821a0429582ef0ee102f604d8741121e045c32f821f072a0b8401885c9017a17841b38125096a2dba092c777061a) (ReplayFast.packedGroup 6 0x1b3634791a10d9a461a255c4ab025d1b36397837b025d0e163428384891319d490043858912015c0098385248a1702354c04f20251226354838509122aac33e82f102d6287c2db8695233a135c8cf46a98d52015c059869507c245e22e8c27d0ba205aa354c0b30d2a0f848d9467d8d0a19f402b83850dca012433ec67d070a012c4284489870a18ec244467d870a287a328d24522f9174635b85d08beb204c2fa463d8e161934088463b8d0a0b1e00982c6870b004c1c2462788ee11e4106460988b622c437b45ff84f20852243c3eb090d17d640187d883f30a7c0fc412b901e1cdc35e8d33025608622f5c5c5077d176e0248f7a890309d424045d18e46327a2e7c98f202d171602b85c18d2e2d922c6c6d9077d158634186970d2a1c8402484d88a9f1f74121452d8db24022284c6d91e09136636c8f74897f1a5c03244a98d2e127602b8429809e40020cbc19708520232244c6952341121e2e7863b1fd5019602b806488e301243c844558d2a209a0c4c21b0d2a062488d440d8d2e460a1ffc69523990ac604282b087fb1ae4589418f810a063a1f5c04f08a90496397812487770fdc900409b800a026a1d0c05514e9087e32f821e80730fdc01c437d801a0ffa17bc02921f108b612982f6805300a40614137818608b47e18609026d04761b5811c845b08b45de84c10ba10dde39d8c6c86930fdc35f87390cfa0d242238665091214221a4c523081a1422119c3f70e661632116c0c3009e2daa115c3f71b121af42ed86db0c1a1d5403d41898d2e2e6a063c5b70f85030e25980c3018e3f4434980c701863f14061886306ed031e0618189018e030c2e840c78d26030c02783968187030c22e80c3018e08cc11582810e921a4c11642818e821b32119c2810466031c26c4281818608cc0638085074108ce063822b018508b60428280845702142f541d58cca21142548470818f013c061845d018e030c3a086cd010a014414940c783aa031a0f5c6831711031e02880c3010a031c4a440e38d860fe402c847f050a129c61140c7809e1d0436680850be9030e07180c7018620da0d9c0d30dd503f6851813b23a1038e06380c30e09031e07e80e3018e015c24340fd818e030c07e84b3202503f634980e3818e038c06180fd03d6189c07180c3018e03f40f5805707e6038c06180c701fa06cc0f58ff50b6e012c78c8fa325720c742a78f8f045608bc30b41eba0023e9c1f9831d04561ddc117873520223fac22a92b90f9e2c547c941b381fa031c06181b303d61e8a0d9c1eb1f4d03f606380e3018603f402b900107e612d422a883f25723b247c985151156218465c891707d6201a07ec4b3018e3fcc07180c701fa08b47f48ff507e61be402588f71e3221641198cb91d8a0ff495c83eb1f1e3fc41d281b2845b03f406380e301863fcc2a98fe9089e3fbc23b88c300aa2dfc7f8803117fe3e3a07ec0c701863faa063c051009e031c06184b3231d031e349804f01860df402880e3018603f484a831d18a2031c115852d045e46342898349093a416425f927281fb1714027805107e6154c37e80fd257210ec18290591de608ac3bb8135045e1cd430d918c81fb0fcc37e883f25723bcc07e90588187030c11683bb0966406a1ddc4c10d26400a116c04f04590e8e16e92c0845b030c11680c30d2621c2116c4b3232d030e1fa80e30d7e08b41d1848707761a4c2b085c1063a030c1158053045e3efc328849d1d9e1de47cd45c189663eb22b0c85d063a030c62880c70a5a408a1ddc4870d260eec2d7804909663b3c3678f268777121c34986bf07ea0eec18f82070db20b74265804904d2241c100898310661b9c457454f863a3144063852d1fe1121e34984b31fe50eee19890228747013c11680e30746121c349804d0776153c18e80c3045608bc328849d1df61de4830454f8966426a243c6bf07ea1a4c19890990186467a1ddd07b0186433a1d1c22d01c60e8c2d786930966048c3678efa874708b435f83f509661a4c198919e845b1afc26080e3045a3fa41d18fa5063a3144063822b0a5a08bc8038373098220cc02492731e3a10647c843a389823fa435f83f5069a401c289837310c2012478e86cf1d8e4ae40d98f90869b1afc1fa8330845b013c16a84c101c60d34849831d129a3144063822b045a14b411784c12306144c35f83f5009a43141b983cf106612dc38181ff03fa49cc93182dd04ca415c16986eb06be0eec3c0434d89821afc1fa80451eb21b3c77883312306144c1b98861257206cc82b42d585aa0d341d1848700f2136634985fe87470b54027807903ab01340ea434d80f213041d184c100f222f207ec515153621a445540e381c603f41a6869309663ffa1a6c4b301c60d3407e449d863a3144660849c869b1a4c027917881c712cc07e80e30eba03f402780e30699127665c84d900d10d363498051231d038e071834d0a061d9a216c6930de10d3628186930247013c31e40fd869a048c07e8ff681c70c7c07186d881fb3fa414086bf01fa103a091c34d09821c7c2598122869b0d342a785c50d7e03f40278878869b0d3439d849d063e08b411587070e121e5c354842c869b048c1a644d986be17021a6c4c109b1048e2228c891926048c6588b530eda1c0c1a641238246111467b84c10cba39fc2b08b7d0f351836407873d0c1a))))) (q (q (q (ReplayFast.packedGroup 6 0x10362db84c4843b0fc439d840d043911c6421881e843b1c8425f411d8d7a203c08e40d18112034410e44578a461e6a206c68315190f7635f85208797488439383c0870b1ce46c14329887e2fac346852f0aae000410d81db167611443fc87ba823f10043c18195023d0c6e3fd877b19b10c2e000869722190be60248f7485cb1a3c17c8253042509be1d7848a849f0324267899a84730124796412b8d2e2d6207fcf59008e4312004c0690e4a165a000c00901fe1cfc095800104dd08261728784825703fc00486b90d1608243918c3d09020d9c409875724a9031600785fe801303fc1858009018a03fa08dc685049e08541618534818b1cfc37c8001041230f402d811b00d1016e342824f10161ca438c4009847203fc0048ab300b61a1418d868502560d9c06282790c020c1a11cc0ff0d0a1cfc37c86bd101e000411c8d33041230f41b382cd00d2071c3cb824f0e52166c35792970e190c2e347873f0d7a0a2c00e411b86ce046a11cc00104710a661b3831924a9046e35e85f481ff1a1407f811b0982163207fc11b098203fa0ccc6950d2e46aa07fc11b033203fc35f83f5070a0a645e68b1685331afc3a386850db21a5434b91ab009e2d420ccc11b098206620d3c3f50d764b320ccc11b07ea1afc5e6816b843611c207fc11b0982046c34280ff025f1a5434b8966823703fc1c2811b025e05ac8c490590a2a066439a801d0002003c7ad869722fa10f48c5847f008a251c45a8fea83330664007811b02d61a5c3284199823605ac0cc8697131245f20ccc173023605ac342812f1de63d6c1c280ff0a8e462482c85150d2e45f41f98695231e1cec09d92e3212a462c253813508fe2c7c358848682d7046c1c28199003a003c4cf8199025e05ac00e800f023605cc194851503ca0bcc62583a706a20074007868f0e6a03fc1c28a8916921f6c18592e117c202d40258f5f04ea1bcc3528c2a83330664007812f02d6046c1c280ff02e619140d38697248a461a0d3c1a7107e069c5a48b25117d069e0079245253a23dc8f38b49034e09f420682878b6e0f2c71341a79dee1b7c8c0419982e603fc08d8685070a05ac322812f06522d24025817f9ebe1a5434b8f631eb21cec1bd416b823603fc0258f5d001e1a5c922917e825f046c0b9917b02d60bcc378800f16021a54097917882d745c407f9173070a41548bb86450dca23ec47b895d10b21bc40cc838520aa019c0b582dd05d60b9412a824f00d23bbc48b80ed00aa161c848817f21860d9414c4199a2ee16dc8ba8695106a20943f2917882370f7402b811b070a0074007819882370f74298817307ba015c22b82f30e6a046c28a801d03ca312c1d381a718560cfc38284b4834f01241ee82f302e6015c22b8c4b03ca0e9c1c1836d01fe0e1410d8487034e3ccc18781cd04ea146c3b980a4834f00740048eb903ca0bcc62583a70d1e1cd408683c9034e0a1c7b64457809214c47b442879cfe1f542a1828706561fe45f043dd88ae0a3c1c280570332015c1ee85da898b16ec04643dd80ae17ec0248695070a015c26283dd0512115c0b980ff0a8e3df439d813b0d0a26241bd8f331d723de409a87dd096a121c38388ed0ffa152459444c582e6039a22bc3dd02e612fc02b838508ae0a2407f800f0a8e1a5c8dd91bf0b821a1411c85d105d646e43fe87dd13ea000a22bc1730353015c0d443dd87ba0fcc232811a87bb03fc02b83dc86370b946e842098d0a0b941298216836316dc94e922b08c105ce00b922e823700bc07fc4e30636046c1b585df01fd046e18d82810235058e3828c2a8237115c08d80091d45046e04284e30436046c2e0804b0f21046e3a0808509c6170c18d87070236082418586850fce172c2eb8caf1862152c2ae8ea30e0a01a404481630e5a0b6c35781730362121a104c697010a138c5ad831b0412131404285c484131d0418d870709c60e146f7811b043608240f282f3038a1e2c1434209810a1a5c2e1831b09c60e1410d87d30e3e1a541048791009646f2104c2e50d0a1d0438380850a963a8c03482090e111c7e34287410e0e02140ac8c0307be0d941438c310e0a01a4384c72910161abc3d5845888af1d041fb826e850f115c1958bc707c60a1a383c2eb185d1c16104824f185e01a237cc685244d0c6e042831b13260c6c34b808509c6011c7ac431b810a138c34b88f282c71a140b1831b12721be237ed0571de2008484946f98fe21ab21d4c3a90499152e3a0854586361232283c00f0d0a0f7c172895a8837141c04285e90835141e3f387df0561068e0d189250a9509360348279049912361b282da883b14743a84355814a0734283408f891a0d5420e85450fea1c8c04746f780ae0662378c19f22e11b962db887e87af1aec24683d68293005c32340b5816a0522366c4c120ad19f635f867c8a431904290461987ee1862073c05701cd0eee02b85da870b0eec1c2467d87ee1ce49144385870a004c5b9458f8d7e163a31dc4c1212512ae1808013025d0e16009863b070a0c043668695095629c433e827d025e1b6e02b91d089571b341c283010c76004c34a869709551b361c2867d0d2a1a5c366863b14e209f41808013025e1a5c34a8057248a46f2366c63b14e209f41808013016604bc366918f22f246742db847719e20154288892b219d12ae8cb84ab22fd) (ReplayFast.packedGroup 6 0x4881802d230d03fe180863281fb013c5e9406380c63f5a073c43508dd036629f916a8157250c11784330dad025627a913a80830104055873b005e1a5c8be81eb0db21afc8b78893012a45fc11288a106e620cc06c841920ad036616f823d0d9e3bc204ac02d0d2e461c36c8893030a46043ee873b07ea19ac0f5916f0d7e146404a86410fe60f7422385ab0b8e415c0d18885100a24fc4ae87be812b1a5c07f4041815600b439d802f01ce036434b916f230e16dc0258f590082460449081b90e4602540db84331646415c17a819306a20fba04ac7230d6e461c2db9183050e389c289827f08e61ebc376809513e501062db84771692135c0c685112306010482b40d981ce116c055873b005e000410d80d90d2e45bc8bf83f7082206e4849918108ee014402a8fe9006210ec778823101fa415c28f9183024a0b44395815d04b503f6085800d032a224420992bb209d039e63080ab005e02cc073869720ae00b48c385b70e761894095868300220bec000821b1de208c430b91830f52076c1e984090866205c5ea89e3060a0c842a6857d0f8d039e39d868308b600bc00080d900220bec34b917f0a5216f408c874b13490366017812a815700bc0008234805f00bc34a80d90156130407380fd022a045c26083f30e7606e402b804f02761cec118801b005a000410d9015201e3e9c1348c9100a6222c448803110864aec0a190111352049412d84332466100c6ac851106fa3e4a0a1c5590c963e4a08ac0e709821a5408a811780ae1aa208ac4c1022a015c08b40fd81ce130402780fc822b1cec04280010166004422283770d06045419b81dd0b42157c2ad40fd87e610ec28040e789820faa017c0ab098200ba020c2f50c6500be02080ab01b2039c017869501fa133409788c111da15345c1843307e64ae473d814300ae41da0a1c3f325720fe4042873b09be015c25a8289033a0e643c58840825f0a5c66840fd87e64ae434a80fc819719fc06540fd810a1b6c5c18433046202141f9873b0372015c83880fd025e473a017cb8311da10cc2a6802f079a1a5473d85110a261bdc1dd82f50c661762017c085005d039e06c80410156039c34a81430e4217220a1cb8308660fcc95c82310e7604ec39081b900ae42748d79067025f09a46ac85b31921039e5c1844501cd010605584c10156010409781431182192c1f9805703c1050e4b98049065904be097883f025e258402b8efe825f25cc02488a51d6d01060558085025e20fc020412f92e602140248eba81970fcc47684cd0195036605584c1025e000409b83f3170623b4219854d01b24ae40a18057079a40fa0a1c001010a1a62097c00101b2015c390910e81b3000415240cb8eca1c8c35b82fe81571a5c0b580ab01960d3406c841901b2013c1de8143025d047e1fa811e82871a5433b8673079e131c296412f87ea0ef4000811f8d7e2a341e784c700c50366024869509b21a047b9804f044a3c72065c0ab02e21a5c0b580cb069a0fd401680d92386471c097891b04d2156495c906a81b31a54027805301b208c420c811f127a251444b883303fa08f412f82dd0612088a08fc695023e0a0486f411f823e14647db822121b5047e016851921c24374442903681b301641fa840b101a190c8f0850881971a540248f6f09b2203447940ab82d605c4016869701961d0c39a80570b82229c3d4806501b2003417a81930a7202ac0e281130396127206cc11f236e41a428a80cb0b8201943d4873501b246e40888357045e10cc1e6840302a61534468825f0c45036624e802d096a050c092873507f20004361826901b20014351822f04ae054c13d84330d3e239c36e894a81b3000410d8f030462054c21981b701b2226208fc0cb0e86229c2e0802d0002086c2b686190cda46e42ab82690a2201948f08f0314ee096a065c0570b821cec0e191b723761a54032802d019646e446587230d6e06e40c384b5023e10a20c3d1b72376144c8df83f90a8e41a416f85830ebe327c448888f04ca217c49184db030e1b14075874f0b5a16c41b740cb8e76144c01691bf04d21f740278053200202342ac9069001a10040ca87830f1601a4065808108e610141e282428387070c02b91ba838701941c9874107ee00b402b91bf20d206e433391b882e300040b5869702e244540e183f504d621ac88c426b8002070c09b82258a26163a0f4c6bf167d070e0008224831709ac3ee80e282e3000434b80572226014c14090aa8217065400687830f16042c173924705ad042e00683ed00d20b744438cc8800f261c08581710f4e001c55b410b83260bd40c585330386241408541e188763b5a0d9c2f503c207a20a3c1b305ce051c19141cb83260bd420081c503960a5c31641cb8e4609c40e58745056606da0a1c735064207cc23183810285047e006873b032a1e2c08f416b82d60db402785f286db15841b641b38f0606543c58069084206ca1b6c16b0951087624a844083530004018416b82d608740cc81a90d2e39a4239873b07ea00b48d680491ece088421d91a71dfa09a4648866b111a46a448e854e86170e0416d81311146075c1b6427b850609ec1c182d88137037c04d824f0bc5050e0648142843b05ac1854143875608740a1848a87570a7c1d5448b86da01a414b8c46843b20ec380836c82d708740b588ad0b89)) (q (ReplayFast.packedGroup 6 0x4fe1d9813f02620514429413f87720ecc094407387e60fd400284d100e6197c27584e501021ee409f81ac817f0fdc1f9857f04c6262c4ee82a7017e0e74148884c8287015c898412d87ee0fc41f9814281a70fdc1f88c190a8e27ca053c3f707e6029c09886310af102c61fb867b07e603243c680a50146077c05840bd874200c201dc03b005e0fcc1df83f3008100fe1c5869e80770fd401d803100aa00ec01f40a3875e0ec4052403f87ea0fdc0808a5080770fdc08083f5007600fc04dc1a300c500fe017803b07e6254c01783f307ea014418a403b807619e41fb810107e20fcc1fa80050192311c8f180a50c72074c04d83e301460dac0b688b9199211cc2728265057e1084161803f0d46128c38784330b2a02f40b482dd0082034c02b912b25820452069d0f7258244f2068c8e12325028e04d83e30076032405281d323c60014051819504ae0d52051c3e307e20fd4002817b1172332430284e50842128a04dc03b019202940e9867b000a026c16c8b1900d2066c1c4869e813700ec06480a503a6478c31c8c470cf619e41fb83f3000a0dac1af816d00d222e434f828301c21b8c387814b02d20ccc18887ad0af61e6201dc67b0cf20fdc08083f5000a04b401d83e307b62c64150836b049e026c069828301a222e40bb80e10dc60734051814b0e1a1a6c3f08203067e081a068c67b025a0fdc08083e30542093c58c819d01a1034e33d812d07ee04041f182a1049e032458c8005010601fc30980d182da03440a5869b068a2ed201dc67b025a0fdc080800500760a84034835f03361fac34f403b8cf20fdc080800505720af406982b7007600fc04186eb00fe05342d384ed0c2602240e88369184e061a0f0ccd522c5061e1f983f5030e06c601783be830f061c02b8bdc825b0ebc24641018cea18d401440fb806245548fa915c81e303ec09681f301e21a9c07d812d03c207cc13f80c30202088c06181b1048230fc3498ecf0b5e3ffa0f9c1e1021a030c75882f305d6084c18b831f0f6e01a408dc685023614d415e8e2e8213042410d41e1842603ec096831f063a1ad207dc23f01860b8c7588101044603ec1758183848241fc38d8d8c81f7030c4db81e104ca030c080822303620b8c0c18eb104260c5c1a1831d04f207cc12180fb1e2a012c2608fa681f7089c3e78f27204224a407d42438202030c80b85cf10461b4c49480d704164aec25888ce844f144c40a855309fe23dc26091e7054635fc3b141f3898207ca109d07f0185078606182410425060e0c1901d204e030c08081e10362088e17982411b1a2f1c298837918950786061823f0c6a3b44120907f1d520c1418e8f9d03c23eba0c1c223030606c2111c96f0185060e0618eb10e860b8c120868520fe363429a8c3d0a7504b6096900b05aa20c2096cfe92006060c09681b08307030c298840e825b04b4080900503063fdc06187dd0a26089c3a6879f0486088c46942438186100c219820a844f040480280c3127e088e48e886f1e3a090464a412d84fe060c7fb8ec70202401406182dd05e60bc40d883a51f221a744a1885f23f6245c0758ca51f4a04cc2a6812c8307040480280c3002e1a4400e81b103060b741788f910a2e20d45b9900083072d1c061411983ca090418b82448203030c12084b30446046435b80c3119a060c088870b1c5a193413a810100d1088e08c829b044e0c9430f41f38c123fe208cc0c3018f1adc08c40638b1207cc7eb82231fc6031c03141f38a060b420e2c72f038a1d14617894f1001031e39a82431fba1ea41448fd905663f6c17d81f306420d443cc87970a9a2014063880f1fc90bee17d82891fb20acc7ed87a904863f747d083c90b0a3b0c219889904aa04dc1ab8fdf10723f5217dc2431fba144428a863305ea3e32144c4c10b11018e14486bf0e760fe41fa92112452018c168cf1700923f52159c6930d02120c7f142899fc6088e2608222850f0614340819305ea273c4d7426b850e11741354287850e09fc1444287850e0a261448242854b1d042978beb087e11443b4821f0f750a1e04280c31d620a1c12086850a6a0a94105884509e6069422c42a598e61d843d94289810a1152143c22d04d7090c017808512a508b63e580c283bb0c740f241b1845a0a2414381b100963c920d8c0c31fc204dc0169025045a02cc3418287002209ac8038085088a337419b901903ba11cc2888d5f095e06c2143d011054a030c14342a580023f840d2822c8513005c000847d1fc10a1e7f084c1105908b6116900709821882138c00f08f908b67fe82712032149c34b8fe1018608b44bb8faa845b09fc76680c30b263e64009822d078e3fc4024897d1e4909fe0b280c284e309ac342869320461ce45c4862084d7030c2aa425f86ce0d8411d4243810a3f642da8a331fb63f5402985191f6508fe34280c2847b1af4306861884471a4c7ec421b847e2e02104c687018507862a986d480bb19fc02e41cb8ae600a20e1c73f0532082413a41b7809242ca0d1c04f146644ba0c3d15b02e31a4c8a4416b868e0d2c10b415d82463fca0a9c00f0d1e30d417e80c480ef1cf403b87d30a1901de39e850d19961f7c03b41438a8e15fc60c826313e104ae23988a8822f090408b4119919a1cdc46682410e62045e0888e2d0c79045601490f080bb017464d88288217) (q (ReplayFast.packedGroup 6 0x3d2a01ac03b1066080416e803501f6422201ad159007620cc94f9049040201ec0868975011a00fc01a9154807f0fe42898877079200fa01ad15722b20b744a7915d0fba07dc3a0831b006a038c04c403b920201ec8ab915903ee0fe407f90890efa45543a0912f0076412425a87830cc606048ae8035031601c404cc0b122b63d2c006809881ff01c416e80fb8d2602ec8ad407ba2b201ec28980fa80f7456403d86c505ba1a4c8ad80bb2112161407dc49b22a901ee35b84330cfe1c8c3858357045e1e7c0fe8891111e4aec491832f080901c68ac82011122223c95d89230d26456c038867f0cda455428988b3066a1d3a038c2010d26456c446891d11162374079915903ee455c03d85110a26455439c850b0a1a15342ae80fb07f601c4213915d095e0f2a07dd1550da61b443ee871722ba03ec91083c1097a298203dd15704021a4c8ad888f124622448fd80f322b20fe436292c50ea2109461b87db0fba457403d85ab09fa0e4c8aa40f3a2b20fe4824851d05be03fc201843302024a7c447883312461b9c3a791550f3e0d5c079915682034564824851d01fe101423982df04ca04044478923083a1b2c4149156820309948ac90490a3a03fc20186df1dce101421b82df07f207fc11781010e9e250c21291fb194a14f48aa82a9186d04061558339046e227c4a886930f4903fe28e82df11b22354419892303fe08043a7822f0f3e04448ab8269225d03ce01d912e81df1a4c8ad8ee7087203bc82485f105ea03548448633037e4552077c6810d26456c1fc912f01de4554336803b22ad03be349915b1dce026c2c984b508c64222019c4110065032687b80ef01923b9c07f80f322b103fe2218b0f095600ca079c5af0d264224139915a81df43dc01e91550d0a03bc163904881df3b9c21c80ef22b21a4c8ad880f1166235447e85af2112037465289750a9a023404d865b18664992077c0f301fe03bc8aa40f391b203ca07fc8491dce10e44ba808d019237041808443045e18fc19140c9a0920fe4064912e81e73b9c07791550d26456c21c84030dce144407f904881df00cc1fb868f1b11037e00282b4814f029c89740d58366001a069c08522aa230404d40c9819245241478442819344f428a80dd1dce10e41e484430b9a422400784b50136235400181cd11fa13fc2a681f10cb607242d389e4817f00147a540b1800a110a01dd13d010a4524019826903ee1b0c0429149088612d4170915d000a00ec7739159087202c4288829481631b1416e81c480e7192c00280732291029e39086588147013c031409985ba0b7c1039049062225c2049c0590885024639d854480eb003c0ca82f10912085c1918219069609e41b2897905a501ce1e48ee680e30fe43618c37001a1ed4288851322aa02148a4869322b61ce462b850d0a1618a42ae800506b21214415403b80760b7c01ed0f70d0a00f201dc03b227a14743ee86c3010a452420e89432576179c202803f9dce001461b403d810a4524349915b225e01247a5800f07be0bac283854b048d00ee5288085229207bc7a58567006500d6042817080671a4c8ad4005800a000c00283f50cea0fdc080803b000200cc128816b0d36026a019c3f30cf20fd401e803f014600cc0b383b501a618e40534033807600041fb81010146018c1f9803d00e6098c2bf803f0f920fc433a8005139606d404889ed0132024c4ea898b029a0ebc4ee810f134600d401989e7042e0854079807100ea27c40ba89e907f642d2048c03b01460fcc1fa80050122134474480d50bc902461f983f5014624641fb803d00e615fc080803b0002098c4e58063007e1f2433d86750cf218ac31b89f701be05341d389d513ba0244087898b134600d401981511b820d3a051c03f053e032401f80a301160fcc01e83f7020200ec000807304c615fc02c801b017e2752039c03f007a01cc06480ef014a074c05840ef80e60a7c01f40a7932a1342039c3f7020200ec000806307ea068a01fc67501de00ea01ec675007603bc01f8679014e00f40e781d9076a0ee409c80730e2904e633c8e8d0e2900f601f83f707e604fc09c803d007e029c33c81450296053438a414b8cf60b6a0a2c3d10cf2128438a4139807e029c7468319026100f601d800107ee040401f80a700c619ec1f9867907ea00f409883af07660e9c069870f09d2134431580df13ae2734048898c81a719e438a403d807e001406981450b3200f2069ce8d007600041fb810100c619ec1f9867907ea214c2bc862901a6037c0a686e881bf1f640be8a7881a727bc4e680931319029e06481d7014604c4053859d025100fe06980c903f200ec33a800504f2093401f821881a700ec33a80d301be03be12a80c481bf19ec1f9867907ea0c9c40c879d0e2a1c3c374847481a704e401d800107ee040433a867b07ea226c0a6824d076e0ed413783270f3a03bc2ba80df02fa29e43d480d281bf0fdc1fa80df0bc606740ba41398cf619e4407814b029a04e43ec414b901e00ec1f986750cf20fd40a583ad0e2a0d4c03d84d1070e1ba4486824c829b19d401d83f70202226c1d441398cea00ec1fb81010272052c44d83b5049904e609c814b87e619e41fa880f075a1c5431584d082730fdc08086750cf200ec33d80051136203c12687d104de0c9c252860701de04e406a85d50bc9) (ReplayFast.packedGroup 6 0x1bbc2778d4a80774aac35c836b0e7e253c19e8009071a1f441d98077005200ec1958005129e4aac19e84210e7e1ae448a84d30516021c181403b929e4aac19e842100121cfc40784d303420c0a004c067000201e400481e70885002635c8c3d129e4aac19e873f0012495c13a823b00750026004895900021cfc07640098d7230f44a792ab067a01e439f8299038601a400482b900770a2c10a400980d21ae40048725008600ea033cc3d129e4aac19e800f01c6019c14c848080cf019c4ac8c3d00021cfc95587b724ae03b6096924a81c7003c61e894f25560cf4048848081c31ae44a792ab067a1cfc1b58b5d0fae0dfc3fa87f706061a2c070877f001e1202070c36b02f501de39f836b1012177c03b87d681bf030401940db844a028a069c2e50e6a0d940b1801c819306f403140c180ae44b205fc69708850286019802f22f90206064852f05de1ccc04087b5014221143468caf0b361da420a861107e20cc2050c0c101420324174852f0fce32bc3148c6101021ed439985f7010a16040aa883b108202fc0ad8b4d025102fe064852f195e030405087e70c5202142c085f7017e11241778e99059a049c0ba8196819314bc3f38caf0e661a343b8876f02b2087c27d821d0bdd03060a4852f0fce32bc04087b5010a12cc06185770eda16fc32485e881430524630868d03b61ea415240818e6614bc0428a9f01020304064843f0a1611240a4862901a617a42c080a1055e0752069c2490185032611985ed0fda030404087330d1a14bc21f850b0292119c2e98469018610541ba839e818302043d88232817f1a3429780db046502060408a9f017e00cc2f685512182011c7aa40bf81022a7c2b28646810302140008081005a0e140c44081810a1a5c2978c8b06520ffa03fc0491e8d01d6896912b1dc6420c1e4913080771af43884037806600bc18a400d8726003405f8075032a00dc059807f05ba0b9c17682f5083200cc01d802f0f16051c8829171231246340348ef30a26020411885fc80ff106405f800d019200ca01bc721001a02fc03a8195083200cc01d802f0f061e2c882918b22e2462401680c923220b7417382f500d24634040869d0a2604aa006c03b001a00dc19181950f061e2c16b834100d100360068ea30076116c01b892b0102182c1f183d50646168c4a780b3257203045ed85a90bc6135432b84a308421e843754037832a0b9c176803b0f1601a404083d50726038c22d8195001a00dc32e86650caa050403f81e3199209dc1f3407f8caa197495282ba806f038c07c8195001a037c0bb8037000a0734415403781c603e422d80df032a05dc17683d5001a034c002924503a24ae433c8161006e197c26887290d561c4201bc1610cea19e407083d50112132427284ef00fe00dc38840d3832a003406940df8e42116c071839301be18bc5e082cd0c52195c30280f9032a00342518147026220aa06fc6050112178c070849701be4aaa071c39306fa03b400280e281db0bb41738075032a182c01d80f701021e2c210828281c70df417682e708b6065400680e30df600ec0fd82f505da0b9c0ca803b0a821e2c332806909460202071c37d05ea038c390854081c7116c1be82ed05ce065400686650a6e16842cf884f0076128c3c5842100d21bac16282c90d65037e07c8195001a0b3449a8bc10c0a0484251866501a700144154081832a003404040c9832a00ec3c58783001a0b5c191834100d20324040c081058203da064c195016600ec0608177129e24ac30185e30cae0c8c2d1854105ae0d04325802f0946051c91885f1077d030616b8323068224ac2d18121000a48c205fc07501ea030a058c08517b9024e260809280e744c401e851307f221dc20280bf0d26236446a8115106623f4058913312c644dc841854d01760c840e3807281631a4c89b83f90d8602c205fc685225644c401e851310ee1014841869311b2235489b8861124602c436c83e101761b0c019904305ba015471385b7009603b40c8841c816344cc8959131007a02c4019805509ae42cc2db811d227102c6898803d225644cc1fa84c10db244b40589043044a018c530820521661a1408e81152272162c21d8ee2816344ac898803d044a018c20c8204814f01041df409985ea124200ac0150d220bc41cd886c811b015452b40738d6e1c8c33f875e807b44d402b9135006601cc1fa803d08ca43ea038c03d0d0a43ea01ec071007a1adc361913507ea13048a7869309961c8c8b4826100923d442498417018100f689a803d229e130403dc057006501ce0248f50807b01c43499169226a1b640399161101a00f2039c69322d201c439d81eb09f21a4c8b480710e7644d48b3826903ee450c52d90bd009e01240318f511cd2001408f84731dd6144460c8439074624aa038c03300ae44d2030c5df047900fe02a8032807b014c85e40358eb609a433440338066029c89e4033806600d40384033a292037c01e803321ed00f6053913d03ee00f40fb803f00c201c6069904880c307dc030803d807a4552030c1f712da00fe8a48093017e032201dc67b257100d63258442806703bc01a9089007600cc8aa403ba2b2144c01a90890d26456c04d873b064202c477384391cf615340e3830a806b00d48ac80f300764554897826922ae1a4c0a7915a8077144c43b807300c2)))) (q (q (ReplayFast.packedGroup 6 0xae85b800d1e91009600880a28047043c85a4011810a0044053802f0023000c24d801101a6000c0158023004a00cc1a48018804b000c012802321e200447a2802b010200f423d80370192040400c82df0e720f0c821403780be00aa011c0030022008c01981bd0bba010a015c0110056000c02b80330502010a015c003010a011c8964025804a004400180850f22012400c40258006008c33e80328047000c54c8011804a008c00880850bd500960118011000600cc02b8018804706f42ee80110006008c04281b0804703cc0298019800602c2008c011093608ac050806e80230fdc23280190006025c019801100da2692008c02300222552011c55d0a4632ba008c0110e72126c25e80cd092e020c13d82970151006624d80850032164401180610082000c01e80c9000600cc002805909360fdc06080250c3a43c48998ee30b1644aa012c00300f500660188003010a010401f40038e8212e4045850501160a0401b803909720c3418b857308ba1d0424d808507ee030c5c6829d000608bc052808d0c9e05a40ac82b105ba16ac00c80a90e2602bc01587e909ee033c3c18721004a02248be8229222646e48dd90690cce468a044c08903fe222c4218057010a1bf2044c0850675009624d8693004a44a48209111224e447c0fa9124804b1a4c24d808503fe009411491b320ee3c348eb858b23a9009644888eb2576222c42186930936022421180251db23c047888dbd1e25022624d805708c245e423b919c8033030c14e8d51018615dc22e857309720c3404580c3171a0a741fb8003014a193c15885cb097a02244228317011a056412e816f0502126c04f8b2116fa1d04034878308ae0062052c0ad014a12f401582c5019e0dc4959408b8116082422e80d50d2603ea06ac085041d022e25c830d062e15cc22e874101aa05640d5811f011609ac3438b8d006e097c20d408b811608b406a85730e8212e418b830d02b2047c0d5845d181e10c45c5841a81ab12e418b830d05d625aa069d13300923d3a023d12b008e3d1201dc24102ca1a1401d40478092034c02385dd0d2e012c042829308ba00ca023c04701a9034e02380d301ab1a4c867845d0e39034e025869300b20fe43a080d301aa117414080e081ab02140e0918e81a7194c140918e81431d042b483210ade0c2a04bc085008102363278c770561008e2f080228087014c02140378e66008c01b810508220774000803305e6056434780ff010214c40f28319061e02141fb849b1986023400e853103ca1a3c383812701a601a41bc82c30d5e116427386571c221c4a01bc0230396021401b80a100ae02142088b95230900de34b80370046072c2088baa806f008c0e5802f00f5008e04b8057027e04c40428023046a43c2011c13f006e044c06a8097010a008c053912c80471a5c841904300963d1424d913308ee28cc0028ee3087235b409a869311a244dc4218091038a06bc6ac80231082099411780af0595044e0408085022504fe09f813180021f2c2988442812f021409881410d1e048449d82af0526090404b85570b3e22620a0c131010a45f409f803300822dc2098c131005e00ca098c131027f030c14e8cc5171a35ec01b83f700060abc04080d508ba0c5c3078179057e0b1400c80a9014a12f40c7816f164104c60988121010a12741f5804f02a6003c14d83c70d2602dc4179012826302f40904037806e0fdc2328196817b0a746c64037806e02f2089c499225500de089803100aa021401b411387ee330c24d868101aa1ccc04080851af611745c68577053a0c5c098824b108211342958113103a1dac09f80191d4504fe3c480ad019a133c27841398c2a099c136918a8183021406041318a1617a45f8412d862e0a32081c0e3010a040a08fc1090421043e822800d1e8d040613683e881ff1ccc292876f0b36142a079d0bf0d26130485b40d99e9a003482540c9819203cc01940c9819204047aa40c9821e451c064916501b200f408f822500c5032609685dd023e032206cc6cf01fe454c09880d901fe454c08f80630d2645b4231812c81b3036484741318ea643fa06cc11f00c622b48a380d9001a04b65cb90c081b3414c08f8063000a3bb41fa869322da1afc73480d9025711cc28f406f96e639a40de84c7050201bc2e9839e8237090408d41298d0a060a093c2530e09038e0719230823b002408e40cb889e032a02dc3e300b50486000803281e309ac07840078326261c1ae802907ee4ae4003411f809e44e2087c1011eaa44e4085c50300f50406024913881ff03fc04291650e42192c8a388c120a503fe519808681f712d48c78055219d03e60288fe681ef00a487a40f580923b8a079c057227103be2818f5281db013c110806281cf014c85b40e3a466167421740b98a2e02e2070c697006502d601780a6810f1304019407f809200147a3407d80f6028c03cd12b00fe06f42d58079228a1b6434290f3030a4504895826907ea1afc29f803d00a642d4006850f208a136c89f40798d26227203bc4ad01cd019e024912c808706dc79b403b880e169435640098e7e114c004844f00750026004866306d6485c014800d00f2110a01dc7b5005e1a5c08540098cfe1ae403b894f25560cf403c873f06d60024070838d0fa20ecc01d804307120c1c161830307fa02d403e40438dea) (q (ReplayFast.packedGroup 6 0x1ecc007865d00ed005e59c80030002010c005801722de44ec83291a5234e00ec8d686c10e7e233200bc0010d22013c1fa8017225a411c8a6803b244e032200bc6911712005c00c404f80061e3a021c00b0086013c001868b002e023a027c0430002031c89d40438ea60c4c4334041800603da01dc5bb06b602e2006c00d000a02d401c400d8006003201ac4c108fa003c243402b800600a438184b70075009e09b84cd19264402012c0931e89007e28a8a5e8037006c00f86970086107c5ee869300ae01240778032803f006c34186d90e42010c05f401b8006010c34b86930016016401290512086411400d80611821006e021869300161a5c82880bb05ba1cec015904508720c84086801b083e007c3d481e50f3240ec2b18362803f000c01584390806235449188d110861a5c00580432096410c3499051007a014c3a790330f3e007c08e802720a608bc34e81112099009600180590056010c34b800b083e00d40129131227e0c8405d873b07020b74020803d1832179c46a8053124642ec3a78751023a1e7c3ed80c90f2e1f748af867f0d6e1c8c02e811104061bb2020c0030d2e010c20f802501761cec190913f226200ac00d86810f52120c0f2879917aa1e5c01982f70ac6206441c80490ffe21048af8f4d146a1ca435b84dc806b000c02c80430d2e002c20f8041006a44ac19080bb05ba017c2a6804f18320186340848300f5013e89584ff11ee2164027805301d6018c85a81330e01017e39d832100861a5c0e3830b0145010602c802b008610e428a840311aa23f449184ff0a9a01040218697083e2f7419080bb0e760b743cc879f0f521d3c01e40598006010c34b806100be000c03080430d2e0164031802b083e019c012913f0e7601a436c8b8b0ce239a4038812b05ed01a6001892e80cf0184021869700b2018c0158593225601e403d4061800600ac021869700161a4c82890432096411481485af0e7600f4338807a80b3000c01580430d2e002c349805920a2412c82290290b5e014439d803d0ce200ca02cc00300861a5c02c805fa10a420c020908a80b3000c02186970dfe00ac02186970b261b1a021c00300520b8c0214047800602f40144043808e000c3498043005209045c681230859011e001827100510066001802904821a1410b8d751d620b3c00c4043800600a412084bb0d2612cc5c6846502b900fe0728c3f0e8e2612015c697005600fc771804300c603f436782048087000c34b800b208644c4002844318c21afc2638941225500fe0158697007e010c0248eb28087000c0158697007e002c7698ee90082042c77240418d2e015c027803303d2018a01fc02b00061a5c00580570092013c0198063013a001403f8f2903d23d32015c0030d2600a4120816505c63bec011cb8d009e03c200cc003005202dc14d8980801b0594014400b8006006401f802f0046130401f8695000200ac01183f3016603740058011001a463c8828f5b0e7606e409c918b08fe204443d8909090d00fe0118041007e00cc0498f45001a2f7a020c07b007f1304011402b8166008c0158855098201243258f68805702cc011864b033d008e0598023005600cc06e8057002500ae06e80b300461a5c017916f002245f2011c0b3004600ac01ac199012900ae01181b107ea008c35f8331007a009406d8bdc80470104011912d00a60124015402387c2000c2fc80410166008c021803f030a0a1c01e8513006a012408a403580b200d407a800308721b1416e8049017601d2021c0b300fa44aa011c041016603740118041050e00f4021803f0082036a021c00300823d14143800d00e642cc2398e6914c100fe001804101ba44c402480d900a642ea011c6a1004500e60338f48806f140c019402580060782008c025002600440058697006e00345ac82f517fe1a5439a83f3007246840dc81c480730fcc34a8735000210f417a800d094e00e40e2919c807316dc0c982f5001a2d2423b8511050a1cd434081c50ee2442c7b185ef04da308201bc6950d2e1cd482b906107e602440dc81c5108201442618f8f099a04ba012c01300020044005802520aa40f43ac802d20c62d2482e86970d2a415c0dd9060804b0034035815f0002144c0258f3f005a3d945a4820d02fd004e001801320aa00648954013800600440058013208600a4012905f006e418c2db804b09ae3cac82e800f04fa0f1a01bc003004a00a4758925703ce253c61e811b00d100960018029003b04641114013800600340098029152d004e00682f10026007406b8f4508f2000c0398f45012644b2008c00320b60044898801988d600a2008c00322e64624005905b001a3d7423c8001220e00b434b869522fe465c1f9873b03721e0c8c98285094e244c0d780d10ffa308a005c003001600a41208ea90031002e0088b350006002c01291890066048488291710d2e1a54016917d231e46441f9873b081a06e48c5803708fe192c7ad4037800646247138cf101324632012c0550021002e005801101662cd2005c00b003319bc82c400b800600a4348801700163ac409e82f1187e08641f6838f025a08ea008c1a92165001e001917f20b644c4003813d00260bc475881090205000e008826b010a013c00183bf012e000e0128019000600dc35f80110a1e138201bc0030022026a012c0030049) (ReplayFast.packedGroup 5 0x7c09d8a1e803f000c0fb802900120c54008c003003e0fe40fb80290012004434b800d0276000c0fb80290012145434b800d00a2000c0fb8029001222dc42b401f80060fe40fb80290012004428a8697001a007c02888b71f45007e00183f9002214540fb802900121a5c006804b07e61a5400f82ad031a4a74239805108be23e447b8891108621640108f5f0c4e1d942b540218a2a20fc01088b71d89008600181f7005200241188135192200840748265015e1b8200fc00303ee00a400485150d2e003401688b70729004e82c801120a9002600a84c10026002c00f868900460024019803d012601ec7a29043093e1adc12c401f803e00aa019c01f0ae200ae03d9132802700cc011801f005600f403d91332256004c004867f0a262c8c16f861708be02aa015c7350066015c340801f06f644ca004c03303ee16e42db80090061008e00a80870006050a00fc019002a009400f89612255007e00180192262005c019847700160154821801f21660ab45c88cf1019223642d5894f06d6218416e88f502f5006602b8033002f130400a40098012032200ac01b001b000c00680b5005200e400a802f014e0056001800d005244b402b8003001a00a405a912d006600540648017227623140734017800602d400680290066005406480030d820034014912d2296002c8238941098e028a00ac003016a00340148033225a0054076914c802b000c0068029016a005489d803300060034014912d008209a400590470ab20d3401e40158006003401480b5006d003600a800d00ca0034000827101bd005600a817322dd00560018001225a00348be917f002a460423b8017125a460c26b85b7230e12cc5959185102a424a00bc0150002088c8964015800244b42598119022d0036000800d002a00748964015801a007400680010a62265a006c003002a005c00690d90002452c75884b30d0a090429a86bf1716016c00c8727007e003c236802b1b1900560018001001a452c0d3873b022d0036000800d0d0a005436c9150802b1a1475884b30482461483f8317018a0be2006c7750d0a003428880151d62090475483bd1966090434283d723fe30fc072811b130900562888001007a144c28b913b208e0f5c8ff8014801b0034000912d00921d4c7a4400d8d0a003475882410076008c849907f062e03140248f308047154c89188f910ca008c02189371535010e1208ea91d621a1482b907f062e031411c40238482008c778403b863a41fa00bc017000214c400e8b76802f2ce40298003002e0fe40ab8001225a45fc75884b304821a144e78535230e1984219820b0d7e18f45c480190e4e))) (q (ReplayFast.packedGroup 4 0x2624120812920fe3bd407182eb068604d45e38aff164e0e441f24013800600148838001007644c2008c003000a441c0009131096624c2004c01b001a13040088003000a002408a8121034a45c2008c00900360034008912b14ca03e2008c003000a26dc08a4009803600340028001004d00160028013002e1bc400b80110011007e26084868027006c0068005098222942434009800600147ae8021020d001639080130046001400d800d0276424431d8010800b008c00280090016006c3668010801300140059054800b000c0fb80290012008c009802d01ba007c8bd801b001a0fcc42a873b0b6e06e48ba81ed22ee049419880051dde096c1188433089635643ea884305ba1b2200fc01f0047000c011801322e6008401581f7005200248c4873b003600341f981b9232611dc0028ef5046204d428f9195024a26a4395847104b500ae001800b20b5008e0019097002604ec006800303ee00a434b80088043000c0fb8029108e0022009c00303ee00a40048aab0026007e00b80108027000c0fb8029091e0022008c3f90022002c0094011800600440fb80290012287c00181f70052002428a8011003e425400d800d116e3fac026803107e61cec0dc80451eb620fc7798231026a186c8c68125066210ac0e2401f800607dc01480090022) (q (ReplayFast.packedGroup 2 0x482000c0570001000e0008003000a00a400c4005805e000600a9245000a000400d800d001e00946c6829d003d001600d800d0016001c0048005026e40f41cb80cb11da44141ec9108800f000c0029107000244c400e80030026425c00483f9000a441c00880012262003400380dd09663ac48ca86450a8e) (ReplayFast.packedGroup 0 0xa8001000a00d40014005808e00060018001002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37318 : (runProg 6 (evenMask 217) (s37318,get4 s37318 0) p37318).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6263 := (m.poolC false [10, 36] [63] 0 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 53] [63] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  intro h5 h9 h50 h51 h57 h67 h73 h85 h89 h116 h119
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u3 := (R u5 (R u1 Z8 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s37318 := ⟨⟨⟨⟨⟨⟨(R u65 Z23 65),Z3208,Z7137,(R u65 Z23 65)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4732,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5363,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2364 48),Z6372,(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩,⟨⟨(R Z295 u69 69),Z3460,Z7318,(R Z295 u69 69)⟩,⟨(R Z1142 u85 85),Z4862,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1945,Z5743,Z1945,Z1945⟩,⟨(R u116 (R u113 Z2550 113) 116),Z6584,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩⟩,⟨⟨Z505,Z3706,(R Z7502 u85 85),Z505⟩,⟨Z1353,Z4992,Z1353,Z1353⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6029,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u119 Z2822 119),Z6846,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z676,Z3992,(R Z7655 u85 85),Z676⟩,⟨(R u96 Z1546 96),Z5167,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2240,Z6174,Z2240,Z2240⟩,⟨(R u51 Z3016 51),Z7017,(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),(R u48 (R u32 Z3280 32) 48),Z7165,(R (R Z162 u2 2) u3 3)⟩,⟨(R u51 Z945 51),Z4754,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨Z1770,Z5476,Z1770,Z1770⟩,⟨(R u48 Z2407 48),Z6412,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z336,Z3514,Z7362,Z336⟩,⟨(R Z1195 u85 85),Z4903,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1970,Z5815,Z1970,Z1970⟩,⟨(R u116 Z2670 116),Z6641,(R u116 Z2670 116),(R u116 Z2670 116)⟩⟩,⟨⟨Z544,Z3763,Z7545,Z544⟩,⟨(R u89 Z1402 89),Z5025,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2162,(R Z6056 u85 85),Z2162,Z2162⟩,⟨(R Z2866 u52 52),Z6894,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z714,Z4092,(R Z7687 u85 85),Z714⟩,⟨(R u32 Z1580 32),Z5215,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2280 112),Z6216,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3056,Z7055,Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3351,Z7213,(R Z191 u67 67)⟩,⟨(R u116 Z1019 116),Z4774,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1845,Z5537,Z1845,Z1845⟩,⟨(R u48 Z2458 48),(R Z6463 u85 85),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z375,Z3614,Z7422,Z375⟩,⟨(R u96 Z1241 96),Z4924,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u119 Z2015 119),Z5871,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u113 Z2724 113),Z6734,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z595,Z3847,Z7592,Z595⟩,⟨(R u96 Z1445 96),Z5067,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2183,Z6098,Z2183,Z2183⟩,⟨(R u113 (R u89 Z2939 89) 113),Z6950,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨Z742,Z4212,Z7777,Z742⟩,⟨(R u32 Z1630 32),Z5248,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2317,Z6284,Z2317,Z2317⟩,⟨(R (R Z3130 u53 53) u57 57),Z7081,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨(R u5 Z257 5),Z3420,(R Z7236 u85 85),(R u5 Z257 5)⟩,⟨(R u5 Z1050 5),Z4808,(R u5 Z1050 5),(R u5 Z1050 5)⟩,⟨(R (R Z1892 u33 33) u53 53),Z5658,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u112 Z2479 112),Z6538,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z472,Z3654,Z7460,Z472⟩,⟨(R Z1330 u25 25),Z4956,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u48 Z2048 48),Z5974,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2775,Z6785,Z2775,Z2775⟩⟩,⟨⟨(R u5 Z627 5),Z3874,Z7615,(R u5 Z627 5)⟩,⟨(R u89 Z1499 89),Z5128,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2224,Z6133,Z2224,Z2224⟩,⟨Z2989,(R Z6979 u85 85),Z2989,Z2989⟩⟩,⟨⟨Z774,Z4512,Z774,Z774⟩,⟨(R u96 Z1651 96),Z5280,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2341,Z6330,Z2341,Z2341⟩,⟨Z3167,Z7104,Z3167,Z3167⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3234,Z7143,(R u65 Z64 65)⟩,⟨Z923,Z4736,Z923,Z923⟩,⟨Z1751,Z5388,Z1751,Z1751⟩,⟨(R u112 Z2378 112),Z6381,(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨Z299,Z3488,Z7324,Z299⟩,⟨(R Z1146 u85 85),Z4867,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1951,Z5749,Z1951,Z1951⟩,⟨(R u113 Z2554 113),Z6600,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z509 u73 73),Z3716,(R Z7507 u85 85),(R Z509 u73 73)⟩,⟨(R Z1381 u25 25),Z5004,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R Z2131 u73 73),Z6036,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨(R u119 Z2829 119),Z6858,(R u119 Z2829 119),(R u119 Z2829 119)⟩⟩,⟨⟨Z680,Z4024,(R Z7660 u85 85),Z680⟩,⟨(R u96 Z1556 96),Z5184,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2248 48),Z6180,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3031,Z7038,Z3031,Z3031⟩⟩⟩,⟨⟨⟨Z178,(R u112 (R u96 Z3306 96) 112),Z7175,Z178⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4759,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1796,Z5493,Z1796,Z1796⟩,⟨(R u112 Z2428 112),Z6429,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z3528,(R Z7399 u85 85),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1210 32),Z4907,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1974,Z5840,Z1974,Z1974⟩,⟨(R u116 Z2674 116),Z6684,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z3816,Z7566,(R (R Z559 u67 67) u73 73)⟩,⟨Z1406,Z5040,Z1406,Z1406⟩,⟨Z2167,Z6065,Z2167,Z2167⟩,⟨(R u119 (R u116 Z2873 116) 119),Z6904,(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩⟩,⟨⟨Z718,Z4124,Z7738,Z718⟩,⟨(R u96 Z1600 96),Z5220,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2287 112),Z6232,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u116 Z3080 116),Z7063,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z200 1) 5),Z3359,Z7219,(R u5 (R u1 Z200 1) 5)⟩,⟨(R u116 Z1024 116),Z4779,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u116 Z1850 116),Z5586,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u48 Z2464 48),(R Z6468 u85 85),(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨Z380,Z3618,(R Z7427 u85 85),Z380⟩,⟨(R u96 Z1247 96),Z4929,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u119 Z2020 119),Z5934,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨Z2750,Z6740,Z2750,Z2750⟩⟩,⟨⟨Z606,Z3858,Z7597,Z606⟩,⟨(R u96 Z1452 96),Z5071,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2187,Z6106,Z2187,Z2187⟩,⟨Z2962,Z6962,Z2962,Z2962⟩⟩,⟨⟨Z748,Z4228,Z7788,Z748⟩,⟨(R u32 Z1636 32),Z5258,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2327,Z6294,Z2327,Z2327⟩,⟨Z3141,Z7087,Z3141,Z3141⟩⟩⟩,⟨⟨⟨Z267,Z3430,Z7257,Z267⟩,⟨Z1102,Z4816,Z1102,Z1102⟩,⟨Z1911,Z5692,Z1911,Z1911⟩,⟨(R u112 Z2483 112),Z6544,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z3665,Z7466,(R (R Z481 u2 2) u9 9)⟩,⟨(R u89 Z1337 89),Z4960,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u112 Z2064 112),(R Z5984 u85 85),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2779,Z6811,Z2779,Z2779⟩⟩,⟨⟨Z634,Z3878,Z7630,Z634⟩,⟨Z1508,Z5141,Z1508,Z1508⟩,⟨Z2228,Z6140,Z2228,Z2228⟩,⟨Z2993,Z6993,Z2993,Z2993⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4600,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1655 96),Z5298,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2345,Z6342,Z2345,Z2345⟩,⟨Z3181,(R Z7109 u85 85),Z3181,Z3181⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R u119 Z3251 119),Z7149,(R u65 Z68 65)⟩,⟨(R Z930 u81 81),Z4741,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1757,Z5433,Z1757,Z1757⟩,⟨(R u112 Z2388 112),Z6396,(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨Z308,Z3495,(R Z7333 u85 85),Z308⟩,⟨(R Z1173 u55 55),Z4875,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1959,Z5785,Z1959,Z1959⟩,⟨(R u113 Z2558 113),Z6611,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z519,Z3735,Z7529,Z519⟩,⟨(R u89 Z1390 89),Z5012,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2136,Z6044,Z2136,Z2136⟩,⟨(R u119 (R Z2836 u115 115) 119),Z6876,(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨Z695,Z4052,(R Z7666 u85 85),Z695⟩,⟨(R u96 Z1560 96),Z5192,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2259 48),(R Z6186 u85 85),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3041,Z7044,Z3041,Z3041⟩⟩⟩,⟨⟨⟨Z182,Z3326,Z7186,Z182⟩,⟨Z992,Z4763,Z992,Z992⟩,⟨(R (R Z1817 u67 67) u115 115),Z5498,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2432 112),(R Z6453 u85 85),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z354,Z3536,Z7410,Z354⟩,⟨(R u32 Z1218 32),Z4915,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1992,Z5852,Z1992,Z1992⟩,⟨(R u116 (R Z2678 u115 115) 116),Z6712,(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z3828,(R Z7571 u85 85),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1420 32),Z5058,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2171,Z6074,Z2171,Z2171⟩,⟨(R u113 Z2924 113),Z6923,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z723,Z4168,Z7745,Z723⟩,⟨(R u96 Z1604 96),Z5228,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2307,(R Z6246 u85 85),Z2307,Z2307⟩,⟨(R u116 Z3093 116),Z7068,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z3394,Z7225,(R u5 (R u1 Z207 1) 5)⟩,⟨Z1029,Z4789,Z1029,Z1029⟩,⟨(R u116 Z1856 116),Z5624,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u48 Z2471 48),(R Z6482 u85 85),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z386,Z3633,(R Z7433 u85 85),Z386⟩,⟨(R u89 Z1287 89),Z4933,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨Z2025,Z5956,Z2025,Z2025⟩,⟨(R (R Z2757 u50 50) u53 53),Z6747,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z614,Z3862,Z7603,Z614⟩,⟨Z1466,Z5097,Z1466,Z1466⟩,⟨Z2204,Z6116,Z2204,Z2204⟩,⟨(R (R Z2971 u50 50) u57 57),Z6968,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z763,Z4248,Z7801,Z763⟩,⟨(R u96 Z1643 96),Z5262,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2331,(R Z6304 u85 85),Z2331,Z2331⟩,⟨Z3153,Z7093,Z3153,Z3153⟩⟩⟩,⟨⟨⟨Z287,Z3436,Z7265,Z287⟩,⟨Z1121,Z4848,Z1121,Z1121⟩,⟨(R Z1923 u69 69),Z5706,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u113 Z2507 113),Z6564,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z497,Z3677,(R Z7489 u85 85),Z497⟩,⟨(R u89 Z1341 89),Z4964,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R u112 Z2071 112),Z6000,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2783,(R Z6820 u85 85),Z2783,Z2783⟩⟩,⟨⟨Z654,Z3883,(R Z7644 u85 85),Z654⟩,⟨(R u32 Z1521 32),Z5145,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2232,Z6152,Z2232,Z2232⟩,⟨Z2997,Z7004,Z2997,Z2997⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4652,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5306,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2349 48),(R Z6353 u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3190,(R Z7115 u85 85),Z3190,Z3190⟩⟩⟩⟩,⟨⟨⟨⟨Z87,(R u119 Z3255 119),Z7155,Z87⟩,⟨(R Z934 u81 81),Z4749,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1761,Z5459,Z1761,Z1761⟩,⟨(R u48 Z2402 48),(R Z6402 u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z320,Z3505,(R Z7340 u85 85),Z320⟩,⟨Z1191,Z4889,Z1191,Z1191⟩,⟨Z1966,Z5809,Z1966,Z1966⟩,⟨(R u116 Z2666 116),Z6624,(R u116 Z2666 116),(R u116 Z2666 116)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3759,Z7536,(R (R Z534 u3 3) u9 9)⟩,⟨(R u89 Z1398 89),Z5017,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2150,Z6050,Z2150,Z2150⟩,⟨(R (R Z2861 u52 52) u55 55),(R Z6889 u85 85),(R (R Z2861 u52 52) u55 55),(R (R Z2861 u52 52) u55 55)⟩⟩,⟨⟨Z704,Z4068,(R Z7672 u85 85),Z704⟩,⟨(R u32 Z1575 32),Z5208,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2273 112),Z6201,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3049 u115 115),Z7050,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩⟩,⟨⟨⟨Z187,Z3335,Z7194,Z187⟩,⟨(R Z1015 u52 52),Z4769,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1822,Z5506,Z1822,Z1822⟩,⟨(R u112 Z2436 112),(R Z6458 u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z360,Z3578,Z7415,Z360⟩,⟨(R u96 Z1232 96),Z4920,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u119 Z2009 119),Z5865,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u113 Z2712 113),Z6723,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z588,Z3832,(R Z7577 u85 85),Z588⟩,⟨(R u32 Z1431 32),Z5063,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2178,Z6090,Z2178,Z2178⟩,⟨(R u113 Z2933 113),(R Z6934 u85 85),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z737,Z4192,Z7771,Z737⟩,⟨(R u96 Z1608 96),Z5237,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2313,Z6263,Z2313,Z2313⟩,⟨Z3109,Z7074,Z3109,Z3109⟩⟩⟩,⟨⟨⟨Z247,Z3412,(R Z7230 u85 85),Z247⟩,⟨(R u116 Z1035 116),Z4803,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1866,Z5636,Z1866,Z1866⟩,⟨(R u112 Z2475 112),(R Z6489 u85 85),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z404,Z3641,Z7454,Z404⟩,⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),Z4941,(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,⟨(R u48 Z2041 48),Z5964,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2768,Z6762,Z2768,Z2768⟩⟩,⟨⟨(R u5 Z620 5),Z3866,Z7609,(R u5 Z620 5)⟩,⟨Z1482,Z5110,Z1482,Z1482⟩,⟨Z2212,(R Z6124 u85 85),Z2212,Z2212⟩,⟨Z2982,(R Z6973 u85 85),Z2982,Z2982⟩⟩,⟨⟨Z769,Z4408,Z7817,Z769⟩,⟨(R u96 Z1647 96),Z5266,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2337,Z6318,Z2337,Z2337⟩,⟨Z3157,Z7098,Z3157,Z3157⟩⟩⟩,⟨⟨⟨Z291,Z3452,Z7284,Z291⟩,⟨Z1138,Z4857,Z1138,Z1138⟩,⟨Z1931,Z5723,Z1931,Z1931⟩,⟨(R u113 Z2516 113),Z6571,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z501,Z3699,Z7494,Z501⟩,⟨Z1348,Z4972,Z1348,Z1348⟩,⟨Z2083,Z6020,Z2083,Z2083⟩,⟨(R u119 Z2815 119),(R Z6826 u85 85),(R u119 Z2815 119),(R u119 Z2815 119)⟩⟩,⟨⟨(R Z668 u69 69),Z3976,(R Z7650 u85 85),(R Z668 u69 69)⟩,⟨(R u32 Z1532 32),Z5151,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2236,Z6164,Z2236,Z2236⟩,⟨Z3005,Z7011,Z3005,Z3005⟩⟩,⟨⟨Z894,Z4696,Z894,Z894⟩,⟨Z1712,Z5312,Z1712,Z1712⟩,⟨(R u48 Z2360 48),Z6362,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3201,Z7129,Z3201,Z3201⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81),Z3210,Z7138,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81)⟩,⟨Z920,Z4733,Z920,Z920⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5368,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2375 112),Z6373,(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨(R Z296 u69 69),Z3462,(R Z7320 u85 85),(R Z296 u69 69)⟩,⟨(R Z1143 u85 85),Z4863,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1946,Z5744,Z1946,Z1946⟩,⟨(R u116 (R u113 Z2551 113) 116),Z6592,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩⟩,⟨⟨(R Z506 u73 73),Z3708,(R Z7503 u85 85),(R Z506 u73 73)⟩,⟨Z1359,Z5001,Z1359,Z1359⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6030,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u119 Z2823 119),Z6848,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z677,Z3996,(R Z7657 u85 85),Z677⟩,⟨(R u96 Z1547 96),Z5177,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2241,Z6176,Z2241,Z2241⟩,⟨Z3026,Z7028,Z3026,Z3026⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),(R u48 (R u32 Z3283 32) 48),Z7170,(R (R Z163 u2 2) u3 3)⟩,⟨(R (R Z957 u3 3) u17 17),Z4755,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u51 Z1771 51),Z5479,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u48 Z2408 48),Z6413,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z346,Z3515,Z7370,Z346⟩,⟨Z1201,Z4904,Z1201,Z1201⟩,⟨Z1971,Z5816,Z1971,Z1971⟩,⟨(R u116 Z2671 116),Z6644,(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z545,Z3764,Z7551,Z545⟩,⟨Z1403,Z5027,Z1403,Z1403⟩,⟨Z2164,Z6061,Z2164,Z2164⟩,⟨(R u119 (R u116 Z2867 116) 119),Z6896,(R u119 (R u116 Z2867 116) 119),(R u119 (R u116 Z2867 116) 119)⟩⟩,⟨⟨Z715,Z4100,Z7733,Z715⟩,⟨(R u32 Z1581 32),Z5216,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2281 112),Z6221,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3075,(R Z7056 u85 85),Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3352,(R Z7215 u85 85),(R Z192 u67 67)⟩,⟨Z1021,Z4775,Z1021,Z1021⟩,⟨Z1846,Z5540,Z1846,Z1846⟩,⟨(R u48 Z2460 48),(R Z6464 u85 85),(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨Z377,Z3615,(R Z7424 u85 85),Z377⟩,⟨(R u96 Z1242 96),Z4926,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2016,Z5872,Z2016,Z2016⟩,⟨Z2734,Z6735,Z2734,Z2734⟩⟩,⟨⟨Z599,Z3848,Z7594,Z599⟩,⟨(R u96 Z1446 96),Z5068,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2184,Z6100,Z2184,Z2184⟩,⟨Z2946,Z6951,Z2946,Z2946⟩⟩,⟨⟨Z743,Z4216,Z7779,Z743⟩,⟨(R u32 Z1632 32),Z5253,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2318,Z6288,Z2318,Z2318⟩,⟨(R (R Z3131 u53 53) u57 57),Z7082,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨Z261,Z3422,(R Z7237 u85 85),Z261⟩,⟨(R (R Z1064 u17 17) u53 53),Z4810,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1899,Z5671,Z1899,Z1899⟩,⟨(R u112 Z2480 112),Z6540,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z475,Z3656,Z7461,Z475⟩,⟨Z1333,Z4957,Z1333,Z1333⟩,⟨(R u48 Z2050 48),Z5978,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2776,(R Z6806 u85 85),Z2776,Z2776⟩⟩,⟨⟨Z628,Z3875,Z7616,Z628⟩,⟨Z1502,Z5133,Z1502,Z1502⟩,⟨Z2225,Z6134,Z2225,Z2225⟩,⟨Z2990,(R Z6980 u85 85),Z2990,Z2990⟩⟩,⟨⟨Z775,Z4536,Z775,Z775⟩,⟨(R u96 Z1652 96),Z5287,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2342,Z6332,Z2342,Z2342⟩,⟨Z3175,Z7105,Z3175,Z3175⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z3235 u55 55),Z7144,(R u65 Z65 65)⟩,⟨Z926,Z4737,Z926,Z926⟩,⟨Z1753,Z5397,Z1753,Z1753⟩,⟨(R u112 Z2385 112),Z6384,(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨Z300,Z3489,Z7325,Z300⟩,⟨Z1147,Z4871,Z1147,Z1147⟩,⟨Z1954,Z5752,Z1954,Z1954⟩,⟨(R u113 Z2555 113),Z6602,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z510 u73 73),Z3719,(R Z7510 u85 85),(R Z510 u73 73)⟩,⟨(R Z1383 u25 25),Z5005,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R Z2133 u73 73),Z6038,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨(R u119 Z2833 119),Z6860,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z692,Z4028,(R Z7662 u85 85),Z692⟩,⟨(R u96 Z1557 96),Z5185,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2249 48),Z6182,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3032,Z7039,Z3032,Z3032⟩⟩⟩,⟨⟨⟨Z179,(R u112 (R u96 Z3309 96) 112),Z7179,Z179⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4760,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R Z1812 u115 115),Z5494,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2429 112),Z6432,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨(R Z351 u67 67),Z3531,Z7402,(R Z351 u67 67)⟩,⟨(R u32 Z1212 32),Z4910,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1975,Z5841,Z1975,Z1975⟩,⟨(R u116 (R Z2675 u115 115) 116),Z6686,(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z3823,(R Z7568 u85 85),(R (R Z560 u67 67) u73 73)⟩,⟨Z1411,Z5053,Z1411,Z1411⟩,⟨Z2168,Z6066,Z2168,Z2168⟩,⟨(R u116 Z2879 116),(R Z6905 u85 85),(R u116 Z2879 116),(R u116 Z2879 116)⟩⟩,⟨⟨Z719,Z4148,Z7739,Z719⟩,⟨(R u96 Z1601 96),Z5224,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2295,Z6238,Z2295,Z2295⟩,⟨(R u116 Z3086 116),Z7065,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z3382,Z7220,(R u5 (R u1 Z201 1) 5)⟩,⟨(R u116 Z1025 116),Z4780,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u116 Z1852 116),Z5597,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u48 Z2465 48),(R Z6474 u85 85),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z382,Z3619,(R Z7429 u85 85),Z382⟩,⟨Z1250,Z4930,Z1250,Z1250⟩,⟨Z2021,Z5942,Z2021,Z2021⟩,⟨Z2754,Z6743,Z2754,Z2754⟩⟩,⟨⟨Z611,Z3859,Z7598,Z611⟩,⟨(R u96 Z1456 96),Z5072,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2188,Z6108,Z2188,Z2188⟩,⟨Z2965,Z6963,Z2965,Z2965⟩⟩,⟨⟨Z749,Z4232,Z7794,Z749⟩,⟨(R u32 Z1637 32),Z5259,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2328,Z6296,Z2328,Z2328⟩,⟨Z3146,Z7088,Z3146,Z3146⟩⟩⟩,⟨⟨⟨Z284,Z3432,Z7258,Z284⟩,⟨Z1105,Z4828,Z1105,Z1105⟩,⟨(R Z1919 u69 69),Z5697,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u112 Z2484 112),Z6552,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3668,Z7480,(R (R Z483 u2 2) u9 9)⟩,⟨(R u89 Z1338 89),Z4961,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u112 Z2065 112),Z5990,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2780,Z6815,Z2780,Z2780⟩⟩,⟨⟨(R u5 Z638 5),Z3879,Z7631,(R u5 Z638 5)⟩,⟨(R u89 Z1511 89),Z5142,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2229,Z6142,Z2229,Z2229⟩,⟨Z2994,Z6996,Z2994,Z2994⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4620,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1656 96),Z5303,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2346,Z6346,Z2346,Z2346⟩,⟨Z3182,(R Z7110 u85 85),Z3182,Z3182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),(R u119 Z3252 119),Z7150,(R u65 Z69 65)⟩,⟨(R Z931 u81 81),Z4744,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1758,Z5436,Z1758,Z1758⟩,⟨(R u112 Z2389 112),Z6398,(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨Z309,Z3496,(R Z7334 u85 85),Z309⟩,⟨Z1180,Z4876,Z1180,Z1180⟩,⟨Z1960,Z5788,Z1960,Z1960⟩,⟨(R u51 (R u49 Z2589 49) 51),Z6612,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨Z522,Z3741,Z7531,Z522⟩,⟨Z1394,Z5014,Z1394,Z1394⟩,⟨Z2144,Z6045,Z2144,Z2144⟩,⟨(R u119 (R Z2838 u115 115) 119),Z6881,(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨Z697,Z4056,(R Z7668 u85 85),Z697⟩,⟨(R u96 Z1561 96),Z5197,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2260 48),(R Z6188 u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3044,Z7045,Z3044,Z3044⟩⟩⟩,⟨⟨⟨Z184,Z3328,Z7189,Z184⟩,⟨Z1003,Z4766,Z1003,Z1003⟩,⟨Z1818,Z5501,Z1818,Z1818⟩,⟨(R u112 Z2433 112),(R Z6454 u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z356,Z3564,(R Z7411 u85 85),Z356⟩,⟨(R u32 Z1219 32),Z4916,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2002 u55 55),Z5859,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u116 (R Z2679 u115 115) 116),Z6718,(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨Z565,Z3829,(R Z7573 u85 85),Z565⟩,⟨(R u32 Z1425 32),Z5059,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2172,Z6076,Z2172,Z2172⟩,⟨(R u113 Z2927 113),Z6924,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z724,Z4172,Z7746,Z724⟩,⟨(R u96 Z1605 96),Z5230,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2310,(R Z6248 u85 85),Z2310,Z2310⟩,⟨Z3101,Z7069,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z211 1) 5),Z3395,Z7226,(R u5 (R u1 Z211 1) 5)⟩,⟨(R u116 Z1030 116),Z4792,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u116 Z1860 116),Z5625,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u112 Z2472 112),(R Z6484 u85 85),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z391,Z3635,Z7444,Z391⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z4934,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u48 Z2035 48),Z5958,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z2759 u50 50) u53 53),Z6751,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z616,Z3863,Z7604,Z616⟩,⟨Z1476,Z5101,Z1476,Z1476⟩,⟨Z2205,Z6118,Z2205,Z2205⟩,⟨Z2973,Z6969,Z2973,Z2973⟩⟩,⟨⟨Z764,Z4300,Z7809,Z764⟩,⟨(R u96 Z1644 96),Z5263,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2332,Z6310,Z2332,Z2332⟩,⟨Z3154,Z7094,Z3154,Z3154⟩⟩⟩,⟨⟨⟨Z288,Z3437,Z7267,Z288⟩,⟨Z1133,Z4849,Z1133,Z1133⟩,⟨Z1924,Z5707,Z1924,Z1924⟩,⟨(R u113 Z2508 113),Z6568,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z498,Z3679,Z7491,Z498⟩,⟨(R u89 Z1342 89),Z4968,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u112 Z2073 112),Z6002,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2784,(R Z6821 u85 85),Z2784,Z2784⟩⟩,⟨⟨Z660,Z3884,(R Z7645 u85 85),Z660⟩,⟨(R u32 Z1522 32),Z5146,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2233,Z6158,Z2233,Z2233⟩,⟨Z2998,Z7006,Z2998,Z2998⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4656,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5308,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2350 48),(R Z6354 u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3191,(R Z7116 u85 85),Z3191,Z3191⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3260,Z7156,Z141⟩,⟨Z936,Z4750,Z936,Z936⟩,⟨Z1762,Z5463,Z1762,Z1762⟩,⟨(R u48 Z2403 48),(R Z6404 u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨(R Z325 u3 3),Z3509,(R Z7341 u85 85),(R Z325 u3 3)⟩,⟨(R u119 Z1192 119),Z4896,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1967,Z5812,Z1967,Z1967⟩,⟨(R u116 Z2667 116),Z6628,(R u116 Z2667 116),(R u116 Z2667 116)⟩⟩,⟨⟨(R Z535 u9 9),Z3760,Z7537,(R Z535 u9 9)⟩,⟨(R u89 Z1399 89),Z5019,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2155,Z6052,Z2155,Z2155⟩,⟨(R (R Z2862 u52 52) u55 55),Z6891,(R (R Z2862 u52 52) u55 55),(R (R Z2862 u52 52) u55 55)⟩⟩,⟨⟨Z705,Z4072,(R Z7679 u85 85),Z705⟩,⟨(R u32 Z1576 32),Z5211,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2274 112),Z6202,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3050 u115 115),Z7051,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3337,Z7202,(R Z188 u67 67)⟩,⟨Z1016,Z4770,Z1016,Z1016⟩,⟨(R Z1839 u52 52),Z5507,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u112 Z2437 112),(R Z6460 u85 85),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z366,Z3589,Z7416,Z366⟩,⟨(R u96 Z1235 96),Z4921,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2010,Z5866,Z2010,Z2010⟩,⟨(R u113 Z2713 113),Z6724,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z590,Z3842,Z7588,Z590⟩,⟨(R u32 Z1432 32),Z5064,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2179,Z6092,Z2179,Z2179⟩,⟨(R u113 (R u89 Z2934 89) 113),Z6937,(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨Z738,Z4196,Z7773,Z738⟩,⟨(R u32 Z1627 32),Z5242,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2314,Z6274,Z2314,Z2314⟩,⟨Z3115,Z7075,Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u5 Z249 5),Z3413,(R Z7231 u85 85),(R u5 Z249 5)⟩,⟨Z1036,Z4804,Z1036,Z1036⟩,⟨Z1871,Z5645,Z1871,Z1871⟩,⟨(R u112 Z2476 112),(R Z6492 u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z405,Z3642,Z7456,Z405⟩,⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),Z4942,(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,⟨(R u48 Z2044 48),Z5966,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2770,(R Z6767 u85 85),Z2770,Z2770⟩⟩,⟨⟨Z621,Z3868,Z7610,Z621⟩,⟨Z1486,Z5116,Z1486,Z1486⟩,⟨Z2217,Z6129,Z2217,Z2217⟩,⟨Z2984,(R Z6974 u85 85),Z2984,Z2984⟩⟩,⟨⟨Z771,Z4444,Z7824,Z771⟩,⟨(R u96 Z1648 96),Z5267,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2338,Z6320,Z2338,Z2338⟩,⟨Z3158,Z7099,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z292,Z3454,(R Z7295 u85 85),Z292⟩,⟨Z1139,Z4858,Z1139,Z1139⟩,⟨Z1934,Z5727,Z1934,Z1934⟩,⟨(R u113 Z2518 113),Z6572,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z502,Z3701,Z7498,Z502⟩,⟨Z1349,Z4980,Z1349,Z1349⟩,⟨Z2084,Z6022,Z2084,Z2084⟩,⟨(R u119 Z2816 119),(R Z6827 u85 85),(R u119 Z2816 119),(R u119 Z2816 119)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z3980,(R Z7651 u85 85),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1533 32),Z5152,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2237,Z6168,Z2237,Z2237⟩,⟨(R u51 Z3007 51),Z7013,(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4700,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1723,Z5342,Z1723,Z1723⟩,⟨(R u48 Z2361 48),Z6365,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3205,Z7132,Z3205,Z3205⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z62 65),Z3211,Z7140,(R u65 Z62 65)⟩,⟨Z921,Z4734,Z921,Z921⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5375,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2376 112),Z6374,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨(R Z297 u69 69),Z3463,Z7322,(R Z297 u69 69)⟩,⟨(R Z1144 u85 85),Z4865,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1948,Z5745,Z1948,Z1948⟩,⟨(R u116 (R u113 Z2552 113) 116),Z6596,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩⟩,⟨⟨(R Z507 u73 73),Z3710,(R Z7504 u85 85),(R Z507 u73 73)⟩,⟨Z1360,Z5002,Z1360,Z1360⟩,⟨Z2110,Z6032,Z2110,Z2110⟩,⟨(R u119 Z2827 119),Z6854,(R u119 Z2827 119),(R u119 Z2827 119)⟩⟩,⟨⟨Z678,Z4000,(R Z7658 u85 85),Z678⟩,⟨(R u96 Z1548 96),Z5178,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2242,Z6177,Z2242,Z2242⟩,⟨Z3028,Z7029,Z3028,Z3028⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),(R u48 (R u32 Z3284 32) 48),Z7171,(R (R Z164 u2 2) u3 3)⟩,⟨Z967,Z4757,Z967,Z967⟩,⟨(R u51 Z1773 51),Z5480,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u48 Z2410 48),Z6418,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z3517,Z7375,(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1203 32),Z4905,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1972,Z5834,Z1972,Z1972⟩,⟨(R u116 Z2672 116),Z6649,(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z548,Z3811,Z7559,Z548⟩,⟨Z1404,Z5028,Z1404,Z1404⟩,⟨Z2165,Z6062,Z2165,Z2165⟩,⟨(R u119 Z2870 119),Z6898,(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z716,Z4104,Z7734,Z716⟩,⟨(R u32 Z1582 32),Z5217,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2285 112),Z6224,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3077 u52 52),Z7059,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z3355,Z7217,(R u5 (R u1 Z195 1) 5)⟩,⟨(R u116 Z1022 116),Z4777,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u116 Z1847 116),Z5541,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u48 Z2461 48),(R Z6465 u85 85),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z378,Z3616,(R Z7425 u85 85),Z378⟩,⟨(R u96 Z1244 96),Z4927,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u119 Z2017 119),Z5874,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2748,(R Z6736 u85 85),Z2748,Z2748⟩⟩,⟨⟨Z600,Z3849,Z7595,Z600⟩,⟨(R u96 Z1450 96),Z5069,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2185,Z6102,Z2185,Z2185⟩,⟨Z2958,(R Z6959 u85 85),Z2958,Z2958⟩⟩,⟨⟨Z745,Z4220,Z7780,Z745⟩,⟨(R u32 Z1633 32),Z5256,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2319,Z6290,Z2319,Z2319⟩,⟨Z3132,(R Z7083 u85 85),Z3132,Z3132⟩⟩⟩,⟨⟨⟨Z262,Z3424,Z7248,Z262⟩,⟨Z1095,Z4811,Z1095,Z1095⟩,⟨Z1900,Z5679,Z1900,Z1900⟩,⟨(R u112 Z2481 112),Z6541,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z478,Z3658,Z7463,Z478⟩,⟨(R u89 Z1335 89),Z4958,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u112 Z2058 112),(R Z5981 u85 85),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2777,Z6808,Z2777,Z2777⟩⟩,⟨⟨(R u5 Z632 5),Z3876,Z7617,(R u5 Z632 5)⟩,⟨(R u89 Z1504 89),Z5137,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2226,Z6136,Z2226,Z2226⟩,⟨Z2991,(R Z6981 u85 85),Z2991,Z2991⟩⟩,⟨⟨Z777,Z4564,Z777,Z777⟩,⟨(R u96 Z1653 96),Z5290,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2343,Z6338,Z2343,Z2343⟩,⟨Z3179,Z7106,Z3179,Z3179⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R Z3236 u55 55),Z7145,(R u65 Z66 65)⟩,⟨Z927,Z4738,Z927,Z927⟩,⟨Z1755,Z5414,Z1755,Z1755⟩,⟨(R u112 Z2386 112),Z6389,(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨(R u5 Z302 5),Z3491,Z7330,(R u5 Z302 5)⟩,⟨Z1148,Z4872,Z1148,Z1148⟩,⟨Z1956,Z5757,Z1956,Z1956⟩,⟨(R u113 Z2556 113),Z6604,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z512,Z3724,Z7522,Z512⟩,⟨(R u89 Z1388 89),Z5006,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R Z2134 u73 73),Z6040,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨(R u119 (R Z2834 u115 115) 119),Z6861,(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩⟩,⟨⟨Z693,Z4032,(R Z7664 u85 85),Z693⟩,⟨(R u96 Z1558 96),Z5186,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2254 48),Z6184,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3035,Z7040,Z3035,Z3035⟩⟩⟩,⟨⟨⟨Z180,(R u112 (R u96 Z3310 96) 112),Z7180,Z180⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4761,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1814 u67 67) u115 115),Z5495,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2430 112),Z6440,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z3533,Z7403,(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1215 32),Z4911,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1976,Z5845,Z1976,Z1976⟩,⟨(R u116 (R Z2676 u115 115) 116),Z6688,(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z3826,(R Z7569 u85 85),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1418 32),Z5056,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2169,Z6070,Z2169,Z2169⟩,⟨(R u116 Z2885 116),Z6908,(R u116 Z2885 116),(R u116 Z2885 116)⟩⟩,⟨⟨Z720,Z4152,Z7740,Z720⟩,⟨(R u96 Z1602 96),Z5225,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2301,Z6240,Z2301,Z2301⟩,⟨Z3088,Z7066,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z3392,Z7222,(R u5 (R u1 Z205 1) 5)⟩,⟨Z1027,Z4782,Z1027,Z1027⟩,⟨Z1853,Z5603,Z1853,Z1853⟩,⟨(R u48 Z2467 48),(R Z6476 u85 85),(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z383,Z3620,(R Z7431 u85 85),Z383⟩,⟨(R u89 Z1281 89),Z4931,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u119 Z2022 119),Z5951,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R (R Z2755 u50 50) u53 53),Z6745,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z612,Z3860,Z7600,Z612⟩,⟨(R u96 Z1457 96),Z5078,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2189,Z6110,Z2189,Z2189⟩,⟨(R (R Z2967 u50 50) u57 57),Z6964,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z761,Z4236,Z7796,Z761⟩,⟨(R u32 Z1639 32),Z5260,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2329,(R Z6301 u85 85),Z2329,Z2329⟩,⟨Z3147,Z7090,Z3147,Z3147⟩⟩⟩,⟨⟨⟨Z285,Z3433,Z7262,Z285⟩,⟨Z1114,Z4831,Z1114,Z1114⟩,⟨(R Z1920 u69 69),Z5701,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u112 Z2485 112),Z6557,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3672,Z7482,(R (R Z484 u2 2) u9 9)⟩,⟨(R u89 Z1339 89),Z4962,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨(R u112 Z2067 112),Z5992,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2781,Z6817,Z2781,Z2781⟩⟩,⟨⟨Z647,Z3880,Z7632,Z647⟩,⟨(R Z1516 u85 85),Z5143,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2230,Z6144,Z2230,Z2230⟩,⟨Z2995,Z7001,Z2995,Z2995⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4628,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1657 96),Z5304,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2347,Z6348,Z2347,Z2347⟩,⟨Z3184,(R Z7111 u85 85),Z3184,Z3184⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3253,Z7151,(R u65 Z70 65)⟩,⟨(R Z932 u81 81),Z4745,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1759,Z5453,Z1759,Z1759⟩,⟨(R u112 Z2390 112),Z6400,(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨Z310,Z3498,(R Z7335 u85 85),Z310⟩,⟨(R u119 Z1181 119),Z4883,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1962,Z5801,Z1962,Z1962⟩,⟨(R u51 (R u49 Z2590 49) 51),Z6617,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨Z531,Z3756,Z7532,Z531⟩,⟨Z1395,Z5015,Z1395,Z1395⟩,⟨Z2145,Z6046,Z2145,Z2145⟩,⟨(R u119 (R Z2839 u115 115) 119),Z6885,(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩⟩,⟨⟨Z702,Z4060,(R Z7670 u85 85),Z702⟩,⟨(R u32 Z1573 32),Z5198,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2261 48),Z6193,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3046 u115 115),Z7046,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩⟩,⟨⟨⟨Z185,Z3331,(R Z7190 u85 85),Z185⟩,⟨Z1010,Z4767,Z1010,Z1010⟩,⟨Z1819,Z5502,Z1819,Z1819⟩,⟨(R u112 Z2434 112),(R Z6456 u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z357,Z3566,Z7413,Z357⟩,⟨(R u32 Z1221 32),Z4917,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2004,Z5862,Z2004,Z2004⟩,⟨(R u116 Z2680 116),(R Z6719 u85 85),(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z567,Z3830,(R Z7575 u85 85),Z567⟩,⟨(R u32 Z1426 32),Z5060,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2176,Z6081,Z2176,Z2176⟩,⟨(R u113 (R u89 Z2928 89) 113),Z6927,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨Z735,Z4184,Z7760,Z735⟩,⟨(R u96 Z1606 96),Z5233,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2311,Z6254,Z2311,Z2311⟩,⟨Z3105,(R Z7070 u85 85),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z3397,(R Z7228 u85 85),(R u5 (R u1 Z212 1) 5)⟩,⟨(R u116 Z1031 116),Z4800,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u116 Z1863 116),Z5632,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u112 Z2473 112),(R Z6485 u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z392,Z3637,Z7445,Z392⟩,⟨(R u89 (R Z1302 u81 81) 89),Z4935,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R u48 Z2038 48),Z5960,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2763,(R Z6752 u85 85),Z2763,Z2763⟩⟩,⟨⟨Z617,Z3864,Z7605,Z617⟩,⟨Z1480,Z5103,Z1480,Z1480⟩,⟨Z2208,(R Z6121 u85 85),Z2208,Z2208⟩,⟨Z2978,Z6970,Z2978,Z2978⟩⟩,⟨⟨Z765,Z4400,Z7810,Z765⟩,⟨(R u96 Z1645 96),Z5264,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2333,Z6313,Z2333,Z2333⟩,⟨Z3155,(R Z7095 u85 85),Z3155,Z3155⟩⟩⟩,⟨⟨⟨Z289,Z3439,Z7269,Z289⟩,⟨Z1134,Z4850,Z1134,Z1134⟩,⟨Z1925,Z5712,Z1925,Z1925⟩,⟨(R u113 Z2509 113),Z6569,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z499,Z3688,Z7492,Z499⟩,⟨(R u89 Z1343 89),Z4969,(R u89 Z1343 89),(R u89 Z1343 89)⟩,⟨(R u112 Z2074 112),Z6004,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2785,(R Z6822 u85 85),Z2785,Z2785⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z3885,(R Z7647 u85 85),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1523 32),Z5147,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2234,Z6160,Z2234,Z2234⟩,⟨Z2999,Z7007,Z2999,Z2999⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4668,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5309,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2351 48),(R Z6356 u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3192,(R Z7117 u85 85),Z3192,Z3192⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3264,Z7157,Z158⟩,⟨Z941,Z4751,Z941,Z941⟩,⟨Z1763,Z5474,Z1763,Z1763⟩,⟨(R u48 Z2404 48),Z6409,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z334,Z3510,Z7354,Z334⟩,⟨(R u119 Z1193 119),Z4897,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1968,Z5813,Z1968,Z1968⟩,⟨(R u116 Z2668 116),Z6633,(R u116 Z2668 116),(R u116 Z2668 116)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3761,Z7539,(R (R Z536 u3 3) u9 9)⟩,⟨(R u89 Z1400 89),Z5020,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2156,(R Z6053 u85 85),Z2156,Z2156⟩,⟨(R Z2864 u55 55),Z6892,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z706,Z4080,(R Z7680 u85 85),Z706⟩,⟨(R u32 Z1577 32),Z5212,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2275 112),Z6205,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3051 u115 115),Z7052,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3339,(R Z7203 u85 85),(R Z189 u67 67)⟩,⟨Z1017,Z4771,Z1017,Z1017⟩,⟨(R Z1843 u52 52),Z5508,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u48 Z2456 48),(R Z6461 u85 85),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z372,Z3596,Z7420,Z372⟩,⟨(R u96 Z1236 96),Z4922,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u119 Z2013 119),Z5868,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u119 (R u113 Z2718 113) 119),Z6726,(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩⟩,⟨⟨Z591,Z3843,Z7589,Z591⟩,⟨(R u96 Z1440 96),Z5065,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2180,Z6094,Z2180,Z2180⟩,⟨(R u113 Z2936 113),Z6938,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z739,Z4200,Z7774,Z739⟩,⟨(R u32 Z1628 32),Z5243,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2315,Z6276,Z2315,Z2315⟩,⟨Z3121,Z7079,Z3121,Z3121⟩⟩⟩,⟨⟨⟨(R u5 Z251 5),Z3417,(R Z7233 u85 85),(R u5 Z251 5)⟩,⟨Z1044,Z4806,Z1044,Z1044⟩,⟨Z1873,Z5649,Z1873,Z1873⟩,⟨(R u112 Z2477 112),Z6534,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z459,Z3644,Z7458,Z459⟩,⟨Z1307,Z4952,Z1307,Z1307⟩,⟨(R u48 Z2045 48),Z5968,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2773,Z6771,Z2773,Z2773⟩⟩,⟨⟨Z622,Z3869,Z7611,Z622⟩,⟨(R Z1489 u25 25),Z5117,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2218,Z6130,Z2218,Z2218⟩,⟨Z2985,(R Z6975 u85 85),Z2985,Z2985⟩⟩,⟨⟨Z772,Z4492,Z772,Z772⟩,⟨(R u96 Z1649 96),Z5271,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2339,Z6322,Z2339,Z2339⟩,⟨Z3163,Z7100,Z3163,Z3163⟩⟩⟩,⟨⟨⟨Z293,Z3455,Z7299,Z293⟩,⟨Z1140,Z4859,Z1140,Z1140⟩,⟨Z1937,Z5733,Z1937,Z1937⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u115 115),Z6574,(R (R u113 (R Z2521 u81 81) 113) u115 115),(R (R u113 (R Z2521 u81 81) 113) u115 115)⟩⟩,⟨⟨Z503,Z3703,Z7499,Z503⟩,⟨Z1351,Z4981,Z1351,Z1351⟩,⟨(R (R Z2105 u9 9) u33 33),Z6024,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u119 Z2817 119),Z6839,(R u119 Z2817 119),(R u119 Z2817 119)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z3984,(R Z7652 u85 85),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1534 32),Z5160,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2238,Z6170,Z2238,Z2238⟩,⟨(R u51 Z3008 51),Z7014,(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4716,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5353,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2362 48),Z6368,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3206,Z7134,Z3206,Z3206⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z63 65),(R Z3233 u55 55),Z7142,(R u65 Z63 65)⟩,⟨Z922,Z4735,Z922,Z922⟩,⟨Z1749,Z5386,Z1749,Z1749⟩,⟨(R u112 Z2377 112),Z6376,(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨(R Z298 u69 69),Z3465,Z7323,(R Z298 u69 69)⟩,⟨(R Z1145 u85 85),Z4866,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1950,Z5746,Z1950,Z1950⟩,⟨(R u113 Z2553 113),Z6597,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z508 u73 73),Z3715,(R Z7505 u85 85),(R Z508 u73 73)⟩,⟨Z1380,Z5003,Z1380,Z1380⟩,⟨Z2130,Z6034,Z2130,Z2130⟩,⟨(R u119 Z2828 119),Z6856,(R u119 Z2828 119),(R u119 Z2828 119)⟩⟩,⟨⟨Z679,Z4008,(R Z7659 u85 85),Z679⟩,⟨(R u96 Z1549 96),Z5183,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2247 48),Z6178,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3029,Z7037,Z3029,Z3029⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),(R u112 (R u96 Z3300 96) 112),Z7172,(R (R Z165 u2 2) u3 3)⟩,⟨(R (R Z984 u81 81) u115 115),Z4758,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5488,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2411 48),Z6420,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z3521,Z7389,(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1209 32),Z4906,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1973,Z5837,Z1973,Z1973⟩,⟨(R u116 Z2673 116),Z6680,(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z557,Z3813,Z7564,Z557⟩,⟨Z1405,Z5039,Z1405,Z1405⟩,⟨Z2166,Z6064,Z2166,Z2166⟩,⟨(R u119 (R u116 Z2872 116) 119),Z6899,(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩⟩,⟨⟨Z717,Z4116,Z7736,Z717⟩,⟨(R u96 Z1599 96),Z5218,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2286 112),Z6230,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3078 u52 52),Z7060,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z3357,Z7218,(R u5 (R u1 Z199 1) 5)⟩,⟨Z1023,Z4778,Z1023,Z1023⟩,⟨Z1848,Z5583,Z1848,Z1848⟩,⟨(R u48 Z2462 48),(R Z6466 u85 85),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z379,Z3617,(R Z7426 u85 85),Z379⟩,⟨(R u96 Z1245 96),Z4928,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u119 Z2019 119),Z5879,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2749,Z6739,Z2749,Z2749⟩⟩,⟨⟨Z605,Z3854,Z7596,Z605⟩,⟨(R u96 Z1451 96),Z5070,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2186,Z6104,Z2186,Z2186⟩,⟨Z2959,Z6961,Z2959,Z2959⟩⟩,⟨⟨Z747,Z4224,Z7781,Z747⟩,⟨(R u32 Z1634 32),Z5257,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2326,Z6293,Z2326,Z2326⟩,⟨Z3133,Z7086,Z3133,Z3133⟩⟩⟩,⟨⟨⟨Z263,Z3427,Z7249,Z263⟩,⟨Z1101,Z4812,Z1101,Z1101⟩,⟨Z1905,Z5687,Z1905,Z1905⟩,⟨(R u112 Z2482 112),Z6542,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3660,Z7465,(R (R Z480 u2 2) u9 9)⟩,⟨(R u89 Z1336 89),Z4959,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨(R u112 Z2061 112),(R Z5982 u85 85),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2778,Z6810,Z2778,Z2778⟩⟩,⟨⟨(R u5 Z633 5),Z3877,Z7624,(R u5 Z633 5)⟩,⟨(R u89 Z1505 89),Z5140,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2227,Z6138,Z2227,Z2227⟩,⟨Z2992,Z6992,Z2992,Z2992⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4568,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1654 96),Z5293,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2344,Z6340,Z2344,Z2344⟩,⟨Z3180,(R Z7108 u85 85),Z3180,Z3180⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R u119 Z3248 119),Z7147,(R u65 Z67 65)⟩,⟨Z929,Z4740,Z929,Z929⟩,⟨Z1756,Z5417,Z1756,Z1756⟩,⟨(R u112 Z2387 112),Z6392,(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨(R u5 Z303 5),Z3493,Z7331,(R u5 Z303 5)⟩,⟨Z1160,Z4874,Z1160,Z1160⟩,⟨Z1957,Z5759,Z1957,Z1957⟩,⟨(R u113 Z2557 113),Z6609,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z518,Z3733,Z7523,Z518⟩,⟨(R u89 Z1389 89),Z5007,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R Z2135 u73 73),Z6042,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R u119 (R Z2835 u115 115) 119),Z6875,(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩⟩,⟨⟨Z694,Z4044,(R Z7665 u85 85),Z694⟩,⟨(R u96 Z1559 96),Z5189,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2255 48),(R Z6185 u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3038,(R Z7041 u85 85),Z3038,Z3038⟩⟩⟩,⟨⟨⟨Z181,Z3318,Z7181,Z181⟩,⟨Z989,Z4762,Z989,Z989⟩,⟨(R (R Z1815 u67 67) u115 115),Z5497,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2431 112),Z6448,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z353,Z3534,Z7404,Z353⟩,⟨(R u32 Z1216 32),Z4913,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1977,Z5849,Z1977,Z1977⟩,⟨(R u116 (R Z2677 u115 115) 116),Z6708,(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩⟩,⟨⟨(R Z563 u67 67),Z3827,(R Z7570 u85 85),(R Z563 u67 67)⟩,⟨(R u32 Z1419 32),Z5057,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2170,Z6072,Z2170,Z2170⟩,⟨(R u113 Z2921 113),Z6909,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z721,Z4160,Z7743,Z721⟩,⟨(R u96 Z1603 96),Z5226,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2305,(R Z6245 u85 85),Z2305,Z2305⟩,⟨(R u116 Z3092 116),Z7067,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z206 1) 5),Z3393,Z7224,(R u5 (R u1 Z206 1) 5)⟩,⟨(R u116 Z1028 116),Z4784,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u116 Z1854 116),Z5610,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u48 Z2469 48),(R Z6481 u85 85),(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z385,Z3632,(R Z7432 u85 85),Z385⟩,⟨(R u89 Z1284 89),Z4932,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R u119 Z2023 119),Z5954,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R (R Z2756 u50 50) u53 53),Z6746,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z613,Z3861,Z7602,Z613⟩,⟨(R u96 Z1458 96),Z5083,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2203,Z6114,Z2203,Z2203⟩,⟨(R (R Z2970 u50 50) u57 57),Z6966,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z762,Z4240,Z7798,Z762⟩,⟨(R u32 Z1642 32),Z5261,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2330,(R Z6302 u85 85),Z2330,Z2330⟩,⟨Z3152,Z7092,Z3152,Z3152⟩⟩⟩,⟨⟨⟨Z286,Z3434,Z7263,Z286⟩,⟨Z1119,Z4839,Z1119,Z1119⟩,⟨(R Z1922 u69 69),Z5704,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u112 Z2487 112),Z6560,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z496,Z3675,Z7487,Z496⟩,⟨(R u89 Z1340 89),Z4963,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u112 Z2070 112),Z5998,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2782,(R Z6819 u85 85),Z2782,Z2782⟩⟩,⟨⟨Z648,Z3881,(R Z7643 u85 85),Z648⟩,⟨(R u32 Z1520 32),Z5144,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2231,Z6149,Z2231,Z2231⟩,⟨Z2996,Z7002,Z2996,Z2996⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4632,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1658 96),Z5305,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2348,Z6352,Z2348,Z2348⟩,⟨Z3189,(R Z7113 u85 85),Z3189,Z3189⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),(R u119 Z3254 119),Z7153,(R u65 Z71 65)⟩,⟨(R Z933 u81 81),Z4746,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1760,Z5455,Z1760,Z1760⟩,⟨Z2401,(R Z6401 u85 85),Z2401,Z2401⟩⟩,⟨⟨(R u5 Z314 5),Z3500,(R Z7336 u85 85),(R u5 Z314 5)⟩,⟨(R u119 Z1184 119),Z4887,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1963,Z5807,Z1963,Z1963⟩,⟨(R u51 (R u49 Z2591 49) 51),Z6620,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3758,Z7534,(R (R Z533 u3 3) u9 9)⟩,⟨(R u89 Z1397 89),Z5016,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2146,Z6048,Z2146,Z2146⟩,⟨Z2840,Z6888,Z2840,Z2840⟩⟩,⟨⟨Z703,Z4064,(R Z7671 u85 85),Z703⟩,⟨(R u32 Z1574 32),Z5203,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2269 112),Z6194,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3047 u115 115),Z7048,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩⟩,⟨⟨⟨Z186,Z3333,Z7193,Z186⟩,⟨(R Z1014 u52 52),Z4768,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1820,Z5505,Z1820,Z1820⟩,⟨(R u112 Z2435 112),(R Z6457 u85 85),(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z359,Z3572,Z7414,Z359⟩,⟨(R u96 Z1229 96),Z4919,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u119 Z2006 119),Z5864,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u119 (R u113 Z2708 113) 119),Z6721,(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩⟩,⟨⟨Z568,Z3831,(R Z7576 u85 85),Z568⟩,⟨(R u32 Z1430 32),Z5062,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2177,Z6084,Z2177,Z2177⟩,⟨(R u113 Z2930 113),Z6933,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z736,Z4188,Z7769,Z736⟩,⟨(R u96 Z1607 96),Z5236,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2312,Z6261,Z2312,Z2312⟩,⟨Z3108,Z7073,Z3108,Z3108⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z213 1) 5),Z3399,(R Z7229 u85 85),(R u5 (R u1 Z213 1) 5)⟩,⟨(R u116 Z1034 116),Z4802,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u116 Z1864 116),Z5634,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u112 Z2474 112),(R Z6488 u85 85),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z403,Z3639,Z7453,Z403⟩,⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z4936,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨(R u48 Z2039 48),Z5962,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2764,Z6756,Z2764,Z2764⟩⟩,⟨⟨Z618,Z3865,Z7607,Z618⟩,⟨Z1481,Z5105,Z1481,Z1481⟩,⟨Z2209,(R Z6122 u85 85),Z2209,Z2209⟩,⟨Z2979,(R Z6972 u85 85),Z2979,Z2979⟩⟩,⟨⟨Z767,Z4404,Z7815,Z767⟩,⟨(R u96 Z1646 96),Z5265,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2334,Z6314,Z2334,Z2334⟩,⟨Z3156,Z7097,Z3156,Z3156⟩⟩⟩,⟨⟨⟨Z290,Z3451,Z7270,Z290⟩,⟨Z1137,Z4854,Z1137,Z1137⟩,⟨Z1930,Z5720,Z1930,Z1930⟩,⟨(R u113 Z2515 113),Z6570,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z500,Z3697,Z7493,Z500⟩,⟨Z1347,Z4970,Z1347,Z1347⟩,⟨(R u112 Z2076 112),Z6012,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2786,(R Z6824 u85 85),Z2786,Z2786⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z3886,(R Z7649 u85 85),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1531 32),Z5148,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2235,Z6162,Z2235,Z2235⟩,⟨(R u51 Z3004 51),Z7009,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z883,Z4676,Z883,Z883⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5310,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2352 48),Z6361,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3193,Z7128,Z3193,Z3193⟩⟩⟩⟩,⟨⟨⟨⟨Z159,(R u48 (R u32 Z3274 32) 48),Z7164,Z159⟩,⟨(R u51 Z943 51),Z4753,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨Z1765,Z5475,Z1765,Z1765⟩,⟨(R u48 Z2405 48),Z6410,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z335,Z3512,Z7360,Z335⟩,⟨(R u119 Z1194 119),Z4900,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z1969,Z5814,Z1969,Z1969⟩,⟨(R u116 Z2669 116),Z6636,(R u116 Z2669 116),(R u116 Z2669 116)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3762,Z7544,(R (R Z538 u3 3) u9 9)⟩,⟨(R u89 Z1401 89),Z5022,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2159,(R Z6054 u85 85),Z2159,Z2159⟩,⟨(R (R Z2865 u52 52) u55 55),Z6893,(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨Z707,Z4088,(R Z7685 u85 85),Z707⟩,⟨(R u32 Z1578 32),Z5213,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2279 112),Z6206,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3052,Z7054,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3341,Z7207,(R Z190 u67 67)⟩,⟨Z1018,Z4773,Z1018,Z1018⟩,⟨(R Z1844 u52 52),Z5511,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u48 Z2457 48),(R Z6462 u85 85),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z374,Z3613,Z7421,Z374⟩,⟨(R u96 Z1238 96),Z4923,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2014,Z5870,Z2014,Z2014⟩,⟨(R u119 (R u113 Z2719 113) 119),Z6731,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨Z593,Z3845,Z7590,Z593⟩,⟨(R u96 Z1444 96),Z5066,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2182,Z6096,Z2182,Z2182⟩,⟨(R u113 (R u89 Z2937 89) 113),(R Z6947 u85 85),(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨Z740,Z4204,Z7775,Z740⟩,⟨(R u32 Z1629 32),Z5247,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2316,Z6282,Z2316,Z2316⟩,⟨(R (R Z3126 u53 53) u57 57),Z7080,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨(R u5 Z256 5),Z3418,(R Z7235 u85 85),(R u5 Z256 5)⟩,⟨(R u5 Z1045 5),Z4807,(R u5 Z1045 5),(R u5 Z1045 5)⟩,⟨(R u5 Z1880 5),Z5652,(R u5 Z1880 5),(R u5 Z1880 5)⟩,⟨(R u112 Z2478 112),Z6536,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z471,Z3653,Z7459,Z471⟩,⟨Z1327,Z4953,Z1327,Z1327⟩,⟨(R u48 Z2047 48),Z5970,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2774,Z6784,Z2774,Z2774⟩⟩,⟨⟨(R u5 Z626 5),Z3873,Z7613,(R u5 Z626 5)⟩,⟨(R u89 Z1498 89),Z5127,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2223,Z6132,Z2223,Z2223⟩,⟨Z2988,(R Z6977 u85 85),Z2988,Z2988⟩⟩,⟨⟨Z773,Z4500,Z773,Z773⟩,⟨(R u96 Z1650 96),Z5272,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2340,Z6324,Z2340,Z2340⟩,⟨Z3166,Z7102,Z3166,Z3166⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3456,Z7311,(R Z294 u69 69)⟩,⟨Z1141,Z4861,Z1141,Z1141⟩,⟨Z1943,Z5738,Z1943,Z1943⟩,⟨(R u116 (R u113 Z2549 113) 116),Z6576,(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩⟩,⟨⟨Z504,Z3704,Z7500,Z504⟩,⟨Z1352,Z4984,Z1352,Z1352⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6026,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u119 Z2821 119),Z6840,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z671,Z3988,(R Z7653 u85 85),Z671⟩,⟨(R u32 Z1535 32),Z5164,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2239,Z6172,Z2239,Z2239⟩,⟨Z3009,Z7015,Z3009,Z3009⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4720,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1734 u2 2) u33 33),Z5362,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2363 48),Z6370,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3207,Z7135,Z3207,Z3207⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37318 ok37318)
