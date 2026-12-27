import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def s38865 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293461) (lf 8781415865796572561416) (lf 90117)) (node (lf 1417261) (lf 7379409281792660979736) (lf 9224317875248083648534) (lf 1417261)) (node (lf 630789) (lf 7379535393577343860780) (lf 630789) (lf 630789)) (node (lf 761945) (lf 1157540562351046668) (lf 761945) (lf 761945))) (node (node (lf 112160656195725) (lf 3547567) (lf 11007000588) (lf 112160656195725)) (node (lf 11879653521) (lf 9298077831044803428376) (lf 6567806593440074252326) (lf 11879653521)) (node (lf 114912858300615) (lf 6863008549512073887796) (lf 114912858300615) (lf 114912858300615)) (node (lf 1648386740299874350) (lf 10805755926) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 116560313385109) (lf 3342711) (lf 134151425605646) (lf 116560313385109)) (node (lf 9076653869361651925142) (lf 7822338307344378200092) (lf 115462009143366) (lf 9076653869361651925142)) (node (lf 1098997070630109332) (lf 9298122883533751631926) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 140204444672183) (lf 1157560355573907498) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10551960982613844549646) (lf 6420241635954756255760) (lf 7453250299084138692628) (lf 10551960982613844549646)) (node (lf 12685058205) (lf 7822194198753371848744) (lf 12685058205) (lf 12685058205)) (node (lf 12765696389844770185290) (lf 9371927887421373104206) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 9445872513900345000124) (lf 141303754948726) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1630359) (lf 3522845) (lf 130851011411976) (lf 1630359)) (node (lf 11879686309) (lf 6641602569237720039448) (lf 1071947981786038310) (lf 11879686309)) (node (lf 1646665) (lf 7822347323339725979692) (lf 1646665) (lf 1646665)) (node (lf 2105565) (lf 765700456868823054) (lf 2105565) (lf 2105565))) (node (node (lf 11745239183) (lf 3342667) (lf 9076563773175485513740) (lf 11745239183)) (node (lf 133053390700723) (lf 7526983236581629083676) (lf 9076743931454231822374) (lf 133053390700723)) (node (lf 5436465229) (lf 9371846808334429126708) (lf 5436465229) (lf 5436465229)) (node (lf 8855513644349823500462) (lf 97867541782578) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14429659287) (lf 3441021) (lf 97866064740366) (lf 14429659287)) (node (lf 12416639145) (lf 9372062967922403770396) (lf 1126034060818202698) (lf 12416639145)) (node (lf 103367511432038939215151126) (lf 8043708259921224646714) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1693423836756623448) (lf 1157562555134066738) (lf 1693423836756623448) (lf 1693423836756623448))) (node (node (lf 1319057) (lf 7527082309176361648144) (lf 9224281845351552991252) (lf 1319057)) (node (lf 12819325111) (lf 7527091329569755938856) (lf 12819325111) (lf 12819325111)) (node (lf 9224371956933029675210) (lf 9372026973210245202010) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445881521099733975230) (lf 8781280757807751200776) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 11342651529) (lf 3244331) (lf 7748272099076415275020) (lf 11342651529)) (node (lf 131403519221927) (lf 8855220865286147522584) (lf 11946721330) (lf 131403519221927)) (node (lf 12175256455500821782538) (lf 9150404811357684154414) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16577781927) (lf 141303619895310) (lf 16577781927) (lf 16577781927))) (node (node (lf 44531361882121) (lf 3539285) (lf 8781596011980690964492) (lf 44531361882121)) (node (lf 134702591025317) (lf 7895981168451274506268) (lf 111062083518506) (lf 134702591025317)) (node (lf 14027432081) (lf 9372026952319524274228) (lf 14027432081) (lf 14027432081)) (node (lf 16846348531) (lf 891803990382395425) (lf 16846348531) (lf 16846348531))) (node (node (lf 101715094446217) (lf 6641512492847125954576) (lf 9224317870850037137422) (lf 101715094446217)) (node (lf 11585104751533025091634) (lf 7527082316872943042590) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 9076798002144061472918) (lf 7896134315027861192776) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69827243499579) (lf 945866983227408458) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 127005875364007) (lf 9371846788543219826704) (lf 1071946881334886422) (lf 127005875364007)) (node (lf 499761) (lf 7822347321140702724136) (lf 499761) (lf 499761)) (node (lf 14832804045) (lf 90170759118856) (lf 14832804045) (lf 14832804045)) (node (lf 3227907) (lf 738671711876186120) (lf 3227907) (lf 3227907)))) (node (node (node (lf 42332338626571) (lf 3424565) (lf 738672811656265740) (lf 42332338626571)) (node (lf 3288719401) (lf 7600896311467144855576) (lf 1126010968523882570) (lf 3288719401)) (node (lf 14027432139) (lf 7896134300734210031662) (lf 14027432139) (lf 14027432139)) (node (lf 16980517069) (lf 141303619944468) (lf 16980517069) (lf 16980517069))) (node (node (lf 1220629) (lf 3244399) (lf 738672811790483470) (lf 1220629)) (node (lf 65424633159703) (lf 6863008536317934354460) (lf 115460666966066) (lf 65424633159703)) (node (lf 133055538446547) (lf 7600977392753112088630) (lf 133055538446547) (lf 133055538446547)) (node (lf 1135043461982863540) (lf 801734202965245994) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 10478020867438799912972) (lf 6346391609265000529936) (lf 765702106538917908) (lf 10478020867438799912972)) (node (lf 1548349) (lf 9298077834343338311710) (lf 1548349) (lf 1548349)) (node (lf 14564384921) (lf 9371900864724097204300) (lf 14564384921) (lf 14564384921)) (node (lf 9372081034554964132026) (lf 134154512121889) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 828755251310133384) (lf 6420169582758764707864) (lf 7748434234160559046678) (lf 828755251310133384)) (node (lf 1548449) (lf 6862999537914772619308) (lf 1548449) (lf 1548449)) (node (lf 8523603999) (lf 1157503178955145228) (lf 8523603999) (lf 8523603999)) (node (lf 3178765) (lf 909817293809729544) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 73733) (lf 3326231) (lf 7453286321284087955464) (lf 73733)) (node (lf 1351112876781576234) (lf 8855148807692109463576) (lf 137449020801046) (lf 1351112876781576234)) (node (lf 47834058006599) (lf 7527172396562072010796) (lf 47834058006599) (lf 47834058006599)) (node (lf 729169) (lf 134151224262668) (lf 729169) (lf 729169))) (node (node (lf 1171471) (lf 3211591) (lf 1125990076192342028) (lf 1171471)) (node (lf 32439284441139) (lf 7896161310237346398232) (lf 93469628776486) (lf 32439284441139)) (node (lf 113813078204559) (lf 7896026217641687826484) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507192058031) (lf 141303619960854) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 30238650343447) (lf 3449251) (lf 91268994875406) (lf 30238650343447)) (node (lf 1515577) (lf 9371864809538799108124) (lf 16376184902) (lf 1515577)) (node (lf 48934106587207) (lf 9298239977124063477814) (lf 48934106587207) (lf 48934106587207)) (node (lf 140204310421687) (lf 909824992068845618) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 12819095695) (lf 7600833256674315042832) (lf 7305712375291212873748) (lf 12819095695)) (node (lf 16980091037) (lf 7527055300772736909352) (lf 16980091037) (lf 16980091037)) (node (lf 138003542139083) (lf 8043744303011894837332) (lf 138003542139083) (lf 138003542139083)) (node (lf 69826975227999) (lf 1157562559697469558) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 13745036271621) (lf 3473695) (lf 1099009160089813000) (lf 13745036271621)) (node (lf 11611185293) (lf 7527046284777389129752) (lf 801734203166572586) (lf 11611185293)) (node (lf 5436416009) (lf 9371900847131911159852) (lf 5436416009) (lf 5436416009)) (node (lf 1777825) (lf 891790796242821134) (lf 1777825) (lf 1777825))) (node (node (lf 113811198713999) (lf 3359055) (lf 97865930522636) (lf 113811198713999)) (node (lf 11363464596172608782356) (lf 8855148809891132719132) (lf 137450094542886) (lf 11363464596172608782356)) (node (lf 5436448841) (lf 8043699249423435006004) (lf 5436448841) (lf 5436448841)) (node (lf 1974385) (lf 111061681578058) (lf 1974385) (lf 1974385))) (node (node (lf 118209782210711) (lf 3359103) (lf 7748524301755060109326) (lf 118209782210711)) (node (lf 12416622745) (lf 7895963155152276619294) (lf 137453047332946) (lf 12416622745)) (node (lf 119311441748119) (lf 7896161328929044070458) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775554777) (lf 945864784204152902) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12080971941) (lf 7527091316375616405520) (lf 135249863294996) (lf 12080971941)) (node (lf 12819292335) (lf 7379535391378320605224) (lf 12819292335) (lf 12819292335)) (node (lf 8389369947) (lf 9372081032898448162936) (lf 8389369947) (lf 8389369947)) (node (lf 1056895) (lf 5534662808028219293704) (lf 1056895) (lf 1056895)))) (node (node (node (lf 110511187435657) (lf 3391789) (lf 9076437672385918910476) (lf 110511187435657)) (node (lf 131403384971407) (lf 7379508360984463310872) (lf 1125997774384349234) (lf 131403384971407)) (node (lf 120410416455883) (lf 7822257252446690033710) (lf 120410416455883) (lf 120410416455883)) (node (lf 2056427) (lf 725162013311025172) (lf 2056427) (lf 2056427))) (node (node (lf 82209907429036952849072140) (lf 3391835) (lf 135249326424076) (lf 82209907429036952849072140)) (node (lf 134702859460757) (lf 7822203199355556839452) (lf 1098993769208496170) (lf 134702859460757)) (node (lf 1728595) (lf 7822257256844736544822) (lf 1728595) (lf 1728595)) (node (lf 16846315699) (lf 1157536166049300518) (lf 16846315699) (lf 16846315699))) (node (node (lf 7969822190145161576584) (lf 7600743184681767469072) (lf 137448483930126) (lf 7969822190145161576584)) (node (lf 12685107371) (lf 7527091324072197799966) (lf 12685107371) (lf 12685107371)) (node (lf 5973401673) (lf 9298113886230101524552) (lf 5973401673) (lf 5973401673)) (node (lf 140204713140467) (lf 1157555959674814538) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 26940786663433) (lf 9371864802941729341456) (lf 6272640665065582018582) (lf 26940786663433)) (node (lf 466977) (lf 8043744278822639026216) (lf 466977) (lf 466977)) (node (lf 14832738461) (lf 891801246032773128) (lf 14832738461) (lf 14832738461)) (node (lf 3318163) (lf 9224038644374604775432) (lf 3318163) (lf 3318163)))) (node (node (node (lf 42333143965709) (lf 3359035) (lf 7453160222693544607756) (lf 42333143965709)) (node (lf 3288702993) (lf 9371783742546483036184) (lf 1108000968060878930) (lf 3288702993)) (node (lf 13758980237) (lf 9371873826633658515502) (lf 13758980237) (lf 13758980237)) (node (lf 138554573144268) (lf 747686058896179222) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 46732801155093) (lf 3342703) (lf 7748308128972945932302) (lf 46732801155093)) (node (lf 101717107957911) (lf 7896026204447548293148) (lf 130853829984306) (lf 101717107957911)) (node (lf 6241820693) (lf 9298077847537477845046) (lf 6241820693) (lf 6241820693)) (node (lf 2023543) (lf 909820594022334506) (lf 2023543) (lf 2023543))) (node (node (lf 85837127663781805736230924) (lf 7379409277394614468624) (lf 945846091634065428) (lf 85837127663781805736230924)) (node (lf 8389107771) (lf 9371873817837565493278) (lf 8389107771) (lf 8389107771)) (node (lf 16711885001) (lf 9371927886321861476428) (lf 16711885001) (lf 16711885001)) (node (lf 68727731888189) (lf 1157560358258262098) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 32438747504683) (lf 7526974227183351070744) (lf 9224173760060007530518) (lf 32438747504683)) (node (lf 2105529) (lf 7822230229749414133804) (lf 2105529) (lf 2105529)) (node (lf 14967070879) (lf 725162012774154252) (lf 14967070879) (lf 14967070879)) (node (lf 3211535) (lf 134151425556488) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1171593) (lf 3473689) (lf 7453376393276635529224) (lf 1171593)) (node (lf 97318390292621) (lf 6641584554839210524696) (lf 1126034057328541718) (lf 97318390292621)) (node (lf 118211393167559) (lf 8043681230626878980140) (lf 118211393167559) (lf 118211393167559)) (node (lf 106390194915959185433296928) (lf 1157562552583929868) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 43432789811215) (lf 3342663) (lf 8781397853597086302220) (lf 43432789811215)) (node (lf 168229171806259) (lf 8043744270026546003992) (lf 97867675353126) (lf 168229171806259)) (node (lf 131405532684431) (lf 7822257255745224917044) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203773485263) (lf 91270471270433) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1252030385236410391) (lf 3219847) (lf 7748398200965493506062) (lf 1252030385236410391)) (node (lf 8120639543) (lf 8043735265026314502172) (lf 1108019662040252486) (lf 8120639543)) (node (lf 52232641470535) (lf 7822320309438543102010) (lf 52232641470535) (lf 52232641470535)) (node (lf 135805189939383) (lf 1157540564901183538) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1318945) (lf 7379481334988652527632) (lf 1098976175545794580) (lf 1318945)) (node (lf 4228341791) (lf 7379508369780556333096) (lf 4228341791) (lf 4228341791)) (node (lf 14967070931) (lf 9371927890719907987540) (lf 14967070931) (lf 14967070931)) (node (lf 115457138711701987074490430) (lf 738667313829609480) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 40134926082057) (lf 3227943) (lf 5460875833932270125068) (lf 40134926082057)) (node (lf 26941189349415) (lf 8043555118842196099096) (lf 11409850410) (lf 26941189349415)) (node (lf 972891882211819656) (lf 7379508373079091216430) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1925351) (lf 1157536164438687758) (lf 1925351) (lf 1925351))) (node (node (lf 927837191354318991) (lf 3162451) (lf 8781541968785162420236) (lf 927837191354318991)) (node (lf 134702591025331) (lf 7527028272577902870556) (lf 97867943788586) (lf 134702591025331)) (node (lf 5436416017) (lf 7896161325630509187124) (lf 5436416017) (lf 5436416017)) (node (lf 1657395039200477232) (lf 2105508) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 13745439023113) (lf 3473791) (lf 111060204470286) (lf 13745439023113)) (node (lf 16711622809) (lf 6715398556030482104350) (lf 16376512622) (lf 16711622809)) (node (lf 135804116164807) (lf 9298122885732774887482) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153058410315284664) (lf 17248600134) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 161631296618535) (lf 9371765723749927010320) (lf 1126034057194323988) (lf 161631296618535)) (node (lf 17114325167) (lf 7896107275837910876200) (lf 17114325167) (lf 17114325167)) (node (lf 6241820701) (lf 141303216980001) (lf 6241820701) (lf 6241820701)) (node (lf 2105599) (lf 7305550239107557474312) (lf 2105599) (lf 2105599)))) (node (node (node (lf 1006739467) (lf 3359023) (lf 6272559594774731063308) (lf 1006739467)) (node (lf 7010555477762724118670) (lf 9371756720948718764056) (lf 134153707487302) (lf 7010555477762724118670)) (node (lf 128656686547147) (lf 7527172397661583638574) (lf 128656686547147) (lf 128656686547147)) (node (lf 16040943819) (lf 891801246838079508) (lf 16040943819) (lf 16040943819))) (node (node (lf 97316511015053) (lf 3375457) (lf 9224479999337111142412) (lf 97316511015053)) (node (lf 9002857885867424759956) (lf 6862999529118679597084) (lf 137450362978346) (lf 9002857885867424759956)) (node (lf 185823237144659) (lf 9297996782744185028662) (lf 185823237144659) (lf 185823237144659)) (node (lf 136905641320661) (lf 17248337958) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14698373277) (lf 9371630615761105649680) (lf 1126034056791670798) (lf 14698373277)) (node (lf 138001528610995) (lf 9297978755151535980574) (lf 138001528610995) (lf 138001528610995)) (node (lf 8120901717) (lf 9371927884122838220872) (lf 8120901717) (lf 8120901717)) (node (lf 139105067229371) (lf 1107996569813041226) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 97318121824421) (lf 9298113855443775946768) (lf 9076545764274534137878) (lf 97318121824421)) (node (lf 96718788214909369626001440) (lf 6641611587432091074604) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087631) (lf 1157540562082611208) (lf 6376087631) (lf 6376087631)) (node (lf 3449251) (lf 82472499068936) (lf 3449251) (lf 3449251)))) (node (node (node (lf 81000833945388945089052676) (lf 3522875) (lf 9076473701182937939980) (lf 81000833945388945089052676)) (node (lf 7583703057) (lf 7896107267041817853976) (lf 16510124150) (lf 7583703057)) (node (lf 1695823) (lf 9150548926545760272430) (lf 1695823) (lf 1695823)) (node (lf 138554572898476) (lf 1157522970835828758) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 10182981059645284720644) (lf 3457393) (lf 747687707626749966) (lf 10182981059645284720644)) (node (lf 135802505322675) (lf 7822257242551085383708) (lf 1099009162908385330) (lf 135802505322675)) (node (lf 134705007206611) (lf 9150512902146787754038) (lf 134705007206611) (lf 134705007206611)) (node (lf 69826975031351) (lf 1157540564364312618) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12684861581) (lf 8043492064049366286352) (lf 1107975678219698196) (lf 12684861581)) (node (lf 4094009373) (lf 9298122870339612098590) (lf 4094009373) (lf 4094009373)) (node (lf 1794139) (lf 9371900865823608832078) (lf 1794139) (lf 1794139)) (node (lf 16980599029) (lf 2105588) (lf 16980599029) (lf 16980599029))) (node (node (lf 1342104577746755594) (lf 8855139800492854706200) (lf 9224263832052555104278) (lf 1342104577746755594)) (node (lf 9445588753034933305504) (lf 9150395803058917769260) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587343) (lf 747686058225090572) (lf 17114587343) (lf 17114587343)) (node (lf 3375377) (lf 6567788562548890320904) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1237135) (lf 3391773) (lf 9076707886164538376200) (lf 1237135)) (node (lf 103915460059277) (lf 7822176175558769311768) (lf 891803996690890790) (lf 103915460059277)) (node (lf 14430101703) (lf 7822338316140471222316) (lf 14430101703) (lf 14430101703)) (node (lf 2105567) (lf 90169483206670) (lf 2105567) (lf 2105567))) (node (node (lf 9961448981879765196810) (lf 3195211) (lf 7453250294686092181516) (lf 9961448981879765196810)) (node (lf 102266796671155) (lf 9372080980121890029592) (lf 9076689888258703278118) (lf 102266796671155)) (node (lf 8781650092566125297806) (lf 7822320306140008218676) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 131407143362735) (lf 93469495271466) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 10671562903) (lf 3342715) (lf 9076563774274997141518) (lf 10671562903)) (node (lf 3825541145) (lf 9298122869240100470812) (lf 16376217674) (lf 3825541145)) (node (lf 65426781003799) (lf 7822338323837052616762) (lf 65426781003799) (lf 65426781003799)) (node (lf 9150697582724241866934) (lf 1157555958064201778) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 270353) (lf 7895990169053459496976) (lf 1098987170662236180) (lf 270353)) (node (lf 8523341879) (lf 8043591156435308150824) (lf 8523341879) (lf 8523341879)) (node (lf 138003407855819) (lf 9371927891819419615318) (lf 138003407855819) (lf 138003407855819)) (node (lf 140204578824383) (lf 7305541231908302716936) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 9740205152083657170948) (lf 3424553) (lf 6272532573176966791180) (lf 9740205152083657170948)) (node (lf 61026049810447) (lf 7600842268271616311320) (lf 1125993376337838122) (lf 61026049810447)) (node (lf 118761216090248) (lf 7527091332868290822190) (lf 118761216090248) (lf 118761216090248)) (node (lf 16577847527) (lf 17248141326) (lf 16577847527) (lf 16577847527))) (node (node (lf 44531361898509) (lf 3293523) (lf 111060070252556) (lf 44531361898509)) (node (lf 99517816152213) (lf 6641602571436743295004) (lf 108863060230186) (lf 99517816152213)) (node (lf 16174948559) (lf 8043744285419708792884) (lf 16174948559) (lf 16174948559)) (node (lf 16577896691) (lf 765703206922960934) (lf 16577896691) (lf 16577896691))) (node (node (lf 84628054252200188107210760) (lf 5829855753602429288464) (lf 115458251046926) (lf 84628054252200188107210760)) (node (lf 34638576115755) (lf 8855220868584682405918) (lf 16779214970) (lf 34638576115755)) (node (lf 9076798002144061571270) (lf 7600977402648716738632) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056315) (lf 141303620354118) (lf 2056315) (lf 2056315))) (node (node (lf 127005338443943) (lf 7600959357463881646096) (lf 891802896239738902) (lf 127005338443943)) (node (lf 516153) (lf 7822338313941447966760) (lf 516153) (lf 516153)) (node (lf 14832853205) (lf 725157614459142152) (lf 14832853205) (lf 14832853205)) (node (lf 3162371) (lf 8781289765007005958152) (lf 3162371) (lf 3162371)))) (node (node (node (lf 5033287691) (lf 3277107) (lf 7748299120674179547148) (lf 5033287691)) (node (lf 8781505959783715618958) (lf 7896026202248525037592) (lf 13557334090) (lf 8781505959783715618958)) (node (lf 6241755211) (lf 9371846805035894243374) (lf 6241755211) (lf 6241755211)) (node (lf 15772246187) (lf 17248190484) (lf 15772246187) (lf 15772246187))) (node (node (lf 114908697043081) (lf 3490145) (lf 7305577264003856629774) (lf 114908697043081)) (node (lf 34638307680295) (lf 7896017197248293535772) (lf 7748524321546269409330) (lf 34638307680295)) (node (lf 1089990970954121427) (lf 7896107283534492270646) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 139104933028021) (lf 141303620091942) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 119859250970780) (lf 7600761199080276983824) (lf 82473304375316) (lf 119859250970780)) (node (lf 138001260109995) (lf 9298059819944828796958) (lf 138001260109995) (lf 138001260109995)) (node (lf 8120901657) (lf 9371873843126332932172) (lf 8120901657) (lf 8120901657)) (node (lf 138004481663163) (lf 14093533217) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 101716168319113) (lf 9372080975723843518480) (lf 8781415873493153955862) (lf 101716168319113)) (node (lf 1564833) (lf 7822203208151649861676) (lf 1564833) (lf 1564833)) (node (lf 8523604055) (lf 141303619846152) (lf 8523604055) (lf 8523604055)) (node (lf 3383707) (lf 747687707224096776) (lf 3383707) (lf 3383707)))) (node (node (node (lf 112710479126669) (lf 3440961) (lf 801730903021076492) (lf 112710479126669)) (node (lf 16174686383) (lf 7600977376260437671960) (lf 1126030759733182574) (lf 16174686383)) (node (lf 61028197556239) (lf 9371927869829187059758) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129856700463) (lf 1157536164975558678) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 117110136316053) (lf 3211639) (lf 909817294212382734) (lf 117110136316053)) (node (lf 135802505322663) (lf 7896107269240841109532) (lf 111063962566726) (lf 135802505322663)) (node (lf 134705007206549) (lf 9298113876334496874550) (lf 134705007206549) (lf 134705007206549)) (node (lf 136905775538391) (lf 1071950180607967274) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 34636696838159) (lf 6420223621556246741008) (lf 91269397528596) (lf 34636696838159)) (node (lf 12685107373) (lf 9372080983420424912926) (lf 12685107373) (lf 12685107373)) (node (lf 67626341195851) (lf 9298122896727891165262) (lf 67626341195851) (lf 67626341195851)) (node (lf 139105067049149) (lf 141303620681838) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1053944579064430763) (lf 6346391613663047041048) (lf 115458787917846) (lf 1053944579064430763)) (node (lf 696393) (lf 7822239236948668891180) (lf 696393) (lf 696393)) (node (lf 778329) (lf 909815644810723340) (lf 778329) (lf 778329)) (node (lf 3490065) (lf 1098969577670623240) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 17314168836) (lf 3211543) (lf 9076563770976462258184) (lf 17314168836)) (node (lf 26941055131661) (lf 7600770210677578252312) (lf 130851950936086) (lf 26941055131661)) (node (lf 696325) (lf 7527109346167288709164) (lf 696325) (lf 696325)) (node (lf 761937) (lf 10805673996) (lf 761937) (lf 761937))) (node (node (lf 112161729937549) (lf 3178821) (lf 1071946880663797772) (lf 112161729937549)) (node (lf 16174686377) (lf 9371864807339775852568) (lf 7305676356389798494246) (lf 16174686377)) (node (lf 114912858300559) (lf 7379517383576880857140) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203907735787) (lf 17248206870) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 116560313417877) (lf 3375481) (lf 1107975677817045006) (lf 116560313417877)) (node (lf 9076626847213796245654) (lf 7896125283639350624284) (lf 1098993771087544390) (lf 9076626847213796245654)) (node (lf 1098999269653364884) (lf 9371909859828724056118) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905775440087) (lf 1157562554597195818) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 86441664369572614550765582) (lf 6641602564839673528336) (lf 93468420816916) (lf 86441664369572614550765582)) (node (lf 16980091061) (lf 7895981175048344272936) (lf 16980091061) (lf 16980091061)) (node (lf 121510733439179) (lf 9372026966613175435342) (lf 121510733439179) (lf 121510733439179)) (node (lf 2089087) (lf 137455329034273) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1630375) (lf 3359007) (lf 16375676936) (lf 1630375)) (node (lf 11879686285) (lf 6715389545532692463640) (lf 134151560003622) (lf 11879686285)) (node (lf 5436416071) (lf 8043708252224643252268) (lf 5436416071) (lf 5436416071)) (node (lf 1810593) (lf 1157518572252381198) (lf 1810593) (lf 1810593))) (node (node (lf 13892722831) (lf 3391821) (lf 7305712370893166362636) (lf 13892722831)) (node (lf 1482805) (lf 7600770212876601507868) (lf 130853024677926) (lf 1482805)) (node (lf 5436465225) (lf 7600977391653600460852) (lf 5436465225) (lf 5436465225)) (node (lf 9372026984762365821102) (lf 108862657576993) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 118209782161559) (lf 3473789) (lf 8781451897892126474254) (lf 118209782161559)) (node (lf 12416639129) (lf 9372080982320913285148) (lf 130855977467986) (lf 12416639129)) (node (lf 103367511432038939215052822) (lf 8855364999165921312826) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13872528070710259286072) (lf 909835981346619425) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 99517413531813) (lf 7822230214356251344912) (lf 115458653700116) (lf 99517413531813)) (node (lf 12819325103) (lf 7822239234749645635624) (lf 12819325103) (lf 12819325103)) (node (lf 1810525) (lf 9372063002007264231514) (lf 1810525) (lf 1810525)) (node (lf 9445881521099197104318) (lf 1098955284019249160) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 13490135177) (lf 3260715) (lf 78074720927756) (lf 13490135177)) (node (lf 96218744414351) (lf 9371729699350954491928) (lf 1071954578855804978) (lf 96218744414351)) (node (lf 1486230763086635018) (lf 9297978763947629002798) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 15503777959) (lf 1107974028549603342) (lf 15503777959) (lf 15503777959))) (node (node (lf 44533509398537) (lf 3359063) (lf 9224317869750525509644) (lf 44533509398537)) (node (lf 134702591025301) (lf 8043555121041219354652) (lf 1098989371161919530) (lf 134702591025301)) (node (lf 16174948553) (lf 9372080995515052818484) (lf 16174948553) (lf 16174948553)) (node (lf 16577880275) (lf 891803996489564198) (lf 16577880275) (lf 16577880275))) (node (node (lf 119307280490633) (lf 6862873421732043227152) (lf 130851414065166) (lf 119307280490633)) (node (lf 11585104751533025091626) (lf 7822230222052832739358) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 9076798001593970114710) (lf 8855365006862502707272) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1702429936701104186) (lf 13557309514) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 15503581351) (lf 7600977371862391160848) (lf 134151425671190) (lf 15503581351)) (node (lf 499745) (lf 7896161319033439420456) (lf 499745) (lf 499745)) (node (lf 16980353237) (lf 747686057956655112) (lf 16980353237) (lf 16980353237)) (node (lf 3252619) (lf 7305577260705321746440) (lf 3252619) (lf 3252619)))) (node (node (node (lf 42333143932939) (lf 3359031) (lf 6272568601973985820684) (lf 42333143932939)) (node (lf 3288719377) (lf 7822257240352062128152) (lf 14094205010) (lf 3288719377)) (node (lf 114912724082829) (lf 8043708253324154880046) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980517037) (lf 1107974028952256532) (lf 16980517037) (lf 16980517037))) (node (node (lf 15944596496389) (lf 3260783) (lf 6272568603073497448462) (lf 15944596496389)) (node (lf 93696104730989123407855654) (lf 7379517370382741323804) (lf 8781596032871411892274) (lf 93696104730989123407855654)) (node (lf 1744981) (lf 7822338321638029361206) (lf 1744981) (lf 1744981)) (node (lf 1117027414004367540) (lf 1157522972178006058) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 10478164982626875768844) (lf 6420178585559972954128) (lf 801730903557947412) (lf 10478164982626875768844)) (node (lf 4094124085) (lf 9371864810638310735902) (lf 4094124085) (lf 4094124085)) (node (lf 14564368585) (lf 9298122895628379537484) (lf 14564368585) (lf 14564368585)) (node (lf 9298289549712696230074) (lf 134154512769106) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 828759099802173576) (lf 6641530511643681980440) (lf 97866601611286) (lf 828759099802173576)) (node (lf 2105533) (lf 7379508371979579588652) (lf 2105533) (lf 2105533)) (node (lf 14967070935) (lf 725160913262510092) (lf 14967070935) (lf 14967070935)) (node (lf 3244301) (lf 945846090828759048) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1409392645) (lf 3375385) (lf 7748434226463977652232) (lf 1409392645)) (node (lf 11068316686594672508940) (lf 9150296712871999160344) (lf 1099009161029337110) (lf 11068316686594672508940)) (node (lf 179225630408775) (lf 7600959372857044434988) (lf 179225630408775) (lf 179225630408775)) (node (lf 1056857) (lf 141303619878924) (lf 1056857) (lf 1056857))) (node (node (lf 17043571204107) (lf 3227975) (lf 6272640659568023879692) (lf 17043571204107)) (node (lf 1378133375436881971) (lf 8043735262827291246616) (lf 8781415882289246978086) (lf 1378133375436881971)) (node (lf 131406606491851) (lf 9371765743541136310324) (lf 131406606491851) (lf 131406606491851)) (node (lf 140203907735759) (lf 1107974029086474262) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 47830836387863) (lf 3473785) (lf 6567806580245934718990) (lf 47830836387863)) (node (lf 3825655861) (lf 7896134290838605381660) (lf 135253218738246) (lf 3825655861)) (node (lf 65426915254355) (lf 9372026953419035902006) (lf 65426915254355) (lf 65426915254355)) (node (lf 140204310323415) (lf 945853783786012705) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 14966579343) (lf 7822194185559232315408) (lf 7453286327881157722132) (lf 14966579343)) (node (lf 1564735) (lf 7822203205952626606120) (lf 1564735) (lf 1564735)) (node (lf 14832853195) (lf 9298122900026426048596) (lf 14832853195) (lf 14832853195)) (node (lf 115457138711704186634747966) (lf 5239505895649074839560) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 22541666230281) (lf 3490079) (lf 9076870015751124008968) (lf 22541666230281)) (node (lf 12684992653) (lf 7600833261072361553944) (lf 891806195714146346) (lf 12684992653)) (node (lf 5973286921) (lf 8043744281021662281772) (lf 5973286921) (lf 5973286921)) (node (lf 2105553) (lf 891801246435426318) (lf 2105553) (lf 2105553))) (node (node (lf 11745353871) (lf 3457359) (lf 9076599801972504543244) (lf 11745353871)) (node (lf 1387141674337476628) (lf 9297870667660967264284) (lf 7305712387385840779306) (lf 1387141674337476628)) (node (lf 7583965261) (lf 9298077846437966217268) (lf 7583965261) (lf 7583965261)) (node (lf 1657395039200723024) (lf 115459727441953) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 14429905047) (lf 3383707) (lf 108861181181966) (lf 14429905047)) (node (lf 16711622837) (lf 6641602572536254922782) (lf 1099009165055869010) (lf 16711622837)) (node (lf 135804250415303) (lf 9298113878533520130106) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775554745) (lf 1157540566243360838) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12081004709) (lf 7822239221555506102288) (lf 137448886583316) (lf 12081004709)) (node (lf 12819292319) (lf 7527172394363048755240) (lf 12819292319) (lf 12819292319)) (node (lf 6241869853) (lf 88520216551438) (lf 6241869853) (lf 6241869853)) (node (lf 1056893) (lf 738668413341253640) (lf 1056893) (lf 1056893)))) (node (node (node (lf 110512261177481) (lf 3440941) (lf 9224011624975863758860) (lf 110512261177481)) (node (lf 131404458746023) (lf 7527082313574408159256) (lf 909835987386449990) (lf 131404458746023)) (node (lf 129207314800843) (lf 8043618181331607306286) (lf 129207314800843) (lf 129207314800843)) (node (lf 1925323) (lf 747686058761961492) (lf 1925323) (lf 1925323))) (node (node (lf 82209907429036952849072136) (lf 3490139) (lf 137448349712396) (lf 82209907429036952849072136)) (node (lf 134702322458773) (lf 7895990175650529263644) (lf 130853293113386) (lf 134702322458773)) (node (lf 50033618231379) (lf 7896044233139708969014) (lf 50033618231379) (lf 50033618231379)) (node (lf 16309182643) (lf 945847192018108454) (lf 16309182643) (lf 16309182643))) (node (node (lf 7969822190145161560200) (lf 7822104113566684741648) (lf 1099009160492466190) (lf 7969822190145161560200)) (node (lf 16845873339) (lf 7600878300367170224158) (lf 16845873339) (lf 16845873339)) (node (lf 8120901719) (lf 9371900862525073948744) (lf 8120901719) (lf 8120901719)) (node (lf 140204713140443) (lf 134153975898186) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 31338833174537) (lf 7896134284241535614992) (lf 7305658333195195957270) (lf 31338833174537)) (node (lf 1056825) (lf 9372026945722454507560) (lf 1056825) (lf 1056825)) (node (lf 16980353181) (lf 1157533965012746248) (lf 16980353181) (lf 16980353181)) (node (lf 3326211) (lf 738672811387830280) (lf 3326211) (lf 3326211)))) (node (node (node (lf 42334217707533) (lf 3391803) (lf 7748308127873434304524) (lf 42334217707533)) (node (lf 7583703085) (lf 7527172385566955733016) (lf 1126015366570393682) (lf 7583703085)) (node (lf 14027432077) (lf 8043735274921919152174) (lf 14027432077) (lf 14027432077)) (node (lf 138554573144236) (lf 1157516373765963798) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 46732801187861) (lf 3375473) (lf 82472901722126) (lf 46732801187861)) (node (lf 135802102669491) (lf 9297978754052024352796) (lf 16376021042) (lf 135802102669491)) (node (lf 12544200349672429731860) (lf 9371864823832450269238) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 69827109511255) (lf 909820591874850858) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10537312397) (lf 7526983229984559317008) (lf 11007066132) (lf 10537312397)) (node (lf 4094074925) (lf 7896161313535881281566) (lf 4094074925) (lf 4094074925)) (node (lf 14564270233) (lf 9372026965513663807564) (lf 14564270233) (lf 14564270233)) (node (lf 1711438235534573660) (lf 15973228654) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 32438747488267) (lf 7600761203478323494936) (lf 108861718052886) (lf 32438747488267)) (node (lf 1450145) (lf 7896017206044386557996) (lf 1450145) (lf 1450145)) (node (lf 14967038159) (lf 1157507577001721868) (lf 14967038159) (lf 14967038159)) (node (lf 3244303) (lf 1107975677414391816) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1237129) (lf 3490073) (lf 108860778528776) (lf 1237129)) (node (lf 103915460059301) (lf 6715371531134182948888) (lf 9224480004834669281302) (lf 103915460059301)) (node (lf 13893181639) (lf 9150485875051465343020) (lf 13893181639) (lf 13893181639)) (node (lf 1827037) (lf 725160913396727822) (lf 1827037) (lf 1827037))) (node (node (lf 43433863553039) (lf 3408201) (lf 9076545758776975998988) (lf 43433863553039)) (node (lf 102816619602099) (lf 9298122867041077215256) (lf 8781451911086266007590) (lf 102816619602099)) (node (lf 8781650092566125297862) (lf 7896044232040197341236) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773485231) (lf 91270472278054) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1252047977422454807) (lf 3244411) (lf 93468018163726) (lf 1252047977422454807)) (node (lf 3825639465) (lf 9298113862040845713436) (lf 1126034060549767238) (lf 3825639465)) (node (lf 52232641470487) (lf 7896107285733515526202) (lf 52232641470487) (lf 52232641470487)) (node (lf 9372063017957968363734) (lf 11946696754) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 270367) (lf 7527055287578597376016) (lf 9224173758960495902740) (lf 270367)) (node (lf 8523341883) (lf 7527082322370501181480) (lf 8523341883) (lf 8523341883)) (node (lf 138003676356811) (lf 9372026969911710318676) (lf 138003676356811) (lf 138003676356811)) (node (lf 140204578889967) (lf 6124949611188743929864) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 9740061028098951421956) (lf 3260711) (lf 5534662810227242549260) (lf 9740061028098951421956)) (node (lf 34637770743847) (lf 9371720692151699734552) (lf 1071950180809293866) (lf 34637770743847)) (node (lf 114362699792520) (lf 7527082325669036064814) (lf 114362699792520) (lf 114362699792520)) (node (lf 1990887) (lf 945844441963970574) (lf 1990887) (lf 1990887))) (node (node (lf 1187857) (lf 3195219) (lf 1098987170125365260) (lf 1187857)) (node (lf 103915996995749) (lf 7822176177757792567324) (lf 8781451913285289263146) (lf 103915996995749)) (node (lf 7583965201) (lf 8043735278220454035508) (lf 7583965201) (lf 7583965201)) (node (lf 16175194321) (lf 130852890460193) (lf 16175194321) (lf 16175194321))) (node (node (lf 31337759301653) (lf 3506559) (lf 8781559984283183562766) (lf 31337759301653)) (node (lf 9150418326558640242840) (lf 7379481342685233922078) (lf 135255903092846) (lf 9150418326558640242840)) (node (lf 118211661586583) (lf 9371909862027747311674) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445854497302812229816) (lf 1071965573770756166) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 161631833489447) (lf 7822257235954015617040) (lf 747687708163620886) (lf 161631833489447)) (node (lf 17114325151) (lf 8043681228427855724584) (lf 17114325151) (lf 17114325151)) (node (lf 8389369933) (lf 17248976929) (lf 8389369933) (lf 8389369933)) (node (lf 2105597) (lf 7453124191697502322696) (lf 2105597) (lf 2105597)))) (node (node (node (lf 2885787659) (lf 3162419) (lf 6567707499954620760076) (lf 2885787659)) (node (lf 8781505959783715651750) (lf 7379517368183718068248) (lf 1107994370991112262) (lf 8781505959783715651750)) (node (lf 128657491853515) (lf 7600959373956556062766) (lf 128657491853515) (lf 128657491853515)) (node (lf 16040943787) (lf 909815645347594260) (lf 16040943787) (lf 16040943787))) (node (node (lf 114908697059469) (lf 3408225) (lf 5534689832924518449166) (lf 114908697059469)) (node (lf 9002857885867424645268) (lf 7379508363183486566428) (lf 9076870034442821681194) (lf 9002857885867424645268)) (node (lf 185823505580115) (lf 9371783759039157452854) (lf 185823505580115) (lf 185823505580115)) (node (lf 139104664576213) (lf 1071947981584711718) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14698373279) (lf 5829873768000938803216) (lf 9224480000436622770190) (lf 14698373279)) (node (lf 12819325099) (lf 7527172388865490616350) (lf 12819325099) (lf 12819325099)) (node (lf 5973385241) (lf 9372026963314640552008) (lf 5973385241) (lf 5973385241)) (node (lf 139105067032763) (lf 1157560357721391178) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 101716168335525) (lf 9371900831738748370960) (lf 7305676347593705472022) (lf 101716168335525)) (node (lf 1564861) (lf 7379481350381815316524) (lf 1564861) (lf 1564861)) (node (lf 8523604059) (lf 10805641224) (lf 8523604059) (lf 8523604059)) (node (lf 3482023) (lf 8781325793804024987656) (lf 3482023) (lf 3482023)))) (node (node (node (lf 81000834017446539126980612) (lf 3350935) (lf 9224047653772882788364) (lf 81000834017446539126980612)) (node (lf 11879702701) (lf 8043681219631762702360) (lf 16778559610) (lf 11879702701)) (node (lf 44535523139655) (lf 9298122879135705120814) (lf 44535523139655) (lf 44535523139655)) (node (lf 1957999) (lf 891801246972297238) (lf 1957999) (lf 1957999))) (node (node (lf 10182981059645553156100) (lf 3482023) (lf 765702106136264718) (lf 10182981059645553156100)) (node (lf 100617327796375) (lf 7896044218846057807900) (lf 9076870038840868192306) (lf 100617327796375)) (node (lf 121510330785941) (lf 9298086854736732602422) (lf 121510330785941) (lf 121510330785941)) (node (lf 1684412239320891446) (lf 11408850977) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 14832345229) (lf 8855148803294062952464) (lf 1125990076729212948) (lf 14832345229)) (node (lf 8389107757) (lf 9371909846634584522782) (lf 8389107757) (lf 8389107757)) (node (lf 51133398278219) (lf 8043744299713359953998) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067245757) (lf 16510099574) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1342104577880973322) (lf 9297861658262689251352) (lf 111060741341206) (lf 1342104577880973322)) (node (lf 5704884297) (lf 9371756731943835041836) (lf 5704884297) (lf 5704884297)) (node (lf 14966972575) (lf 765700456734605324) (lf 14966972575) (lf 14966972575)) (node (lf 3408145) (lf 7748380183268449107976) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1368207) (lf 3440925) (lf 9224281838754483224584) (lf 1368207)) (node (lf 12684992683) (lf 7895963151853741735960) (lf 909818395200405542) (lf 12684992683)) (node (lf 15503843527) (lf 7896125292435443646508) (lf 15503843527) (lf 15503843527)) (node (lf 1826977) (lf 90170759168014) (lf 1826977) (lf 1826977))) (node (node (lf 9961593105863934074890) (lf 3244363) (lf 93467883945996) (lf 9961593105863934074890)) (node (lf 1089973376620331187) (lf 6198817663272125448220) (lf 111061815083046) (lf 1089973376620331187)) (node (lf 8781650092566125265038) (lf 7896107282434980642868) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773255855) (lf 141298654019626) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 100615985504407) (lf 3375485) (lf 7305712371992677990414) (lf 100615985504407)) (node (lf 8120639529) (lf 9371909845535072895004) (lf 135253487173706) (lf 8120639529)) (node (lf 65426780905495) (lf 7896125300132025040954) (lf 65426780905495) (lf 65426780905495)) (node (lf 9372063017957162926262) (lf 141303620190258) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1319071) (lf 8855220860888101011472) (lf 9224263830953043476500) (lf 1319071)) (node (lf 4228243487) (lf 9371756729744811786280) (lf 4228243487) (lf 4228243487)) (node (lf 14698569931) (lf 9372026971011221946454) (lf 14698569931) (lf 14698569931)) (node (lf 140204310388927) (lf 7453115184498247565320) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 10268844169) (lf 3457321) (lf 6567680478356856487948) (lf 10268844169)) (node (lf 61026049777679) (lf 7822203197156533583896) (lf 891810593760657458) (lf 61026049777679)) (node (lf 1663051) (lf 7600878309163263246382) (lf 1663051) (lf 1663051)) (node (lf 16040911047) (lf 1071945231530573838) (lf 16040911047) (lf 16040911047))) (node (node (lf 26939175854089) (lf 3342675) (lf 8781559983183671934988) (lf 26939175854089)) (node (lf 134702322573477) (lf 7379472334386467536924) (lf 1098987172138631210) (lf 134702322573477)) (node (lf 14027448465) (lf 9298122882434240004148) (lf 14027448465) (lf 14027448465)) (node (lf 16846332147) (lf 1157518573862993958) (lf 16846332147) (lf 16846332147))) (node (node (lf 84628054252200188107194376) (lf 6198790635077291409424) (lf 8781596013080202592270) (lf 84628054252200188107194376)) (node (lf 67624193450027) (lf 9297942726354516951070) (lf 137455463252086) (lf 67624193450027)) (node (lf 8191327264458147414166) (lf 7822338331533634011208) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69827377979483) (lf 1107994370789785670) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 12282306727) (lf 7822320286348798918672) (lf 909817294749253654) (lf 12282306727)) (node (lf 516145) (lf 7896125290236420390952) (lf 516145) (lf 516145)) (node (lf 14832853197) (lf 1157503178686709768) (lf 14832853197) (lf 14832853197)) (node (lf 3187075) (lf 1098956383530893320) (lf 3187075) (lf 3187075)))) (node (node (node (lf 5033517067) (lf 3309875) (lf 81373255860236) (lf 5033517067)) (node (lf 8781505959233624260750) (lf 8043600154838469885976) (lf 1071967772995338314) (lf 8781505959233624260750)) (node (lf 5167996941) (lf 7822338317239982850094) (lf 5167996941) (lf 5167996941)) (node (lf 16980517099) (lf 1071945231933227028) (lf 16980517099) (lf 16980517099))) (node (node (lf 7674638256168252850316) (lf 3514795) (lf 7453151216593801478158) (lf 7674638256168252850316)) (node (lf 30239992635415) (lf 8043591149838238384156) (lf 108863597101106) (lf 30239992635415)) (node (lf 119861130461395) (lf 8043681236124437119030) (lf 119861130461395) (lf 119861130461395)) (node (lf 136905641074869) (lf 1107976778603741222) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14631256220) (lf 7822122127965194256400) (lf 8781325800401094754324) (lf 14631256220)) (node (lf 16845856947) (lf 7600977379558972555294) (lf 16845856947) (lf 16845856947)) (node (lf 14564384981) (lf 7896161338824648720460) (lf 14564384981) (lf 14564384981)) (node (lf 9372081034555501134042) (lf 14094180434) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 6789194545579406164104) (lf 5829873772398985314328) (lf 1098971777633435670) (lf 6789194545579406164104)) (node (lf 2105535) (lf 7895990184446622285868) (lf 2105535) (lf 2105535)) (node (lf 6376054815) (lf 1107974028146950152) (lf 6376054815) (lf 6376054815)) (node (lf 3178761) (lf 765702105733611528) (lf 3178761) (lf 3178761)))) (node (node (node (lf 112711552868493) (lf 3473729) (lf 891802895568650252) (lf 112711552868493)) (node (lf 11879686313) (lf 7822338305145354944536) (lf 135256306122870) (lf 11879686313)) (node (lf 61028197523471) (lf 9298239972726016966702) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826438094895) (lf 945844442500841494) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 117110136348821) (lf 3252619) (lf 945846091231412238) (lf 117110136348821)) (node (lf 135801968320663) (lf 9298059818845317169180) (lf 8781560015069509140550) (lf 135801968320663)) (node (lf 1098999269854716114) (lf 9371900852629469298742) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 136905775538359) (lf 1157555957527330858) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 52228882882575) (lf 7379454313390888255504) (lf 8781397857995132813332) (lf 52228882882575)) (node (lf 12685107357) (lf 6641602578033813061672) (lf 12685107357) (lf 12685107357)) (node (lf 67626072694859) (lf 9371909873022863589454) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980549853) (lf 1157560360137310318) (lf 16980549853) (lf 16980549853))) (node (node (lf 128654538801323) (lf 6420178589958019465240) (lf 8781596017478249103382) (lf 128654538801323)) (node (lf 5704851461) (lf 7896026213243641315372) (lf 5704851461) (lf 5704851461)) (node (lf 778321) (lf 945832893064945676) (lf 778321) (lf 778321)) (node (lf 3522833) (lf 7453250292487068925960) (lf 3522833) (lf 3522833)))))) (node (node (node (node (node (lf 872488965) (lf 3277079) (lf 9224137723566407106568) (lf 872488965)) (node (lf 33538124898317) (lf 7822131139562495524888) (lf 16375791638) (lf 33538124898317)) (node (lf 1459212463857270788) (lf 7600896322462261133356) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 1056861) (lf 17248124940) (lf 1056861) (lf 1056861))) (node (node (lf 112161730035853) (lf 3342661) (lf 134151425589260) (lf 112161730035853)) (node (lf 16174686353) (lf 7822347312344609701912) (lf 7453250308979743342630) (lf 16174686353)) (node (lf 122609439695047) (lf 7527091336166825705524) (lf 122609439695047) (lf 122609439695047)) (node (lf 140203907735783) (lf 1071945232067444758) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 954862087519273109) (lf 3408249) (lf 1125990076326559758) (lf 954862087519273109)) (node (lf 9076653869361651826838) (lf 8043699236229295472668) (lf 9224317901636362715206) (lf 9076653869361651826838)) (node (lf 1098999269854716052) (lf 9150566945342316298294) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 136905775440055) (lf 891810593559330866) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 10671546511) (lf 7379472327789397770256) (lf 1098971777499217940) (lf 10671546511)) (node (lf 12684992669) (lf 6715398561528040243240) (lf 12684992669) (lf 12684992669)) (node (lf 138003542139091) (lf 9372062995410194464846) (lf 138003542139091) (lf 138003542139091)) (node (lf 69827243729007) (lf 137455329091706) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 891803995751956616) (lf 3408159) (lf 135249057988616) (lf 891803995751956616)) (node (lf 103915460010125) (lf 6862963498122637312024) (lf 1107976778805067814) (lf 103915460010125)) (node (lf 5973286983) (lf 7896161321232462676012) (lf 5973286983) (lf 5973286983)) (node (lf 1777873) (lf 801729253887852558) (lf 1777873) (lf 1777873))) (node (node (lf 96217938927759) (lf 3457357) (lf 7453286323483111211020) (lf 96217938927759)) (node (lf 31339638579221) (lf 7822131141761518780444) (lf 16375922726) (lf 31339638579221)) (node (lf 7583965263) (lf 7822338320538517733428) (lf 7583965263) (lf 7583965263)) (node (lf 9372026984762097385646) (lf 108862658322502) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 12282224791) (lf 3506557) (lf 9076599803072016171022) (lf 12282224791)) (node (lf 16711622839) (lf 6715371534432717832222) (lf 16376283218) (lf 16711622839)) (node (lf 119311441748167) (lf 9298086856935755857978) (lf 119311441748167) (lf 119311441748167)) (node (lf 13872528070710259286072) (lf 909835987185123398) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 98967590600869) (lf 9371756716550672252944) (lf 130851816718356) (lf 98967590600869)) (node (lf 12819325087) (lf 7896026211044618059816) (lf 12819325087) (lf 12819325087)) (node (lf 6241869909) (lf 9372063014101892137072) (lf 6241869909) (lf 6241869909)) (node (lf 9445881518900173848766) (lf 9076428662987640897544) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 13490266249) (lf 3309867) (lf 8781289767206029213708) (lf 13490266249)) (node (lf 131403384971431) (lf 6715425574329711493144) (lf 134152365310002) (lf 131403384971431)) (node (lf 1486237360156401674) (lf 9371765740242601426990) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 1108016365720617126) (lf 1157560353694859278) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 82208726765350394861289480) (lf 3424599) (lf 130851279847436) (lf 82208726765350394861289480)) (node (lf 103915996881045) (lf 7527055294175667142684) (lf 9076707904856236048426) (lf 103915996881045)) (node (lf 14027399313) (lf 7379535399074901999670) (lf 14027399313) (lf 14027399313)) (node (lf 16577880243) (lf 1157533967026012198) (lf 16577880243) (lf 16577880243))) (node (node (lf 6789122479188201341064) (lf 7379382255796850196496) (lf 16375726094) (lf 6789122479188201341064)) (node (lf 12685107379) (lf 7896017198347805163550) (lf 12685107379) (lf 12685107379)) (node (lf 1777753) (lf 9371873840927309676616) (lf 1777753) (lf 1777753)) (node (lf 1702428837122097210) (lf 17248632906) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 1035927981531660455) (lf 7822338300747308433424) (lf 1107975678353915926) (lf 1035927981531660455)) (node (lf 1056829) (lf 8043735271623384268840) (lf 1056829) (lf 1056829)) (node (lf 14832803997) (lf 765700456466169864) (lf 14832803997) (lf 14832803997)) (node (lf 3260675) (lf 7453151213295266594824) (lf 3260675) (lf 3260675)))) (node (node (node (lf 15944059559941) (lf 3424567) (lf 6567716507153875517452) (lf 15944059559941)) (node (lf 7583703087) (lf 7896044216647034552344) (lf 1071972171041849426) (lf 7583703087)) (node (lf 14832738507) (lf 9150512897748741242926) (lf 14832738507) (lf 14832738507)) (node (lf 16174915757) (lf 1125981278890631188) (lf 16174915757) (lf 16174915757))) (node (node (lf 29139004497941) (lf 3285391) (lf 6567716508253387145230) (lf 29139004497941)) (node (lf 93696104730989123407855638) (lf 7527091322972686172188) (lf 1098993769745367090) (lf 93696104730989123407855638)) (node (lf 6241820755) (lf 7896125297933001785398) (lf 6241820755) (lf 6241820755)) (node (lf 1135041812513849524) (lf 891806195512819754) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10478164998020239958036) (lf 6641539514444890226704) (lf 891802896105521172) (lf 10478164998020239958036)) (node (lf 4094124077) (lf 7896134291938117009438) (lf 4094124077) (lf 4094124077)) (node (lf 16711885013) (lf 9371909871923351961676) (lf 16711885013) (lf 16711885013)) (node (lf 9372076526007534436538) (lf 141303620452434) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 828759099802157192) (lf 6715317487938654404632) (lf 8781451902290172985366) (lf 828759099802157192)) (node (lf 1515697) (lf 7527082324569524437036) (lf 1515697) (lf 1515697)) (node (lf 14967070927) (lf 666609719321985036) (lf 14967070927) (lf 14967070927)) (node (lf 3293453) (lf 11006967816) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 106501) (lf 3408153) (lf 97865662087176) (lf 106501)) (node (lf 1351112876781576204) (lf 9297870665461944008728) (lf 9076870023447705403414) (lf 1351112876781576204)) (node (lf 179226167279687) (lf 7822320301741961707564) (lf 179226167279687) (lf 179226167279687)) (node (lf 729121) (lf 1107974028415385612) (lf 729121) (lf 729121))) (node (node (lf 25839664226315) (lf 3260743) (lf 7453232280287582666764) (lf 25839664226315)) (node (lf 168228903354419) (lf 9298113859841822457880) (lf 9076563787469136674854) (lf 168228903354419)) (node (lf 122609439694991) (lf 7379535397975390371892) (lf 122609439694991) (lf 122609439694991)) (node (lf 140203907735727) (lf 1157560354231730198) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 47832447000599) (lf 3506553) (lf 7305676343195658960910) (lf 47832447000599)) (node (lf 3825655849) (lf 9298086840443081441308) (lf 137452242026566) (lf 3825655849)) (node (lf 48934106587159) (lf 9372062982216054931510) (lf 48934106587159) (lf 48934106587159)) (node (lf 140204310323383) (lf 945853789087875122) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 14966841503) (lf 7895981161854204739600) (lf 7748434233061047418900) (lf 14966841503)) (node (lf 4228341815) (lf 9371729708147047514152) (lf 4228341815) (lf 4228341815)) (node (lf 16846135515) (lf 9371909876321398472788) (lf 16846135515) (lf 16846135515)) (node (lf 115457138711704186634616894) (lf 5460866824533992112136) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 40133852274697) (lf 3522847) (lf 1108019657879502856) (lf 40133852274697)) (node (lf 6936768500368374268044) (lf 7822194189957278826520) (lf 909820594223661098) (lf 6936768500368374268044)) (node (lf 12101460473106039095304) (lf 9371909854331165917228) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1712289) (lf 1157533965415399438) (lf 1712289) (lf 1712289))) (node (node (lf 13892837519) (lf 3490127) (lf 9224173754562449391628) (lf 13892837519)) (node (lf 101716973740197) (lf 9371657643955939688476) (lf 7453286339975785627690) (lf 101716973740197)) (node (lf 5436448785) (lf 9371864822732938641460) (lf 5436448785) (lf 5436448785)) (node (lf 13577380161132323012656) (lf 1343521) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 963870386419859607) (lf 3408255) (lf 9224263827654508593166) (lf 963870386419859607)) (node (lf 12416524441) (lf 7379472335485979164702) (lf 1108019662845558866) (lf 12416524441)) (node (lf 122609976631495) (lf 9371900854828492554298) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905641107641) (lf 13288128545) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1368103) (lf 7896026197850478526480) (lf 1099009160895119380) (lf 1368103)) (node (lf 17114325175) (lf 7600959370658021179432) (lf 17114325175) (lf 17114325175)) (node (lf 6241820749) (lf 141300532297761) (lf 6241820749) (lf 6241820749)) (node (lf 1056889) (lf 6272532570977943535624) (lf 1056889) (lf 1056889)))) (node (node (node (lf 110512261243017) (lf 3457325) (lf 5534689831825006821388) (lf 110512261243017)) (node (lf 131403384938639) (lf 7822230218754297856024) (lf 13288898630) (lf 131403384938639)) (node (lf 1053962173398221003) (lf 9297996778346138517550) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1925291) (lf 1157516373631746068) (lf 1925291) (lf 1925291))) (node (node (lf 82209907429036952849055752) (lf 3539291) (lf 1108019658147938316) (lf 82209907429036952849055752)) (node (lf 6936804533563976614036) (lf 9297942725255005323292) (lf 16375955498) (lf 6936804533563976614036)) (node (lf 1522266157846528083) (lf 8043618185729653817398) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 9224480056519836713138) (lf 1157540564095877158) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12550660253) (lf 7895891089861657165840) (lf 9224443971639603740686) (lf 12550660253)) (node (lf 105015911276715) (lf 7822239229252087496734) (lf 105015911276715) (lf 105015911276715)) (node (lf 5973401625) (lf 9298122893429356281928) (lf 5973401625) (lf 5973401625)) (node (lf 140204713140411) (lf 134153975636042) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 10920724719606218145800) (lf 9371873810140984098832) (lf 7748380190965030502422) (lf 10920724719606218145800)) (node (lf 401441) (lf 9372062974519473537064) (lf 401441) (lf 401441)) (node (lf 1826911) (lf 909815644542287880) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 6272568599774962565128) (lf 3350935) (lf 3350935)))) (node (node (node (lf 42334217805837) (lf 3473723) (lf 82472767504396) (lf 42334217805837)) (node (lf 3288670225) (lf 7600959361861928157208) (lf 15973253230) (lf 3288670225)) (node (lf 14832738445) (lf 9371900848231422787630) (lf 14832738445) (lf 14832738445)) (node (lf 131957100478636) (lf 765700457405693974) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 10182836931263069331460) (lf 3408241) (lf 8781325797102559870990) (lf 10182836931263069331460)) (node (lf 105015642841255) (lf 9371765730346996776988) (lf 135251876560946) (lf 105015642841255)) (node (lf 134704738771155) (lf 7896134305132256542774) (lf 134704738771155) (lf 134704738771155)) (node (lf 69827109511223) (lf 1157536166317735978) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 12684861589) (lf 7822131135164449013776) (lf 1071946881200668692) (lf 12684861589)) (node (lf 4094074909) (lf 9298113863140357341214) (lf 4094074909) (lf 4094074909)) (node (lf 16711884953) (lf 9372062994310682837068) (lf 16711884953) (lf 16711884953)) (node (lf 14020102025499227422780) (lf 17248927854) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1342104577880981547) (lf 7822122132363240767512) (lf 8781541974282720559126) (lf 1342104577880981547)) (node (lf 2105521) (lf 8043591158634331406380) (lf 2105521) (lf 2105521)) (node (lf 17114587351) (lf 90170759151628) (lf 17114587351) (lf 17114587351)) (node (lf 3293455) (lf 1125990075923906568) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1368201) (lf 3522841) (lf 111059801817096) (lf 1368201)) (node (lf 95119232770189) (lf 7379454317788934766616) (lf 765703207124287526) (lf 95119232770189)) (node (lf 14430052551) (lf 9371846803936382615596) (lf 14430052551) (lf 14430052551)) (node (lf 1827033) (lf 725162012908371982) (lf 1827033) (lf 1827033))) (node (node (lf 25840603750411) (lf 3424585) (lf 6567806579146423091212) (lf 25840603750411)) (node (lf 133602945179827) (lf 9372026936926361485336) (lf 7748524314949199642662) (lf 133602945179827)) (node (lf 8191291231262545068174) (lf 7527172400960118521908) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203773452495) (lf 91270472015910) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1252047979033067543) (lf 3277179) (lf 8781415869095107444750) (lf 1252047979033067543)) (node (lf 3825639449) (lf 9371900838335818137628) (lf 115462277578826) (lf 3825639449)) (node (lf 65426781003847) (lf 9298059835337991585850) (lf 65426781003847) (lf 65426781003847)) (node (lf 9372063017957968363702) (lf 17248436274) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 270365) (lf 7600842263873569800208) (lf 7453376399873705295892) (lf 270365)) (node (lf 4228309039) (lf 7822230227550390878248) (lf 4228309039) (lf 4228309039)) (node (lf 14967070923) (lf 9372081013107238862932) (lf 14967070923) (lf 14967070923)) (node (lf 140204578889951) (lf 6272523563778688778248) (lf 140204578889951) (lf 140204578889951)))) (node (node (node (lf 9740205143287027277828) (lf 3309863) (lf 738668413609689100) (lf 9740205143287027277828)) (node (lf 25841409253391) (lf 7379481339386699038744) (lf 134151828439082) (lf 25841409253391)) (node (lf 118760746303624) (lf 7822230230848925761582) (lf 118760746303624) (lf 118760746303624)) (node (lf 1990891) (lf 1157540562485264398) (lf 1990891) (lf 1990891))) (node (node (lf 9346855575561) (lf 3227987) (lf 9076689873965052117004) (lf 9346855575561)) (node (lf 103915996995733) (lf 7895963154052764991516) (lf 9076599818465178959914) (lf 103915996995733)) (node (lf 14027448525) (lf 9298113875234985246772) (lf 14027448525) (lf 14027448525)) (node (lf 16175194289) (lf 130852890878062) (lf 16175194289) (lf 16175194289))) (node (node (lf 48932092846101) (lf 3539327) (lf 1098989369282871310) (lf 48932092846101)) (node (lf 1531963) (lf 7600842271570151194654) (lf 137454926381166) (lf 1531963)) (node (lf 135804116164759) (lf 9372026955618059157562) (lf 135804116164759) (lf 135804116164759)) (node (lf 1153058410315055288) (lf 1157555959406379078) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 161631833538599) (lf 7896044212248988041232) (lf 765702106673135638) (lf 161631833538599)) (node (lf 9371806279240076607646) (lf 9371846801737359360040) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6241755165) (lf 725156514947497992) (lf 6241755165) (lf 6241755165)) (node (lf 2105593) (lf 7748272096877392019464) (lf 2105593) (lf 2105593)))) (node (node (node (lf 5033271307) (lf 3195187) (lf 7305577262904345001996) (lf 5033271307)) (node (lf 8781442908838841073806) (lf 7527091320773662916632) (lf 1126008769500627014) (lf 8781442908838841073806)) (node (lf 128657491869899) (lf 7822320302841473335342) (lf 128657491869899) (lf 128657491869899)) (node (lf 16846250187) (lf 945837294265974804) (lf 16846250187) (lf 16846250187))) (node (node (lf 97316511015049) (lf 3440993) (lf 738671712278839310) (lf 97316511015049)) (node (lf 1499191) (lf 7527082315773431414812) (lf 1108019660161204266) (lf 1499191)) (node (lf 185823505596499) (lf 7527172402059630149686) (lf 185823505596499) (lf 185823505596499)) (node (lf 134706483601589) (lf 1157555957258895398) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12483543196) (lf 6420169578360718196752) (lf 738672812193136660) (lf 12483543196)) (node (lf 16845889723) (lf 7600959365160463040542) (lf 16845889723) (lf 16845889723)) (node (lf 8120901705) (lf 9372062992111659581512) (lf 8120901705) (lf 8120901705)) (node (lf 140204578660539) (lf 1126010968322555978) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 92919941079177) (lf 9372026932528314974224) (lf 7453250300183650320406) (lf 92919941079177)) (node (lf 1564857) (lf 7527055302971760164908) (lf 1564857) (lf 1564857)) (node (lf 6376087583) (lf 17248092168) (lf 6376087583) (lf 6376087583)) (node (lf 3514795) (lf 1098960781577469960) (lf 3514795) (lf 3514795)))) (node (node (node (lf 81000834017453136196747268) (lf 3375425) (lf 747687707492532236) (lf 81000834017453136196747268)) (node (lf 11879702697) (lf 9298059816646293913624) (lf 134156391841902) (lf 11879702697)) (node (lf 61028197556295) (lf 9371909855430677545006) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826572574799) (lf 1157533965952270358) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 99516339658901) (lf 3506545) (lf 801730903155294222) (lf 99516339658901)) (node (lf 135801968418983) (lf 7527172387765978988572) (lf 1126034059207589938) (lf 135801968418983)) (node (lf 134704470319253) (lf 9371873831031705026614) (lf 134704470319253) (lf 134704470319253)) (node (lf 1684415537855774774) (lf 11409825834) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 8117414157133615890572) (lf 9150296708473952649232) (lf 6272640663966070390804) (lf 8117414157133615890572)) (node (lf 8389107741) (lf 9372026940224896368670) (lf 8389107741) (lf 8389107741)) (node (lf 67626206978131) (lf 8855401038958056620110) (lf 67626206978131) (lf 67626206978131)) (node (lf 16980599005) (lf 17248993398) (lf 16980599005) (lf 16980599005))) (node (node (lf 102816082665643) (lf 9371648634557661675544) (lf 1098989369819742230) (lf 102816082665643)) (node (lf 630857) (lf 7379517379178834346028) (lf 630857) (lf 630857)) (node (lf 17114587295) (lf 801729253753634828) (lf 17114587295) (lf 17114587295)) (node (lf 3440913) (lf 91268592222216) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1630351) (lf 3473693) (lf 115457848393736) (lf 1630351)) (node (lf 11611234445) (lf 9371702677753190219800) (lf 945847192219435046) (lf 11611234445)) (node (lf 15503909063) (lf 8043699245025388494892) (lf 15503909063) (lf 15503909063)) (node (lf 1810649) (lf 747686058359308302) (lf 1810649) (lf 1810649))) (node (node (lf 9961593105864873598986) (lf 3260747) (lf 8781415867995595816972) (lf 9961593105864873598986)) (node (lf 133053122248883) (lf 6346391615862070296604) (lf 115459861659686) (lf 133053122248883)) (node (lf 8781650092016033906830) (lf 8043681235024925491252) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9372026984762366017742) (lf 97867541135393) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 118208171548823) (lf 3391869) (lf 7453286324582622838798) (lf 118208171548823)) (node (lf 8120639513) (lf 9371927859933582409756) (lf 137452510462026) (lf 8120639513)) (node (lf 103367511432038939215151174) (lf 9371864826031473524794) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9372058511608756486326) (lf 1107983375673507890) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1319069) (lf 9371729694952907980816) (lf 111060607123476) (lf 1319069)) (node (lf 8523341871) (lf 6863008542915004121128) (lf 8523341871) (lf 8523341871)) (node (lf 16846119123) (lf 9372062999808240975958) (lf 16846119123) (lf 16846119123)) (node (lf 9445881521099734106334) (lf 7748263089678137262088) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 11342585993) (lf 3522857) (lf 7305550241306580729868) (lf 11342585993)) (node (lf 91277957943850287122137102) (lf 7895990173451506008088) (lf 909824992270172210) (lf 91277957943850287122137102)) (node (lf 50033081294923) (lf 7822239238048180518958) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911015) (lf 1157555955648282638) (lf 16040911015) (lf 16040911015))) (node (node (lf 44531361898505) (lf 3391829) (lf 1098989369148653580) (lf 44531361898505)) (node (lf 134702322573461) (lf 7527046286976412385308) (lf 9224263843047671382058) (lf 134702322573461)) (node (lf 14027432137) (lf 9371909858729212428340) (lf 14027432137) (lf 14027432137)) (node (lf 16443662547) (lf 801732003941990438) (lf 16443662547) (lf 16443662547))) (node (node (lf 84122774184073) (lf 6346364587667236257808) (lf 1098993767329447950) (lf 84122774184073)) (node (lf 67623924949035) (lf 9371729702649489375262) (lf 1126034063234121838) (lf 67623924949035)) (node (lf 9076798002144061571222) (lf 9298077857433082495048) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69827377979451) (lf 1157560357452955718) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 15503532199) (lf 7896107262643771342864) (lf 945846091768283158) (lf 15503532199)) (node (lf 516129) (lf 8043699242826365239336) (lf 516129) (lf 516129)) (node (lf 16980353243) (lf 725160912994074632) (lf 16980353243) (lf 16980353243)) (node (lf 3195139) (lf 9076437670186895654920) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1155085) (lf 3326259) (lf 1098959682334261260) (lf 1155085)) (node (lf 1450033) (lf 9371765728147973521432) (lf 134153975922762) (lf 1450033)) (node (lf 5436448781) (lf 9371864819434403758126) (lf 5436448781) (lf 5436448781)) (node (lf 16980467917) (lf 134150350970900) (lf 16980467917) (lf 16980467917))) (node (node (lf 7674638256168252850312) (lf 3539297) (lf 81373390077966) (lf 7674638256168252850312)) (node (lf 65424633258023) (lf 9297969746852769595420) (lf 111062620389426) (lf 65424633258023)) (node (lf 133055269994707) (lf 9298059833138968330294) (lf 133055269994707) (lf 133055269994707)) (node (lf 139104664330421) (lf 1157560355305472038) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14631256222) (lf 7895909104260166680592) (lf 1098960782382776340) (lf 14631256222)) (node (lf 16845856939) (lf 7822338308443889827870) (lf 16845856939) (lf 16845856939)) (node (lf 14564384969) (lf 8043735291414593568844) (lf 14564384969) (lf 14564384969)) (node (lf 9372081034555501134010) (lf 17248698450) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 828759099802173604) (lf 6198808653873847435288) (lf 9076563778673043652630) (lf 828759099802173604)) (node (lf 1548473) (lf 9371729710346070769708) (lf 1548473) (lf 1548473)) (node (lf 8523604047) (lf 1157560353292206088) (lf 8523604047) (lf 8523604047)) (node (lf 3211529) (lf 801730902752641032) (lf 3211529) (lf 3211529)))) (node (node (node (lf 112711552966797) (lf 3506497) (lf 909817294078165004) (lf 112711552966797)) (node (lf 11879686289) (lf 7896125281440327368728) (lf 137455329378426) (lf 11879686289)) (node (lf 100949364644900102929465414) (lf 9372026949020989390894) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1648386740367253550) (lf 1157540563022135318) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 98966516727957) (lf 3277175) (lf 11007016974) (lf 98966516727957)) (node (lf 7010591510958326464662) (lf 9371846795140289593372) (lf 1098989373040967750) (lf 7010591510958326464662)) (node (lf 990910679573217428) (lf 8043744286519220420662) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 140204444672231) (lf 141303620124714) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 10551960966121102950414) (lf 7527028265980833103888) (lf 1098969578475929620) (lf 10551960966121102950414)) (node (lf 16980091067) (lf 7379472340983537303592) (lf 16980091067) (lf 16980091067)) (node (lf 12765570287955625001034) (lf 8855419053356566134862) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 16980549821) (lf 1157562559160598638) (lf 16980549821) (lf 16980549821))) (node (node (lf 128655344107691) (lf 6641539518842936737816) (lf 1098993767866318870) (lf 128655344107691)) (node (lf 598021) (lf 8043600165833586163756) (lf 598021) (lf 598021)) (node (lf 1056863) (lf 945844441829752844) (lf 1056863) (lf 1056863)) (node (lf 3178773) (lf 7748398197666958622728) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 1409359877) (lf 3293463) (lf 7305712368694143107080) (lf 1409359877)) (node (lf 11068316686594672508940) (lf 7895918115857467949080) (lf 135249997512726) (lf 11068316686594672508940)) (node (lf 1630279) (lf 7822257251347178405932) (lf 1630279) (lf 1630279)) (node (lf 761889) (lf 1071945231396356108) (lf 761889) (lf 761889))) (node (node (lf 918828892453732493) (lf 3162439) (lf 1107975677682827276) (lf 918828892453732493)) (node (lf 1466419) (lf 7896134288639582126104) (lf 7748398214159633039398) (lf 1466419)) (node (lf 131405532717255) (lf 7822239241346715402292) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507192058063) (lf 1157555956185153558) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1237015) (lf 3424633) (lf 6272640660667535507470) (lf 1237015)) (node (lf 9076653868811560468630) (lf 9298077833243826683932) (lf 130855172161606) (lf 9076653868811560468630)) (node (lf 1761367) (lf 9298140897932261146678) (lf 1761367) (lf 1761367)) (node (lf 136905775308983) (lf 1157533967831318578) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 14966579351) (lf 7527046280379342618640) (lf 9224137730163476873236) (lf 14966579351)) (node (lf 16980091053) (lf 7379481348182792060968) (lf 16980091053) (lf 16980091053)) (node (lf 14832853203) (lf 9372081009808703979598) (lf 14832853203) (lf 14832853203)) (node (lf 69827243728991) (lf 141304023384186) (lf 69827243728991) (lf 69827243728991)))) (node (node (node (lf 1122313) (lf 3440927) (lf 137448081276936) (lf 1122313)) (node (lf 12684992677) (lf 7379472332187444281368) (lf 1125991177314582566) (lf 12684992677)) (node (lf 4899528713) (lf 8043735273822407524396) (lf 4899528713) (lf 4899528713)) (node (lf 2105561) (lf 1157522970298957838) (lf 2105561) (lf 2105561))) (node (node (lf 113810124972175) (lf 3539277) (lf 7748434228663000907788) (lf 113810124972175)) (node (lf 33538661834773) (lf 7895918118056491204636) (lf 135251071254566) (lf 33538661834773)) (node (lf 5436465169) (lf 7896125296833490157620) (lf 5436465169) (lf 5436465169)) (node (lf 9372022478413690945710) (lf 108862658060358) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14429708439) (lf 3539325) (lf 7453376396575170412558) (lf 14429708439)) (node (lf 12416622761) (lf 7527028273677414498334) (lf 135254024044626) (lf 12416622761)) (node (lf 135804250415315) (lf 9371873833230728282170) (lf 135804250415315) (lf 135804250415315)) (node (lf 1693423836756377656) (lf 1157536168196784198) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 11544101029) (lf 7379517363785671557136) (lf 16375775252) (lf 11544101029)) (node (lf 17114325179) (lf 9371765736944066543656) (lf 17114325179) (lf 17114325179)) (node (lf 6241869901) (lf 9372081028500401651824) (lf 6241869901) (lf 6241869901)) (node (lf 2105473) (lf 9224002615577585745928) (lf 2105473) (lf 2105473)))) (node (node (node (lf 92919001391241) (lf 3326251) (lf 1098956383799328780) (lf 92919001391241)) (node (lf 131404458746027) (lf 6862999526919656341528) (lf 1107983375874834482) (lf 131404458746027)) (node (lf 1486237360290619402) (lf 7600896323561772761134) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1958123) (lf 1157562552718147598) (lf 1958123) (lf 1958123))) (node (node (lf 82209907356971112272592904) (lf 3359067) (lf 16375709708) (lf 82209907356971112272592904)) (node (lf 134702859460773) (lf 7600842270470639566876) (lf 115460130095146) (lf 134702859460773)) (node (lf 16174948497) (lf 7527109351664846848054) (lf 16174948497) (lf 16174948497)) (node (lf 16846315731) (lf 909818394999078950) (lf 16846315731) (lf 16846315731))) (node (node (lf 7969822190145161576596) (lf 7526956208386795044880) (lf 135249460641806) (lf 7969822190145161576596)) (node (lf 138001394393267) (lf 7379517371482252951582) (lf 138001394393267) (lf 138001394393267)) (node (lf 5973401685) (lf 7896161336625625464904) (lf 5973401685) (lf 5973401685)) (node (lf 1702429936633724986) (lf 1071967772794011722) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 1384489) (lf 7896125277042280857616) (lf 1125990076863430678) (lf 1384489)) (node (lf 466993) (lf 9371900844932887904296) (lf 466993) (lf 466993)) (node (lf 16980353229) (lf 801729253485199368) (lf 16980353229) (lf 16980353229)) (node (lf 3293443) (lf 81372987424776) (lf 3293443) (lf 3293443)))) (node (node (node (lf 24740957921293) (lf 3506487) (lf 7305586270103599759372) (lf 24740957921293)) (node (lf 3288703017) (lf 8855274908481676066840) (lf 134154512793682) (lf 3288703017)) (node (lf 121509793849485) (lf 9298086850338686091310) (lf 121509793849485) (lf 121509793849485)) (node (lf 16980222125) (lf 1125981279361122324) (lf 16980222125) (lf 16980222125))) (node (node (lf 46731190542357) (lf 3309935) (lf 7453160223793056235534) (lf 46731190542357)) (node (lf 93696104730989123407757334) (lf 7822239228152575868956) (lf 9076743938051301589042) (lf 93696104730989123407757334)) (node (lf 5704933397) (lf 8043699250522946633782) (lf 5704933397) (lf 5704933397)) (node (lf 1135043461982617780) (lf 1157533967294447658) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 10478164998020239958028) (lf 6862900443329807499280) (lf 909817294615035924) (lf 10478164998020239958028)) (node (lf 4094124061) (lf 9298086841542593069086) (lf 4094124061) (lf 4094124061)) (node (lf 14564368537) (lf 9298140910026889052236) (lf 14564368537) (lf 14564368537)) (node (lf 2072701) (lf 1108000967859552338) (lf 2072701) (lf 2072701))) (node (node (lf 1400875) (lf 7379400274593406222360) (lf 9076599807470062682134) (lf 1400875)) (node (lf 1515681) (lf 7600869300864496861228) (lf 1515681) (lf 1515681)) (node (lf 17114587355) (lf 1157506477490077708) (lf 17114587355) (lf 17114587355)) (node (lf 3326221) (lf 1071946880395362312) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 172037) (lf 3424537) (lf 9224173752363426136072) (lf 172037)) (node (lf 97318390292645) (lf 9371657641756916432920) (lf 1108019658819026966) (lf 97318390292645)) (node (lf 179226167328839) (lf 7896107278036934131756) (lf 179226167328839) (lf 179226167328839)) (node (lf 663585) (lf 1125988426924900364) (lf 663585) (lf 663585))) (node (node (lf 25840603766799) (lf 3293511) (lf 91268860657676) (lf 25840603766799)) (node (lf 168229171789875) (lf 9371900836136794882072) (lf 7305712385186817523750) (lf 168229171789875)) (node (lf 131405532717199) (lf 7527109350565335220276) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507191861423) (lf 1125988427595989014) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 47832447049751) (lf 3187075) (lf 7453250295785603809294) (lf 47832447049751)) (node (lf 3825655833) (lf 7896161312436369653788) (lf 9224444002425929318470) (lf 3825655833)) (node (lf 65426915254295) (lf 9372080996614564446262) (lf 65426915254295) (lf 65426915254295)) (node (lf 140204310192311) (lf 945853786940391474) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 8191210140627843072142) (lf 6715398548333900709904) (lf 97866467393556) (lf 8191210140627843072142)) (node (lf 4228341807) (lf 6715425583125804515368) (lf 4228341807) (lf 4228341807)) (node (lf 122610245066955) (lf 9298140914424935563348) (lf 122610245066955) (lf 122610245066955)) (node (lf 115457138711704186097745982) (lf 5534653800828964536328) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 40134926016521) (lf 3211559) (lf 1126034056389017608) (lf 40134926016521)) (node (lf 1433647) (lf 7895981166252251250712) (lf 945849391242690602) (lf 1433647)) (node (lf 118761216090310) (lf 9372026947921477763116) (lf 118761216090310) (lf 118761216090310)) (node (lf 9445732885817342951584) (lf 909815644944941070) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 113811198828687) (lf 3539279) (lf 108861046964236) (lf 113811198828687)) (node (lf 101716973740181) (lf 6641584557038233780252) (lf 7748434245155675324458) (lf 101716973740181)) (node (lf 7583965257) (lf 7822347327737772490804) (lf 7583965257) (lf 7583965257)) (node (lf 13577380161132323012656) (lf 1343649) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 1253401) (lf 3441023) (lf 7748542316153569624078) (lf 1253401)) (node (lf 16711622825) (lf 7822194193255813709854) (lf 9224480037820018114642) (lf 16711622825)) (node (lf 122609976631447) (lf 8043744288718243676218) (lf 122609976631447) (lf 122609976631447)) (node (lf 1153058410315284696) (lf 13288874054) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 30239724216359) (lf 9297978747454954586128) (lf 1108019658684809236) (lf 30239724216359)) (node (lf 12819226783) (lf 7822320299542938452008) (lf 12819226783) (lf 12819226783)) (node (lf 8389369941) (lf 2105377) (lf 8389369941) (lf 8389369941)) (node (lf 1056881) (lf 6567680476157833232392) (lf 1056881) (lf 1056881)))) (node (node (node (lf 900812294652559497) (lf 3506477) (lf 738671712144621580) (lf 900812294652559497)) (node (lf 131404458745999) (lf 7896017195049270280216) (lf 1071965573972082758) (lf 131404458745999)) (node (lf 119860593524939) (lf 9371783754641110941742) (lf 119860593524939) (lf 119860593524939)) (node (lf 16846282987) (lf 801729254290505748) (lf 16846282987) (lf 16846282987))) (node (node (lf 79724190736521) (lf 3318163) (lf 1126034056657453068) (lf 79724190736521)) (node (lf 9002857885867424759972) (lf 6715425576528734748700) (lf 135251339690026) (lf 9002857885867424759972)) (node (lf 1522266157846528083) (lf 8855274924974350483510) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 139104933028083) (lf 11141390374) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14698143901) (lf 8043465042451602014224) (lf 1108019658282156046) (lf 14698143901)) (node (lf 12819325107) (lf 7896026205547059920926) (lf 12819325107) (lf 12819325107)) (node (lf 5973385289) (lf 9371909869724328706120) (lf 5973385289) (lf 5973385289)) (node (lf 139105067229403) (lf 141303620386890) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 1333096279248805896) (lf 7896161305839299887120) (lf 91269531746326) (lf 1333096279248805896)) (node (lf 1056817) (lf 9372080988917983051816) (lf 1056817) (lf 1056817)) (node (lf 6376087639) (lf 945844441561317384) (lf 6376087639) (lf 6376087639)) (node (lf 3416479) (lf 7453160220494521352200) (lf 3416479) (lf 3416479)))) (node (node (node (lf 80999653353768227677749252) (lf 3506491) (lf 8781325796003048243212) (lf 80999653353768227677749252)) (node (lf 7583703081) (lf 7822320290746845429784) (lf 1999012) (lf 7583703081)) (node (lf 990906280989769868) (lf 8855401021365870575662) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 138554170245292) (lf 801729254424723478) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 10182981046451145187332) (lf 3441009) (lf 9076473702282449567758) (lf 10182981046451145187332)) (node (lf 105015642841239) (lf 7379535384781250838556) (lf 137450899849266) (lf 105015642841239)) (node (lf 119311307530389) (lf 8855364996966898057270) (lf 119311307530389) (lf 119311307530389)) (node (lf 66528440148023) (lf 945849391041364010) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 14832345237) (lf 7895918111459421437968) (lf 134151425654804) (lf 14832345237)) (node (lf 8389107765) (lf 8855401012569777553438) (lf 8389107765) (lf 8389107765)) (node (lf 9150562459341049888920) (lf 9372081008709192351820) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 1711438235534327868) (lf 1999009) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 1342097980676988938) (lf 7895909108658213191704) (lf 9076689879462610255894) (lf 1342097980676988938)) (node (lf 2105505) (lf 8855247897879028072492) (lf 2105505) (lf 2105505)) (node (lf 14967038111) (lf 141298251169804) (lf 14967038111) (lf 14967038111)) (node (lf 3326223) (lf 6272640657369000624136) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1630345) (lf 3375389) (lf 1098989368880218120) (lf 1630345)) (node (lf 11611234469) (lf 7527028270378879615000) (lf 801732004143317030) (lf 11611234469)) (node (lf 127008023109831) (lf 7600977387255553949740) (lf 127008023109831) (lf 127008023109831)) (node (lf 1827025) (lf 1157507577135939598) (lf 1827025) (lf 1827025))) (node (node (lf 43433863667727) (lf 3457353) (lf 7305676342096147333132) (lf 43433863667727)) (node (lf 133603213615283) (lf 9372062965723380514840) (lf 108862791794726) (lf 133603213615283)) (node (lf 8781587041621250719886) (lf 7600959377255090946100) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 140203773452463) (lf 93469495533610) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1252047979033116695) (lf 3309947) (lf 1098971777096564750) (lf 1252047979033116695)) (node (lf 8120639541) (lf 8855401011470265925660) (lf 130855440597066) (lf 8120639541)) (node (lf 47834326425623) (lf 9371846811632964010042) (lf 47834326425623) (lf 47834326425623)) (node (lf 9372063017957968232630) (lf 1071954578654478386) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 270361) (lf 7822203192758487072784) (lf 108861583835156) (lf 270361)) (node (lf 4228309023) (lf 7896017203845363302440) (lf 4228309023) (lf 4228309023)) (node (lf 16846151899) (lf 9298140915524447191126) (lf 16846151899) (lf 16846151899)) (node (lf 140204578889919) (lf 6567671468958578475016) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 9740205152083120300036) (lf 3326247) (lf 6124958620587021942796) (lf 9740205152083120300036)) (node (lf 61026049810471) (lf 7527055291976643887128) (lf 1107978977828323370) (lf 61026049810471)) (node (lf 972891882211819656) (lf 7379517380278345973806) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16242262246) (lf 10805690382) (lf 16242262246) (lf 16242262246))) (node (node (lf 26939175854093) (lf 3277139) (lf 9224263826554996965388) (lf 26939175854093)) (node (lf 134702859460787) (lf 8043537106642709839900) (lf 7453376411968333201450) (lf 134702859460787)) (node (lf 14027448521) (lf 9371900851529957670964) (lf 14027448521) (lf 14027448521)) (node (lf 1153054011731607728) (lf 17248977060) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 84628054252200188107210772) (lf 5756068777307456864272) (lf 9224281842053018107918) (lf 84628054252200188107210772)) (node (lf 33539064487979) (lf 7895990176750040891422) (lf 16510779510) (lf 33539064487979)) (node (lf 135804116066455) (lf 9372062984415078187066) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153058410180837560) (lf 134153707462726) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 100617059377319) (lf 7527172381168909221904) (lf 801730903692165142) (lf 100617059377319)) (node (lf 516157) (lf 7600977385056530694184) (lf 516157) (lf 516157)) (node (lf 8389369885) (lf 1157502079175065608) (lf 8389369885) (lf 8389369885)) (node (lf 2105585) (lf 78074452492296) (lf 2105585) (lf 2105585)))) (node (node (node (lf 2885804043) (lf 3227955) (lf 7453151215494289850380) (lf 2885804043)) (node (lf 8781505959783715651726) (lf 7822239225953552613400) (lf 945866983428735050) (lf 8781505959783715651726)) (node (lf 1679437) (lf 8855337970971087274030) (lf 1679437) (lf 1679437)) (node (lf 16846250155) (lf 10805739540) (lf 16846250155) (lf 16846250155))) (node (node (lf 97316510998665) (lf 3473761) (lf 6272559595874242691086) (lf 97316510998665)) (node (lf 31339772796967) (lf 7822230220953321111580) (lf 1126034058670719018) (lf 31339772796967)) (node (lf 120410953392339) (lf 7822320307239519846454) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104933028053) (lf 134151559979046) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14631026844) (lf 7379400270195359711248) (lf 6272568606372032331796) (lf 14631026844)) (node (lf 12550824107) (lf 7896107270340352737310) (lf 12550824107) (lf 12550824107)) (node (lf 5973286937) (lf 9372081006510169096264) (lf 5973286937) (lf 5973286937)) (node (lf 138005018534075) (lf 1126010966175072330) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 97318121808009) (lf 9372062961325334003728) (lf 93468555034646) (lf 97318121808009)) (node (lf 1564849) (lf 7600842279266732589100) (lf 1564849) (lf 1564849)) (node (lf 6376054863) (lf 1071945231127920648) (lf 6376054863) (lf 6376054863)) (node (lf 3547567) (lf 9076473698983914684424) (lf 3547567) (lf 3547567)))) (node (node (node (lf 95118293082253) (lf 3408193) (lf 765702106002046988) (lf 95118293082253)) (node (lf 11879702673) (lf 9371846792941266337816) (lf 1108016361223667822) (lf 11879702673)) (node (lf 43435743043599) (lf 8855419035764380090414) (lf 43435743043599) (lf 43435743043599)) (node (lf 69826572574767) (lf 909815645481811990) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 117108525703317) (lf 3539313) (lf 891802895702867982) (lf 117108525703317)) (node (lf 135801968418967) (lf 7822320292945868685340) (lf 7748542346939895201862) (lf 135801968418967)) (node (lf 134704738771093) (lf 7896161326730020814902) (lf 134704738771093) (lf 134704738771093)) (node (lf 140204444672243) (lf 17248370730) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1302559) (lf 9297870661063897497616) (lf 7748380189865518874644) (lf 1302559)) (node (lf 12685107381) (lf 9372062969021915398174) (lf 12685107381) (lf 12685107381)) (node (lf 67626341195859) (lf 9150548944137946316878) (lf 67626341195859) (lf 67626341195859)) (node (lf 16980598973) (lf 17249026170) (lf 16980598973) (lf 16980598973))) (node (node (lf 102266259734699) (lf 6198817661073102192664) (lf 9076707893861119770646) (lf 102266259734699)) (node (lf 5167980549) (lf 7527091331768779194412) (lf 5167980549) (lf 5167980549)) (node (lf 778333) (lf 891801246301208588) (lf 778333) (lf 778333)) (node (lf 3457297) (lf 8781397851398063046664) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1368215) (lf 3490077) (lf 9224317867551502254088) (lf 1368215)) (node (lf 97318390243469) (lf 6420241640352802766872) (lf 11141414950) (lf 97318390243469)) (node (lf 1035945575865450695) (lf 9371864818334892130348) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1810641) (lf 1157516373229092878) (lf 1810641) (lf 1810641))) (node (node (lf 10671497359) (lf 3293515) (lf 1098971776962347020) (lf 10671497359)) (node (lf 133053390684339) (lf 6715326497336932417564) (lf 1098993768940060710) (lf 133053390684339)) (node (lf 1712209) (lf 9298059832039456702516) (lf 1712209) (lf 1712209)) (node (lf 9372026984762366017710) (lf 97867542044722) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 12282175639) (lf 3416479) (lf 7748434229762512535566) (lf 12282175639)) (node (lf 12416639157) (lf 9372026939125384740892) (lf 1108019662308687946) (lf 12416639157)) (node (lf 103366625961301253300994070) (lf 7896134307331279798330) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2039929) (lf 1157560356110778418) (lf 2039929) (lf 2039929))) (node (node (lf 1319065) (lf 7379508356586416799760) (lf 1098989369685524500) (lf 1319065)) (node (lf 8523341855) (lf 7379517376979811090472) (lf 8523341855) (lf 8523341855)) (node (lf 16846119115) (lf 9372081014206750490710) (lf 16846119115) (lf 16846119115)) (node (lf 9445881521099734106302) (lf 76974940848136) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 13490069641) (lf 3195179) (lf 7453124193896525578252) (lf 13490069641)) (node (lf 131403519221931) (lf 8043564126041450856472) (lf 945853789289201714) (lf 131403519221931)) (node (lf 1486237360290627659) (lf 7896026214343152943150) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16577781959) (lf 134151224279054) (lf 16577781959) (lf 16577781959))) (node (node (lf 26939175837705) (lf 3424597) (lf 115458116829196) (lf 26939175837705)) (node (lf 101716973625493) (lf 7822194192156302082076) (lf 7748542331546732412970) (lf 101716973625493)) (node (lf 16174948557) (lf 9371927873127721943092) (lf 16174948557) (lf 16174948557)) (node (lf 16443662515) (lf 1157522971909570598) (lf 16443662515) (lf 16443662515))) (node (node (lf 119307280507029) (lf 6420151563962208682000) (lf 9076743918260092289038) (lf 119307280507029)) (node (lf 11584834534455804051498) (lf 6715425577628246376478) (lf 1126035163148402806) (lf 11584834534455804051498)) (node (lf 9076770979996205891734) (lf 9371864833728054919240) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 68727731871803) (lf 1157562556476244038) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 12282355879) (lf 9298059812248247402512) (lf 11007082518) (lf 12282355879)) (node (lf 499769) (lf 9371864816135868874792) (lf 499769) (lf 499769)) (node (lf 14832853149) (lf 725162012505718792) (lf 14832853149) (lf 14832853149)) (node (lf 3219847) (lf 9224011622776840503304) (lf 3219847) (lf 3219847)))) (node (node (node (lf 15944059559947) (lf 3391797) (lf 9224038646573628030988) (lf 15944059559947)) (node (lf 3288719405) (lf 7379535382582227583000) (lf 1107996570014367818) (lf 3288719405)) (node (lf 12249052440094493458444) (lf 7822347324439237607470) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 15772262573) (lf 134151224328212) (lf 15772262573) (lf 15772262573))) (node (node (lf 7674638256168252833928) (lf 3211631) (lf 1098959682468478990) (lf 7674638256168252833928)) (node (lf 65424633258007) (lf 9371756723147742019612) (lf 1098989371698790450) (lf 65424633258007)) (node (lf 133055538430163) (lf 9371846809433940754486) (lf 133055538430163) (lf 133055538430163)) (node (lf 1135043461982863572) (lf 1157562554328760358) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1286173) (lf 6198817656675055681552) (lf 747687708029403156) (lf 1286173)) (node (lf 9224227824150620029098) (lf 7896125284738862252062) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16711885015) (lf 9298113888429124780108) (lf 16711885015) (lf 16711885015)) (node (lf 9372081034555501002938) (lf 1157555960211685458) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 792726454291169416) (lf 6346382606463792283672) (lf 7305712376390724501526) (lf 792726454291169416)) (node (lf 1548465) (lf 6715425585324827770924) (lf 1548465) (lf 1548465)) (node (lf 6375989279) (lf 725157614727577612) (lf 6375989279) (lf 6375989279)) (node (lf 3293449) (lf 891802895300214792) (lf 3293449) (lf 3293449)))) (node (node (node (lf 94568470151309) (lf 3522881) (lf 945846091097194508) (lf 94568470151309)) (node (lf 16174686381) (lf 8043699234030272217112) (lf 1126035157779693686) (lf 16174686381)) (node (lf 100949364644900102929432590) (lf 9372062977818008420398) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1648379043718479918) (lf 10066599958) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 116558702772373) (lf 3309943) (lf 1071946880798015502) (lf 116558702772373)) (node (lf 9076653869361651925158) (lf 7600977378459460927516) (lf 9224281872839343685702) (lf 9076653869361651925158)) (node (lf 9003002018649834406036) (lf 8855401025763917086774) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140204444672215) (lf 1107978977626996778) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10551960982613844549654) (lf 7822176171160722800656) (lf 9076545763175022510100) (lf 10551960982613844549654)) (node (lf 12685058221) (lf 7527046293573482151976) (lf 12685058221) (lf 12685058221)) (node (lf 12765696389844770185298) (lf 9298140911126400680014) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 16980353213) (lf 135256305745953) (lf 16980353213) (lf 16980353213))) (node (node (lf 128655344124075) (lf 6862900447727854010392) (lf 9076743922658138800150) (lf 128655344124075)) (node (lf 696397) (lf 9371765739143089799212) (lf 696397) (lf 696397)) (node (lf 778273) (lf 945832896219463692) (lf 778273) (lf 778273)) (node (lf 3277077) (lf 93467615510536) (lf 3277077) (lf 3277077)))))))
set_option maxRecDepth 524288 in
private def p38865 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x52963da87b305961b8275bc7b50f6652a4a5286350dc23adaa54c64b0c9a1edc3d9862b0c420fb41f1822d08de19c2a52c64b0c8e193431a87b50f66189c1f494a50dbe3de4420801102d603fca53c019280552963d880f901f629743d887b51a1a156418e80e1032e1ecc6878aed0b6e0dd40b288190f9e203409d80270f6218ac31383ed07d210e40f294a399be00c45d34f8797fe192432687b107c60f6c11481ab1cc30ae41af8cd319eb3e1c77e833d1e352ffe02e87b10f6e342c3d98d0f0f4e189c3108eb704522ffc1358373041a213428287d319f6248c352c5af0edd1a8e35286310d4521063d887b71a1618ac30c83ed07b619cc12b8499188a19e467a47c39cc21ec41f1862107de05d457694a31d6e382c77e8053001618ac31383ed07d2527c52e80e501ce322c67d800305a213fc3e086cb0f860a84420833503e2080403381a7136200f406f54a38f620f8c31083ef02ea2bb4730862707d2527c52e80e501ce322c67d82d109fe0d5ca50c6cb0541527e31383ef07d2051c009814aa93b1b1ca46549b8d920d6c150549980b2110a9bcc6bf26f1525e19e9398a92b1edc3d986470cd1524e26a88b7800622dc47287c4a92318e434e548f8f6e1ecc3d8864f0d3a18cc3ae490f86b605523edc90f0fb552363d987b10b3a1d6a9ddc83727761032a45c2db271952261f683db003e006412854878af6134aa42c7b70f66193433454838f6217c4317548184f6068c0ed547f8a961eb418883950dde51f61e88725289a21e2a3dc4bd086151e6a258168a8b718643d8945aa8ef1b1415054718c2251c43c654758cea51ce30893e528e350f4468546f82a20ed2a36c275036e078a494c9291256246aa35c19d06f60e841f8539387524e4aa34c093012227eaa33c6bb0c6d5196444840ca8c7186430d83f0a8c31704237545f88921252501ca03011e28e2a2ec87707a12d565aa809301222cca5aacb55011e314aa1fd43f07a1516e24a849b0ca21a7a38bc7170c661c6aa2cc2fd060a515e362829ea7274e4c14f86c503760c12a2ad43d102d514e19e8290a8a3152ca25544f8fae23729c9c1b705f9200e9c98802a89b1f44483544b8c22206448f88d2970b2e9c1ce8b849c9b39340b0544990ee304e48f88488a1b303c60987ad0a190aa61c682a8a88f247c45e48d98faa236430854458c2a1252a21c30b0de251061e893e5287f21d4a1ec92b125150d6488880285530d8c185828907a250d4154543b923e217aa1cc1e3004610daa1bc2ab07a250d642f891f10ed50ce2b48734a8631924337542f86a20bb4a16c6c9054150ae324866c9bdf37bc6f683f0a853067ca01862707e1509e0d181e4a84b05a4a11c2ab103650864848860a83f1b0431b541d8cae18daa0dc37f059d50663218636828b067c0a254178ac6505625e84389dc7192431b4e4d903e0f443ea887c9c97392c72683f09dc33b8c77083f0a8273ae475d83f0a8230afca07c1d30351502607e9409020550361969408a817239442154098ace500aa03c2b901f94dde221937703e150160cf856b0291500e0cf8148a803226c45a53ffa6a622629fed3b109a94fee31d8636a7f3196431b53e386ea4f8a9fbc65327e14fd604e883127e723ec3f547918cb21152289c7a90bb21e42286c5130a1a18429f8c6390c6d1efe44487bf1132110a9f7c7930c721c729f5c65727d54fb64958868a7d70d640ff53e98c7649b29f3c7a90bba1e429f2c7a90f214f8e3d585b707a205a443b93e1923e20629efc7af0d5e0f4447888f310f54f7648f88eca7b722d4489c8fb12254f6610a807ea7af1b1431b48c39256230a454c8eb125622a29ead37726f94f4e0f7937fa6fe20fa9e8c2cb03554f3e31c8718900b23944024e23846e08ec71153cd8c560fbc1f6807b01b54e3e361938ea76f4edc20553cb919e223a9e4c447278f4ddc0f9484780ae08d40f947cd8f9a211a9e2c8450f93000c3e3c7c90f8d4f0e9b6840aa7831f3441b53bf906e4ef620793bb8f9a22429dcc889081d1fa648887e8a71b4e340da53b7911e233c41a53b589aa4ece20793b191122444459489b91f6226a9d7c2dd05214eb69b588b0a73b1edc3d9939c8ffb243c3fe4cef8cf619dc67753ab8c661ed43d993ab09a6138c36f8f70a75718cc3da87b311721f2442d828f05464ea63708f70a74f0b749d2c51527314e8e147939709a54e8646788b8a73f239445b539d842e19aa9cdc23703dd4e6626a8291272f22e4467885aa72b08ec0da5393922221529c8cf7b08ea3cf29c7c7b50f620fa41ed87130e2a14d417e538d905e1efc42a8290a7170b6c74647e1921e1f829c4c7b50f6613d436f538791ca21629c2c4452707000c44d938191f61f029bfd353036131fe3788c7ea6fb016c222537b8dde36129bcc7b50f660aec3705377908a4dd6467889ea6e711d49b8c44726df103c9b6d36111314dae4878882a6d31ed43d885310e254d9e10081eea6cb1edc3d88c7718f219d42235363836a4d540f95361922222229afc8fb108135f66c086771af94d7638982f70a754d6e31a93598a6613829abc1b526ab20fc9a9c911105d4d4623a840ea69f1edc3d882450d3d4d3611b81b4a6973bdc11b8f6ca6931ed43d987b10e2e0a4c37053478c821c529a2cf5f046e3b329a1c4af04de1aba9a0c1b703b9) (ReplayFast.packedGroup 6 0x1e9c315861907de0f6c2248da329da275c138849b0ce61ab447887d311ae18442e785d51b3a2ddc093818e979b1edc3d983e90022006c5e694810cd553b631583ef07da53b2a6cc7b10f6a1edc6d2862b07de0fb425284b329b236144eb846929db028c06d54e38c22537e407890911a92c866d987b50f623d3c2d780e129be2c841ba94e2a9cb1f4c3fb54e38f6a1ec459087b71b4a1e9c315862707da0fa41f183db29d62ddca71843128523554090854f095e36742ed947900ba5392a71c7b10f6a53ac5bb862b0c320044a718d85092a11240ab54eb8c4e18641f783e907b60464a0194e98022063aa72c62b0c4211bc3da87b102ee53940ab84491b09539e3eb88cca9cb1ed43d8862b0c4e0fbc1f683e907c60f6ca71843101be50a46aa89d7024200640488d9d081238b2a71c7b10f6a00ec00889d729c3024471c47d58ede24943ea881f02c9537ea628f709b671ed43d88195032e2c8454b94c51b6553764958822a9b7010c08c9402a9b31ec43da87b71b4a18ac30c84a5096636144eb80a309293d3e48387b30f6e09bc33494950c9618ac30c84930f62189c79c8f791e9e0fcc23a842f1a89535e09d892302d1535637a885511f3244447c54d383aa06a2a68c2df0955533e3da87b10c7e1c52a66c7b50f620fa41ed82fd05fe1ae431f85370e25532e4199387051953263da87b30d7e0af437054c781be2752a62c7b50f6603dc07a86e6a98718ac31384390f6252c453b54c18f661ec431586270872355c0168dd4a97f1ecc3d8862b0c4e52f621894b11aad52ee3778d9aa9731ed43d987b11b521bbc6cf44258f6a1ecc37080fb0dbd05ee3d987b10c320f6c1f7818f16f21ed46d487a70c56189c2178e391e623a0c6ab817b084a1844393944d11a952d616580fd008206a2483d4b5120d52de0178dd4a96b0b2c75854b19baa109c7984bcd8f6a189c31584310f62355454b94b1179952ce3db87b1152a2f2c6a994b180623752a57c35f02a94e2e78f938b1db952b600b94ab8c56189c21754a385b612aa3fdc7d70ff5509600982fca7bb00ac6ea536b83ca4d3e00a81dc9d6f1ed43d986270c421b8437386bd09f939869ee88489adb0654a124d6b855650ec4064d598ca64d3a686c62b0c4e0fb41f480452871342e01181e29a070d743ae4ba785fe272616e84aa84df1ec43db87b307da0f8c1ed867104de3dc433494850c9208b49bc835f29563472483c7b70f6a1ecc37086350cd109be02e87b30f6e19c41378027043a1ec46b587a70c5618641f683db0cd252543258907161201dc4e4819904e212cc06680110ff2095c24c87d518ba356447a86790d59248e40c891f101909be3d987b70ce208a43da87b107da0fa40f28bbf1ee219a431a826f0dc1241e3d887b31ade1e9c0ca85b706ea1dbc49287d5103e059a137c7b30f6e19c43da87b11ada35bc6b587a7063609bc4838077161216dc1ba8bff0ede182449186b115db1f4c47849078f6a1ec46b687b71ad609bc18d87a70c4e0fbc1f489c9010212cc35888ef0fa2241c39385510ab2358454180fb0295225e4798896936300742a048ed912a2424477483d8fae20f23e1d36b110d12ae25587b10f6a34343db8d0b0f66343c3d386270c42186433586690f862e9c30086090a9615442ac8d0319f6297427d84fd01ee03e457686e106ea1ae43b7853d123a04f43e78cd311da26c413886b0974f398407087b10f6a34343db8d0b0f66343c3d3862b07de0fb475b8aed032a16dc1ba8bff0ede0f1c18d831d123a24945d38a5d0f9e1f54476881f0d6205a425784b300ba337c4d8804d01bd3ade73080e10f6e1ecc25586690cd61ec43da8d0d1a161e9c75b8727120a241c48687cf0fa21f5448e88ef1026528c52e81970276009c66989b104e212cc35854a38f661ec468787a701ee03d467d8c8b0b5e511e1b7876e9d6f0c7418b8a5d01ea322a730c7b70f6612ac334866b0f6218841f783e31cc22bb403e81749cc31ec43da8d0d0f6e342c3d98d0f0f4e189c1f783e90b6e0dd43b78bff123a0f1c18d831d0f9e2e9c52e88ed02961ac402684af19bd2ffe1ba85b70e4e1dbc4828841923e24723e1c7b70f6612ac334866b0f621ed46868d0b1a1e1e9c31083ef07c621045d3831b04de2ffc0708e610e4e241448387cf0fa2247447786b10c0612cc3b789b106ea01ec3e14e6197fe03843d887b51a1a18ac31383ef07d2152c2aa85591a06337c52e81470a6610ba669c62b07de0fb47304bff8f4e1ecc3d88d0f0f6a34342648841174e0c6c6698bfe9cc301ec06f4cd38aa216bc39384eb288e24125ffc7b119f6396427a8f7090831edc3d984ab0cd61ed47b886bd0dc2068c75848158fae20523e1c17515d912ae2558e610c9a192c32383e90f6218ac31383ef07da3db442080110296079421c8dd529462972255c4ab1cc219243268bff26f2334a255ceb71cc2192c31a87b10f6a1edc68587b31a1e1e9c315862107de0f8c0ba8aed0b6e0dd43b7891d0f9e23b43e186df28c219c467581a309562e9c7c3c26f0d613ade73086350f6a1ecc3708f870f8539863d887b51a1a1ecc68787a701c23adc7308c8b03560dbc18b865f055633ac43085b30fa224843b74e619d6e52a4324864d0f620f8c1ed8e6099a71ec41ed83e306be334ca55cf151dee0cf47bb54a98c6a)) (q (ReplayFast.packedGroup 6 0x5f63d887b7032a01143da8da50c56189c1f783ed101a05f454a8559063a04e401380df13aa00b421c8d5282fb1ec43db83bb198224143da8da50f66189c1f783e907b605f40a380f91d12364c15e855106e60c4425583010d721b7a1b9c3ef07d2189c0a38e8907b61ec43da87b71b4a1e9c39186e9060212ac1b986bd271105f648280450f621ed43db8da50f4e18ac1f783ed0242366c2a5817d13aa037c0238bcb0636381443c872482fb1ec43da87b71b4a04846cd854b11a620943d98da70b6e065402287a702fa0ee418884ab293e046c09e8b750bb618440c180bd017236da0bec9050f621edc3da8da50242366c2a588d3104a1ecc6d385b7032a01143d3949f027a1c8c37784ab02362dd42ed861110f205f405e8db6877721dc412880d0f661ec43db8da706ea065402287b51b4a1e9c31583ef07da0c5c41d8a9510d217e42a585551b36354c685811d02462dd4255839707a2060c04480db13aa0eec6174d0b87da0fa41f183db008650a21ddc7b70f62189c1f483bb04da02dc5e58183009a2dd408e9402985f1ec43db87b51b4a21a42aa8d530a96366c2fc880d10762a5418b8877104a1ecc6d38375032a01143d38deb023a048c5ba84ab072e0f440c1826d01762f2c0268db690f3234c41287b30f621edc6d385b7032a01143da8da50f4e18ac1f783ed0dde12ac08d8b750bb618440be80890172036c4ea48698f621ed43db8da5062e1e9c48287269093366c37784aa90770c5c0ca855901ca04da407c8f310751fd60cb94d686e71ec43da87b71b4a189c30c8e8d0a7a52ea19fc3d1027221e4103c909101d05e627e86e6818b21e41e840c3a8920f42022c7b10f6e01140618a9517fe1ec43da87b71b4a0c742ac87a70c5618641f783ed07d20f6c06e8013002e00540c78b751d0638e47688bcd021205e437484ab0e4a0bf448187d910d203141288ef7046a31f2062c2870f661ec43db8da703ce0d5c69a8369067d01163d887b713aa03143fa80451aa612c430c801107b60fbc009818f16ea005400b802701862a541f683e903ba081c1288c7d011e0dcc70f8e171c462f3431c8e3c86e71edc3d887f5002a0fb41ed801113aa009c06280451aa612c41f481dd040e094463e80171a16217a103c7b10f6e030c54a819700ba1ecc6d381e7042a30bc1b98269040e0334424891f0fe5342e3db87b10c56516c35147f5818a1ec43db811f0fea52c46a947f59a1a031208fc3ed07d2342a062c7b10f6e27540618a95032e01745e5802b04da3614a598daf0fa21fd406680c5094e02246c18413023d36be01587b10f6a1edc6d2831d0ab2065c3158627101e04e408384371b471edc3d8861907de0f6c209801d1b0636ec0c7809116e9361606180172956013a6aac4d70526057269bc19702760334669c80f12121fd25ffc01d0022006c315862707da0fa40f1843729652f363db87b10c4e18641f483db0a820c146cd810d09552a5e0b580fe823f1ec43db862b07da0fbc06e89d50c4e12c42188d52818701743d987b10f6e369c3da8da50f4e18ac1f783ed152e527ca758013023e048400c8b2101c22dd425587171b36037458f819306220e5c2a585db0dde27542db837527c651e40618ddc96ef08e476a48639256218a590d49f298a2c8254bc3ed07d20f8c1ed8a9728512c863d887b50f6e369408f812109561c5c6cd86ef1f012a5e02e87b70f621ecc6d387b51b4a189c1f783e9028e038402094eb007600445e58b7513aa0c6c6d78e831c7209b40bc93e302d62c7a4ebd44b02cd23c679c8e890f6e1ec431386191eca14ec458c5171b35220e18e872302762434409c8db1025217e9a58ed08f773b1477382371e69031e0638f70849b1edc3d8863d049a1a7a212cf311e8a11d47b640c78f6a1ec43158627086252c46aa86270c5610c4a648907018e03843db87b10f4e0fb41f483e307b6354c21281e503c60b2ca5294a90356328435d939d19a60c5c1b782ab06be270442f8d17033209c43e782a910ee12ac1e881b7071e3162212c7b10c4e18ac2188d4b09ea241c22b87a7176a3cc46ea8f5d0636002420288830f7622c4268854b0a2a2ffc7ba8afd0d72109245ecf1b1db20fa41ed88bd1d11031e063801500260fa41ed8f711d063b44a648f15117b0bf4a5140c789c6031c7b887b70f6a1ecc36f86350cd5031e31583ed07de031c06e8627086223c42a884e30f621e9c1f488bd2806047c255831113ae03d47988dd517fe109c57e49d78f6a1ecc3738f70917b04043e9c6270c5610c43d894c30fa652c44e093dd17691f4e1f683e9284d031e4788f4f09c603843d8862b0c4e18841f783ed07d20f8c1ed80890032004400d8431285203fc08080c708de037c325850d290252c44e08bb51baa00aca61450d8f6e1ecc33540c787da0f6c1f183e92852189c31584310f62017403e80792986078ca5994b1138212cc0cc85510f6e1ec418e850d018e032401682711aa514360cc85af0f6a1e9c31386190fe61fd43fb87cf0fa21f4c45e891d101e235c275876f027604dc2648373005a14ec28648f19e9e16bc27187b50f6236cc5908a970aa603fc080816b29b21ed43d887a70c5618841f783ed08de192c5e688f101b611546c289d7029e05445bb8d370bbe02441c8861103023676a6e88d091e31ec43da87b71b4a) (q (ReplayFast.packedGroup 6 0x4c008818f16f21fdc6ab84af1cb23a0c08581091d6e05ec3918d9f1a1e13a417e8d551b291fdea5687d28fe33a0c28b8f5c8fa71ec43d983bb293e2a643d987b107de18ac31383ed087253046ab89d92962007406e47238f661ec4313862109fa365472c84e71eb90eee1dd87b30f620fbc31583ed27a21c8c00e801701ba207c4ec47238fa60eec3d893d10fe21ed4313861929924e24391853b0e2e20ec38947d387761ecc3d893d107de18ac1f68019002600843e947f18f661ec41f7862b07da1af435f86b90fe21c8c00c80130fa703743e947238c32189c3f885390f661ec41f483db0e451fc63d987b107de18641ed882287771ed43d987b107de18641ed87f129920eec37386df05961af435c88230f661ec4313861907d20f6c29c87f70e4720641808b791a1e53ac39147f78f661ec41f7862b07da006400980db0fa721244ec43bb8fe2532448387b30f621ed41f7862b07da13d432f87f70dc218dc07c8a9910c20eec00c801301b61f4a1ddc7b50f661ec431386190a7620ec6878717077521863d987b10046008431f94cd083a0eec68747f789ea53243d987b107de18641ed86b90fee208e010801d1032063c5bc47f78d7213d4a6487b30f6218ac31387f716f2206400994bc8fef0fbc30c83db297e004ca7447f18fe201143d887b3120e01ec4ec84b304e201f4591805d01c21fdca758b7902ae0edc2248d868fef241c02287b10f6601ec4ec84b304e2017407087b51b522a6418e85591a6e009ca6047f18f621ecc483807b13b208a443043b7833202442ef80c90fe21fdc49588f3104620740c083b702c121863d987b107de18ac30c83db103e21240098011092a063c6c394e116f121263d987b10c56189c1f683e903ca10dc5e794b71aad207e3d987b107de189c1f683e90046008400b81dd02922f3c9ee8a9890331ecc3d887b51b52189c30c83e907b614f41808d9f09561bbc0878e8c87771ecc3d894b90776367a3ecc4e30dbd1f562db83750fa91f5e46d881e8f9f1ae431b4723a972367c54c83bb821a3a3218bc18504b109be1f483e3059a3ada0bec7d71059047e31d869c818f3b447ba82dd1e29011606380170f621ed43db8da507c6011431083ef02fa2c7c0ba80e1023e531454a8197018e009c3d3855911061ba4313861907d20f6c00a8013060a1504424411f818e01141f787b10f6e18ac30c83ed07b6004400a80170026036c72088bd11e2063c4ea8b750122023c6c18c7d04a212541ab859b02b9031e02280c704de382a063c0450f621edc0be8b1f07c618841f781750f66369ca6280c70f621edc54a862b07da0fbc02280df13aa047c0108bcb296600ac6d1426f8f621edc31583ed07de011406f89d51bb202d47208bff0f621edc0be8b1f0c4e0fa4590940282fb01143d887b70c560fbc1f683e907c60f6c0be8107062e037ca1489d5152a0eec13780691b6e04c46f389071c150eee3158045077618842374317877601143158621062e11bc1374317832a1ecc3d887b71b4e16dc1ba831702ce011431583ef07da01a44ea801101b50c5e40c87cf120a1ec43db80270e46364c18b8a950f6a36942ac831d0f4e1c9a3e8c19510ed0c5e0be81070f661ec43db8da706ea16dc0ca87b51b4a189c1f783e9028e03e40708cc102ca206c3e88861062d1c8e3d887b50f6e36943d98da702fa041c1ba85b7032a1e9c31383ef07d221e454a87d9028d0eee0be81070f661ec43db8da706ea16dc3da8da50c4e0fbc1f48723004e0eec6c98879152a21a40a348798aa2065418e80e710ef04ec491816490d31ec43da87b71b4a0eec6c985510f66369c39183750b6e06540af87a701c2059407f881900821f3c5e5890506361c9a1ddc7b70f620eec6d0859b0f66369c1ba85b7032a1e9c313862109fa1f6607087d48e471edc3d8817d077636842cd87230fb21edc3d883ed07b60f8c1f4817d020e50a454a862b07de011406f89d5005634345e547d98f621edc31583ed07de011406f89d502fa041c3138db71b4601a4a3d826e8e471ec43db83ed07b60f8c1f4810728522a5431583ef008a037c4ea86270c32354ca59802d023e374429d88b11b950eee0be81070f621edc30c83ef07b60eec2e885d51b0621a45ba43bb8ae2057c0ad857102fa041c0af87b70f62189c30c83ef07d20f6c391887702ae063c3ec814707762a540728cc105260a5c255810d1b3621e43da87b10c4e1864318871513611f662b8815f02ae10ec0be87b30f621edc6d383750b6e06540708165102e1f64463857d099221e431886350c32041c1ed83ef031e1edc3da87b10c4e53ac00e801b152a14ec3898bcc90f318640be810707b60fbc0af8157031e02b422a487782fa041c0af861907de0f8c1ed835f0f22055c434c0ad031d0eee0be8107008a1edc3d8862707de0fa40a38de707762a5241dc3e907b60bf432083008e4715c421d817d020e1ecc3d887b71b4e0dd42db81950c4e18641f783e907b61ce41ad86550b021d6c46386c10d8e1f64180853d102e12ac6cd8165021a03840a38a9487771ec43da87b71b4a0c742ac87b31b4e0dd42db8195008a1e9c31583ef07da059440c87cf101a234c09d8611004e0304a63417d8f661ec43db8da706ea16dc3d3817d0f9e24743b743b9832a03840b24317862e0aaa1b9c19502c9) (ReplayFast.packedGroup 6 0x3964735938b05be3afa119cf151e623dd406393a51eb9011677b8da5189a08cc32186410e7e0b540e082f31eee01147b64d239ed2145c74640458c32189c2a087b11e623dd474187850a36011463a86f50cf223fc639d3cb081d1cfe119801b0e7d1f663a393db09a91cfe11986410c86369439f86310f6218ac313861907da0f6c7238e3d04ae391424d8e2d0f0a11542cd8e350a7214543778d851af508ce1198787803a38e2119c3ed07b636941298c4d0e7e08cc71c878705ee1c443d388231eee1f647b64c4f9cd6145c76647d98f6e1ecc3d88f311d063d7428b8c7518de31cc33a873d0e451e1e31986310f6a1ec431386190e2e0a8400c8507066a14ec2cd845508e2208c391c6310f6e1ecc798840f1112244441f8da303d908ce1f683db1b4a094c39f83e904660c1400c86310f6218ac31386191c8e38f470f8e45093638b411b878508aa166c71a85390a2a31d2119c3ed07b636941298c4d0e7e18cc3db87b30f62189c30c82a1189e1c8c00c854104661e1c3778f3d1d1a1e9c7b4851718ea31bc63986750f771cec9da47a78c66166c27047878c32189c2a086330f6a1ecc3d88da70f76361411b87851cd63a2428d840f1af62224224891109c222cc9a28ed90fb21342119c6190c4e15043db87b30f4e36c479a8ed51ef63a1c377851b05c208cc2558cff1a021e1c39d8cfd0b36054c7af8b4f09aa0604459882b1222236c444882f11ea10349a181b28e4718c431586270c3238f470f8e45093608dc377872308a9313e31386191c8e372c7c486ef00321502626cda50e7e0fb41f483db189a190c31f825305fe313c00e83db07d20bfc71e8e1f1c8a389c4e4c7851391313e31f86430c62189c30c8e471b963e2424486ef08aa00642cd853c989b0f8c1ed835f1b4a1ec41f48c4d0c823ddc7b281c10602006471e8e451c4e348c3c2833d189d3d9639f8da507c60f6c1af8c4d1eee19047c08f8700360fb41ed82571eca39127c3cda507c60f6c1af8c4d1eee3e0400d8d229aeb35d47ba4d238c56186424d8e27067a348a7c0c01b1c79313639f8da507c60f6c1af83ed04a63ddc625c7b30f623c54411833d189e313439d8c4b0b364eac7ae4f658c4e18643c286ef0e462ce27a7c18502b9349e00c883a9a4736143db87b11a4619dc6934f398c660a8278dc40f1d6f000c44489110f793a2631887b70f6619a273cc6310f6e1ecc3d88c4f189a1cec62584490cd1369631e863b0c721cfc31887b70f6238e424786a308aa08bc2cd8ed10c6211542b88da49ce32444a324da59eea3cc47ae85151b4a20d446788b909a939669c582dd05c239c2720c2dd2719382e1f683e90026078a39fc73f1ded2e9e78083ed07b60fa41f19413174e3b826f5c73d1a011cfe39f8f449ba33d4c79387b10c4e186400c8e790a82146c63a4c3f8c4e18641f483db0032150418286ee8e7f1cfc315861907da0f6c61f86410c7e094c2498dd11eee10946f3c05b0f661ec46348c671bbb1cf439d93c89bb318ac30c8493084a375678a833d188d374632088229b973df411b8ede987f38e400d8c3e9b6f1e143404db38a360b7c67646ef8f6a1ec43774daf8a363a0a6bacf6d1d063c543c294d0988335ec33b8d74987f36bc71c46ef98821bbc37686eb187d1bbe3d887b5188212ac3778c749b5f1cfc00e864491bf244446f4da987d20f6c17f80c70955369e7bd82371db933469df81b48e7f3d1439f822f1aaa18e431e805b1eee33440f9883f122220bc1178f751da236960da82e100323a0a6ccc2dd1e2136066cb873d1b31334619a8d808e7f3d143db87b10d4611c46aa8f770e7e33426d0c507081d334631887b70f6619a4335845704023672666c7b30956333439d8cd08e7f0cd46d0417b8e821cfc0bd4da3840219aa6d0c63d0c7218c43db87b30cd219ac22b82011b3a360619e863307d20f6c6d08f149aff34846c08d258e7a35fa690c7b30f623484693873b1a49368615080190609367602d937696731ec40bd8c790e7e313a4cdc6751336024459c4d9b85aa06d26c9d3d503e1361e00580729b0b19ec33c80449b07264c4e1809712d53556318862b0c32354c31d84949a87314c6a286771a8526e65aa89b88fd7027400193810fd5354e3db87b107da0f6c351869d0c7a094269ac19501ce0c6409d4269805a09a40338d369a1b1b4c31b4d0b8f5e3e1a660c6290c3a0e040ba4c7f84fa036a63ec67f08864dd44734c718bce1e92620cc4118fe31c2617d35503d92ffe0a08100829301040a44435898e0a1406e44338866189421a4bcf896a517a5e6c4bd0b7618ba357c7af0d5d2f2e0cf811d031d2dd626280da8d5b09943564b218dba170c3c04b1f833a05d254ac3f1055a08b24ecc6c509c127561ba876c9363048c1918860923b15742f584b70c5d241e32386a691e3190c31d8258917b18446ce818282cb06541b38164905b05fc2bf94e7105922c62a6810b026d220e0cc80690b6a05a2352c7ab0d4921de35e84f509bd21a630894df026d21862b0814690931b043ae48239eda08dc768481fa77606ca40cc24303fd1fde31f87f68ff319349ce47f78d864da23e9c0e70b621fd2391c59b0a7105ee0bd8f7089d3236c3fc43bb84e212cc064417b87760fbc3d987b10f6a36a4022861907d20f6ca4f8a99032e0c743e98017002a)))) (q (q (ReplayFast.packedGroup 6 0x1ed43d987b11af635dc6bc8c411ef63c647af8f7d0dda3962119c89f02eb011431986310f6a1ecc3d88175046618e43dd8b7718961d7419a8da307de313c2838ed11e2a1c5c16a938c9897011411986390f762ddc04483db07da09640ba83e306be3ddc77b8c4b1bb11eee3d887b504661eec283871705aa18c4022808907b60fb431c825903fe0cd40ba8deb1da24e3478a4deb9bd608ca3ddc631008a02241ed83ed046618e412c81ff06ba011404483db07da08cc31c82590c3218ac24d87b30f6237ac7988f6d1eee3d7423d8c690f76319a6f5ced1008a18e411d8f6c846719140ba8233008a02241f683db04a20fa417f86270c3214e47c38c4c9b4718cc31887b30f620f8c1ed835f199b167c3ad42339a4a08ca34cd3891db908ce31386190a7205d41ed83e905fe368c6268699199a523c3d98da904663ddc0638dea999b0d746664da38c6208bc0ff835d199a34967988d251ee9333619a817504670f6c1f482ff0c4e186429c87b31b523ddc06382330e763402623c571046505d60ba8639199a311c28387111e720cd46278f31008a11ec7b64c4f808a2ddc3918ef6988f01140ba8639199a2ddc04483db07da096430c862b093618cc31887b50f661ec438b82d505ee318462781b5105e244441f8da30eba311c7058f30988f1ecc3d88c6918ce39f46234da3808a18cc19a93491b45382e23d8e869b47211c77e4c4f989e3b12630c7b70f6231846378c751aa719d47b64ccd808a02241ed83ed02ea18e412c8ed887df0fbc6668f34899b0d6c3ae41759eea189c30c8539008a022431887b70f660fb41ed817504a2354c5bb86ef05aa13346828ee72712015c9ca88b9905e244441f8da303dd133637782d50c3218ac0228089093618cc31887b70f6a1ecc3d88c6118de31d433a8ed51e6a3d7c0da8477106a3d244678455117215c426684e30dbe3de25bbcb77046a08ec77d4b7796ee3aea6a9c175008a022431386190a7218c46aa8d5308e24ddc9b482d51c164e047739389046a06d44178911107e3c9c0d38045046a015c9b34f278c621edc3d98f270cd54e2676285151d993b9e77885151dcd4e060228f311da23e1c668537782ea189c30c853907d20f6c182936987da0f6c022808904a21bbc7c3ced1046a3bda795c40f26c220fa793c6310f6e1ecc1f683e3045a11a433443ef88f211ec79341759d6218c431983ef0c420f8c76c8f871e564da40fe829f042a0ae40ba812502a94da60fa934b852606aa9a1c35705413e1e1f483db060a3caa7c0c6330c621ecc3d88f6586b21d72795c3571e71360623b8cd09a4b14547ae4d07824a0572682cf350a2a3d7a666c4771e910116022801b1c71227e319863106ae07fc0e082a08f0f18fc1ed83e905fe18ec2998d751eed10963c28ed51e323d7c7a482dd084901163c3804490771e142558ed105c23a0a41bcccd02f61ecc2558ccd0e7a341a212c4ab0f6a1ecc2bd8d071a0a1cf43759398808b011431986310f661ec46818f311eee011441d8e391b020d5c79c871105ee0b5431881ff045e18e47958ed1036a20d441b88cf10e6227c45c88e9084a1e9c7ae87f11a4e15c426a44258c6207fc117862b0c32124c2128f451a4a15c421f845729093cfe207867f11c2222a795ce39008a20ec6c086391ed93c1e3188d73a73a3ac26a1c7b70f62350a699c7b30f6235e46bd873b1ae534c69db81b49a4f1ecc3d88d2702f634cc39d8d309a4b1ecc3408d2102f63492743cf5f0a2e3a1a716ce2d081d36c66d8888a91c323ec4704ed98c62223a6bec7b70f623dec7a98f6908ea15ec6be4e8da706111a744c4ab0cea33fa6c0cd810c8936963c287469b0318c4124888e9afb35f46314d278f661ec46c08d2e911f0d5c0ff483b808a38e46d2888f00321ed43d886270c3220ea447cf310c721ed43d88d270e2e14d44478ed11e2a0b6c741488f8a0e3b447b68f15111e0cd49c682911b0a4ef442e4ccf836a1f1e00187c71069223e25585070c6207fc11787b70f6606d441a88cf111e103c33a8ccf1a1239f639e8f769b4b36943224e6b87b60fa417f87b31efa3b547bd8f191ebe0b7428a84ab1a021cf472cc73b273127261ed83e905fe3cd479f8f3d1d8a27247834e2d9116372e3c28db191f623843404da59c72011431887b70f62092435181ff08e20cd46e54d239a4636c479e4d239b4a348a6e5c0191da23dd478a8e83275e21544888f310a364ee2677c7b719dd31063db87b118823182677d38d19de12aa61fc22f271901163d886330c621ecc022875d06b630fc31f87b10c6618c43d980450eb61ed431386190b3a38e400c883b907614ec38b4c3f8f6218cc31887b3008a1d741ad8c3e99db33b43768d769b633cac28c8e749b4b145428d8e7c987f30fc321863d0f6218cc31887b3008a1d6c2b8875d066a167c2ce801b1b49369e28b8f1a9b4b189c30c85390c56124c3da87b11c8a38f47168e271c6238d423a85151aee35ec3769398987f011471c801d187d31363778f74987f18c43d886330f661d743ad8571189a36941ad83ed07b6094c3db862b0c320fa417f859f0926006439f84ab19de30fc61d93911ea5369619a8ed51ef652741ad8f5f1e320b749cc8515003a3cd2626c7b10c6618c43d9875d06b618ec3d886330c621ecc3ad85710eba0cd42ce82328e7f) (ReplayFast.packedGroup 6 0x1c6c3da87b1062e18d438a812b0e250c5e2868619084a01140d689c9271e1c6c31087bb109216841f683db02ba0c5c0ff48498f661ec442447bb99da3cc428681ad084a01144e4938f0e361ed43d887890f760cd45e7863500321c5438982d50a0e311c1f7823b169d311e7188e351c4e15ec9cc4bcf884a22e602288b90c6d1eee31086190e721684315850d092605ec1f784751e9e38c20bdcd2102f61eea5bbc21d08dd272621280450d8a20ee32686368f771ecc3d88d7e884b1934212949d1eee109402286370d961e247ba81ad0f0a36a23c4c50d1ed9109632686270c3214e428681ad03ce1ecc1f683e907b610943dd82ff03fe08bc12c808900321cfc69184ab036a332c680883507261cf41b488cf0686201c435891f104a20ec79a8f3d1b5a39d43c48181022d20ee0d6873f07b60fa417f86270c3214e469187b719fe12ac6a98b768f771c8c21281ad0a1a0fb41f483db03fe096400c83051eee06b421281ff0a1a0f6c1f6825900323db441d8f74884b189c30c8539035a14343db83ed07d20f6c1ab82ff06ba27247358425045e096400c873f1a463a245bb4425835a14341ae86270c3214e44e48e6b066a10943dd8c470f211eee0d683db07d20bfc31386190a7201143db862b08e2516c00c873f1a462ddc255867719fd10960d686270c3214e44e48e6b07b60fa417f862b092610947908f8905ba33ba212c6210c3216840d68e6b07b60fa417f8d7d084a1bbc2558d85179e1eea5b4c0b5013514360228d590a1a3b4247ed36110a9143679887b1008a1edc329869d08e21a7c117850d169e22e635c8f708e3701143da87b10c4e18641f483db05fa14ec38d483786ba1d82286c0451ab23b4479886530c561ec402287b70d3a186434f8249092a31345b4822f08e223f42cd84530a1a07d40ae815b02ee01f441b8e471e423e2470882dd00a222e241bc50d0c561ec402287b70ca61a7430c869f0492125447e859b03ea0f6c6ac83e916d20bfc06388368a1b194c2864c4d8f661ec41ae859f0ec12f3e28a8d9891fb2da469280450f621edc329869f045e1a742388d5911f92dde39f8d2319a12da632987231eee194c4e686cb1a4a189c30c8653139a1b2c29c87b1008a1edc329869d0c321a7c12483571a4e2f3ca424b4f808a1ed43d887150e260b542838cd0939b011431b47ef90e61fba45cd3f503691fb646787ec905f146c20747878d8a4d7438a47238f661ec43648f64899b2d3c04889ac883b2da404789cc82eb1ed43d8817526f612aa0bac6eb0de233c2022c045011218ac30c83ed07c60f6c78381750c7a190c24d8257099a20bc1af841d1dee31846ea8f76899b18cc31887b30f6213340ba83ed1e0e0f6c02280890c7a095c32186190c56126c32087b1083a3db46308f751eee1e14634441d82ea18f478380451dee08e47b641759e0e05d4022808907da0fa41ed82510e4620bc20e863b0c7e1e1c5bb82ff189920be0ba86330c62523220ec045083a2ddc30c862b0112126c1f683db04a205d431887b30f6224541f7882f18d110761f683db008a022412887b70f620fa431c86a3083a3b447c38f31018e0bfc2388cd10a0e1bba391cf0707da0f6c022808904a205d431887b70f661c8c31d863f16ee3b4477b8f75293a015c63782d5117206d2391cf0702ea011404486310c561864391849b122a186431580450112126c3d883ed07b609445bb83ef18d21ecc417cc67105e3b423d3cf531f12379c780472382ea3c1c1f683db008a022412886330f6e1ec43518d551dee3e1c23887a70a0e4e043918c7585aa0cd4150441d87da0f6c022808904a21edc3d886390d4635547808edd1e3e368c20e82351f120cf473c4889824e05723e0c7c1000520be02283ef02ea18c4a4e87b50f6219147988f6d1eee3d1439d8059088e22644888889105e103c9ca850705aa1c5a637c63b02ea1bbc2998f6d10763dda48ac59b08a923f60638cd0883b05d431986310f661ec42cc875a882f239447e41c391ca24520bac1750c7e3dd402281750c8618ec20b8b770386141c04483db07da096431f83e90dde008418244178c62011404481750c860f6c1f6863b04b207fc0e185070c7e18cc3da87b307d2105c768823b1eea1bbc17f82932751070e02281750c8618ec0e18b77083a0114044864307b60fb431d82590c7e18cc31887b30f620fa463a8f6d1eea1e143778f77099a0bfa0e1c1c3083a05d20e1c1c3008a02240ba864307b60fb431d82590f6e1ec420b8d8518de19d463a4417882e05d20e1c631008a02240ba864307b60fb431d825903fe18fc3d881c3082e3b447ba823b18d21e14676c35d1eed105e31d8f6c83870114044864307b60fb431d82590c7e1ec41f484171da23db47ba823b0dde31d417f87851f023dda0bac1750c82349402281750c7a186404486270c8214e41f683db0386095c30c862b008a022431e849b18c218f46208f6c838718cc31887b30f62340c0e14c4f933a024459e41c382ea190469281750386189c30c86410a7218ac02280890c7a126c6278c619eda11ec7984c4f8f661ec468f8d7b1cfa35e2625cced1af5070e0ba8641038608ce00f8d22838705d40e18233066a189c30c81750c8214e43158045011218f424d863103f61eec1f7845108aa4f340a98c61113f024c04b896e8f77)) (q (ReplayFast.packedGroup 6 0x39f615d81a89cf3109c7d74e75a89a1c9a738c13d020139ae28c82e1022d396628a840c9c9b50fc3c74e47864e078a71ec2e11a0938e615d829c9c6b0b040d44d7d9afa2282718c0091fb1389e9c3871a9c2300240078fc09c171d8c3ae83ad10b1125e9af81f0860f07c424b828e86070c1c1ea83029bd7003c8b14dd98ae2115c9be482d8baa20b26eac5710a0e374636384e09b5f034403f4b4f969e13526d6c0070e351efe23a87bf26a136a6223940109a5368e0ab819d02e618ba6ccc8b709a135fe17081b49afb1f340f74761863a1bba3afc7610c6a1d7a6bdc23903dd35e604f8119031d35de41583d09aeb15c42234d6d85ba06d26acc235036935569ab81ee9aa722ac4684d35866a0552699c335108d349611a81ee9a43280c3c74d1f838e069a685c47726de110a682c131000e0454402871a9a071f2442d828c9a0322842214cff800e1f2a678c347053d31c61a58c7099df0b04a074ced851a03a42684c7f89820372638c35507e131be2b6810098c30b140d54c4d8b960e2458f4c4b920a21043b64c478756063a620c0070f912f3e2b8892a979700247e54b75857a27225a7d40126f901ce05a80050f821f8c0394b21840206aa54ac64f0c76519a501c8d91265275615d89c98d920d6c14f49b184020a8c0d5499b9ce21ef2495c16b02b5200e14688030229247e23b840e92231bd426a87830ae21d92484c399288520b60c9882c91f70dfc54a48f3832a51e2472c1951c9909a6258826891bb19ec4cd43b7894e0eda42fc1bf10bd236e1b68d6c91af0c849c947d38aa61f4a43cc5b110f11f560ca87d491ab51a450148d3837e3bda467c5531a691ab63d786ac82930cb40a448b1832e22c2465c7ab13a922063d694468e4f1eb439347258f5a1c92390c7ad0e41059e0ca816682c306540b04163832a058a0b4c19502d11e363d4878c8f1f1ea43c7478b8f521e2a066c199019903260cc80c88d571ebc35546b18f5e1ac209dc197027504de0cb81368273065c09c476f8f561dba3b5c7ab0ed51db63d5876c90e32204438482191022082456c8db119521ce46d88ac9057236c41547cb90e61f2a42ec87310b9202643988088fcf21cc3f34807919e201a400c8cf10011f9646787e48fbf233c3ef48ab91e622aa452c8f311492136479884c918b242446248bf921222fa44ac9091129219648488649193247c46448a3923e228a435c91f10d5231e49588c68fff23943ff47e391f61f8a3eec9110fb9184646e861091a3235c30848b991aa184243ec8d30c2121ee468861087a321f41e847b990f60f42001c7b900051f2e3e580028f7b1ef4001487f8f6e01143d8869c82ff064c0bf418183260602065c1990195060e0c9818290eb12bc68548618bde2f2a42cc7b118e121463d98b2090931ed4a194839834231fa41bc1a116e91fc60cf88608d4b0dbc35243bb83320eea0b2c5ab02c91f6619394808f7712f4a3040df8342037a06ec1a101b9036e0d080da831f066c0c746b78f6e1ada0a5c19f0295051e0cf81468e6f1ed439b47a58f621e9239ac7b50e691cce3da87328e631ed4398472f8f6a1cba3d1c7b10f451e863d887a08f3f1ec43cf479d8f621e723c0c7b30f0110d60d084348f13067c4d84787921220e2391c291092e07c2377c3d10c22513c43f469990ea0f42286c3d1110221fa24ec29103e6125ea058858884b500426a425b893a185c24b425584aa0f5c12d417582ea361437743ef8d7a18da119c92b10a106fe798864d008a06fc11983178d8618da119c1bf062e01143da87b30f62189c30c823307de195c36088490eb61c5438983350ae20b54283853b05f63afc9cc8ecc87df06fc02287b50f62189c30c83ef0c6a1c54389853b05f610921f7c6270c3210941f7801f0a750fbe3c484250c3218ac28683ef093606fc3da87b10e2e0bec7bb87f11c7211ec3ec8698846701143da87b10c4e18643c341bf837e1964119872308aa167c7bb47238c321434315849b07df006c21241bf846601140df8f770cae090a0dfc3ef062e08cc391862b0a1a186424986270a72006c3dd8f770cae0d740ff81bf02ea3dd23ecc7b70f6631040fa866a87df0c5c11987230a1a01147be8657048614347bd86570f661ec46828f5f003638f41f793b50ae220da391c62b0a1a186424980450c4e0fa41ed8ed51dba3b2476f84750cae1c8c17f81750a72090e363863682eb05d43da87b1189508ce11987d9048610923ecc50d062e3b443ec801f07d20f6c1808d748fb30c5c11987890c56143430c84931da2189c365835705420bcc2a0801b0f761a646d78f748f8b193410e81fc8f770fbc23a8e308d331ecc3d88d791a3e1cf46bd42438cb214343158619122a006c24d42338e720c5c286862b0c4e188430c85390f1208cc32c8698846710941198789084a1eec31386190a72143431587c51a4e07fc2b8824309361f643d88d7b08f638e23e2c6270c3214e4286862b066a006c24d84550ae21f143ecc7851ed2391423d93b48f8b1ec46bd847b0fb238d23ddc7890c4e186429c8739062e143431586210d33124c2d086991a4a18ac2868619092634cc1f78d8508ea38c47a982430f0a374234cc6210c321ce42d086270a721a6476484751a651c6e3e28002884b3b4418bc425062e196445c4317835a109402289c9271e) (q (ReplayFast.packedGroup 6 0xa1406f4e178ada051a702c923026d37762b687369b7728445ca80e7155d368e36093f09b0b09141f44d7d83f60e8c0fe4d738b76170426f4d51810a020413e80dc9a4f040c07f8329280501160228ed49a4701146d14c71808a31c25e6c04517992476022891c91f7011447d4cf5808a51aa317c0450c5d0fc602283f098f715c463cc47108a931de415886698c7347c0f64c57838e06a2627c5e1073e51c25d3cdad100a04425a7caa7021227ba59eca9f0216279259cd43d0f1d2cce0858ce493af16740ab49cd8cae0d740fe499d82ce234e1dd94e5103921fe18e85590e4a1abc411caed12151fde28d82e1103d1ede32b87f88f6b513445c47b382d602123d3c057013518ae0b581028c33166c22943ed88ee4f0ca4c426f842a069a126c06913ad06fe9f08166818f05fc0be8610808b01141378f44808b01143d38ef6808b0fb432381bf008a11c4063822f0f6e1ecca4a824d0cd5107602d93c71bc10fb6063841d037d0116063804508390f6e0ea81a6849b080422b83e2837f1ed406383ed07b606fc12680450036095a126c26f0c56186424984950c8e09323dac1bf018e08bc3db87b307da0f6c1298647008a5254335847108ae08041f188d28f6308047bc47a78c9a35ca3b4d3d706bd1a7602d93c887c7016c1f14045808a1edc3d8869c8e7f0d743e24627838e3a22255c6470c6d0f8e6be844284df09bc7b8864b018e0fb41ed83e310fe12ac0df82570c43006c12944ab8c960f8c43f80c7083b0fb41ed801d08390f8e06383ed07b60f8c0df848709121076011825887c7031c1f683db07c6121c244825687c7192c3d987b70cd2112439c83e307b6107435f835f0d721af406386270c3214e469394891a4509be3258f7104de3dda20ec64b139909be0229466818f031c325826e882b135c27d4175847606c2063c0c7008a20ec0ba43e98c9a08740fd426f818e27320bac175018e011431b86491eed05d60ba8e0482f7016c6ee41758e72208c7b287b70f6618ac310861907b605d43c2801d0042008c24c841d031e1da40bd867511ba31ec722873b0fee168463b417b8e721ecc31086190f4e319c3fb873b0b42318a0bac26f018e208c7b2817b02ea00743fb83db0c56186424c8021031e0fa414980230956107420a8e1f1c8a0b8470b441d8c560fb400b80dc87d30f6c1f4829d00460c1220ac7b1082a313c63444158f62361420e417587b6031c4118f65008a1ed43d8862b0c4e18641f683e902ea00740108017004612640c7940301ba0c143b4871318d22cf4521899d082a024462b802d1b751046420887c82eb18640638823008a1ed43d886270e2a05d4010853c82eb031c3da80450f621c5441180231eca007431087390c3216843d8862b09321da40ba8c791ea615ec7b4417b84de031c1508823004605ec1f483db060a0084411417b8e7e09bc7b28739018e208c02287b50f62188430c87f70e260bd42d085071672361411b934502f63b242bd8411169e0fd46a8473f84de3bf49bc8e9a84df1ce4411873f166609bc0118ba696670f6c1f183e907da1cfc7708eed0e72031c41180450f6a1ecc3d887f7299e1c4c77882d50a0e15ec9cc84d51176217414682a319e91cfe39f8f750e72208c31086190fee16847118f448e7f1ba43c28f7110462ccca6684ab00421cfa67ac6e119e9388e0638823299e01143d887b50e26141c16a87f71eca1edc3d9805b1c463d7c788833d093a1c8c1488d850402216c338937508ae3782711c05b0af6525c78c84d5116a226c2238d8526c9378602d84429667008c41147f986ba07fa063c0c71ee101ce02880728ed30fb41f483e307b6388c768941284df3c0c3c28f00818f1edc3d986350cd619a431586210c320f8c1ed86bb0d7e1af4063846f0b420874114835f125609ba063c7b30f6e18d433484690d721afc35d866b0402208c3b48023018d1da678a8f771d621da419e87231666015c00e8de08ed31fe477b46ad84ca1ab447588f511ee50f428688d90ed21e3a768c239046e387a42fcaed1261208e79888231e8a011442f8f771ee2379e324946690bf189c315842f1eca186441184931c0a315c469847510be379a702cf651ed9350e325846908a1217ea58801510bd208e41186270c5610bc32581bf1eca01143db87b307da0f8c3358669040211a411686371eda315ca5888d3002a217c7028ed11ef220fc7b8935326f21ae406381b498af1edc3d88d431b0a315c33a8c589ef3014c0f74b3380a60cf439148238c4e18ac21786191eca126c238801b015a006400894b11da2189c1f49403037e0fb41f183db1dee3cc43f38823166634c40848a349ecb01143db87b10c8e1a7a34ec6470d393d7634d87a49e930c9439a4f3d8332234445c94e5040e032c1e3813a9df71b2477d4f39809a0cb40a54f358ac6156c20f4f278d8e167426f4f219d6e102a741c4750885125e24b888a860f069c0d4820105460c1a3f3ce831d020fc203ac0750fce228278fc6bb1c713c1e9e281f09df70ae414f4ee7868215fc437c8ad10dd3b7e2838edd8b3a374276cc2df0521347e1008d1e96432c840f84ed586fe09cc1f84e019c0237f41f848a988fe22a43574ecd8d761b743b14ec5a78a07ba75fc2dd051933c636482b319e138f628d8e3c9d77159c0a34e89854606a2743c4171065) (ReplayFast.packedGroup 6 0x101c26486290c3614ec70a8517169e4e62031c06313ca006c01193d893cb52c422494a880c752c4224844b03420674797940f296652c4224844b281e0fac1ec848704b210fc1f381a1033606740cf85712952527c7bd81ff1eaa0cd401082fd296e377c70a82db2732279459e810b00c6017c4b549e5833a067c52a806313c952de02894b71c0d52e66f180511c2552de0cd819f00a208ec9c68e4105aa0b6c7068de90a6e04b2a59ce1d00a202046f854b1a9663bd402994b0a96752cc00c83e707c20f641f587e700363b3c00e8f2f087e15c40cd819d1ef6055478983351ed152ce71b80512963350c70146218342066c1f583d90c4202c2a4fd49f1be6015c6ef54ad8a324e62a55c12d004214e2045c1a10336067c045810f289d529628a85171d15527e02980511c412d3e0d0819b033a067c5a753d99bee01447154f698a2e0b6c9cc4f559bea01447124b4f969e017ca27443f887e166c7ad4f418b363ca2030c1a1033a01844db805f15e938061f383e107d60f642cd8e008fb306840ce807e887f10fc3ec87f98ff2016c02c8e208ff33ba402b8e2e8fb310fc0d0819d0fb238bc0288df927b23aa23ecc43f00aa01646ef81a1033a4f6470d443f87ce06840cd819d07c20fac1ec8571087e52943ec8653049207fc058801903f60cd400d801d08e202043fc80551bee37a46f88e011ef63da416d829110aa528c9b0882f1c191fe60ff83351e821fe47bd8f548fb310fca52861b0342066c0ce862d003a124c058801b045e0064a4f8ec70fb239daa4fc19b033a01540aa8f7b293d52a60d0819d010152960d0819d01025252a4bce9700b63aa2a4ad49d292d1f660aa8f7b066a522c784443f88ae066c0ce8155294a10fc4eb8f4100b63bba21fc33500320074008801b0c3606840cd819d07c2188c1f583d90ae216841af86cb087e02c411782532952016ca4b807f292a37141ec83eb07ce0f84a098ee51cda18a430d81a1033e3bfc18285410a360b843ec54a9834206747748ec7293a01fc10081ed292a20fc7a89353289606d221fc6cb0c52186c1f381a1033a18b41ec819f092610fc7748dcd1e4a39dca4e807f292a3d4418285412896146c3ecc29d14b226b43ec802b1749525632f94a2887f11c422b805b087e3b9444c9361292a102aa52c19d0336055419a8019003a006c30d81a10c5a188c2b88f7b06ba16847aa8055293e02c42388493087e194c44e81fb29464e1c7b494a5052252a416d8ec2a93f0cd40d0819d045e07d403f949ea953186c3168471092610fc3298899113a4d849c382912946529416d882f1db5529673493af1d15528e31c83169eab0f641f3801b00320bf400e861b0342066c3168ec71e4a39dc7aa8f0905b64e34148822f10aa215c0589361122611c4249840f105e1d1c2838f510f0618e4361871ca93f37a46f8948b1be9527602d80531bf1525e6f980551dd1525677284271b89523e1b9817f29ba205aa46c207018952267028168a90b17841cf8180a90306842349356a8f71afc14e5479871e0f42a38ce27052151b60d0819f038e00ac0278db4a8d7138c1518104a8d306840cf8b9f14a600ac4d3406183420674030806312ad02a625d80a8a8cb08a40d55461884e1fdaa2fc1851e9e516e0aa85bf163d513e4b781091299512e76382e11ced512623b8f1aa88f0c7c0d44cd384e212cc357454399a6032a29fc5430c2a14faa21c4ad0b5a22e2a1fc32128d950ce2fa818ea853089c11083f0843f087c11283f0a84f0eb42f6870f0f4921461c18850a81f1224228540b8ee21d72a03c641283d4fd6328848f08a14fc628b84d0a7c712ec2f2849aa7bb11a41148082a7b70eb43d140a984ee02a406d47558bce1d543d053d58cb20ea41d081fea79b0ec47ae53c9875a1e829b4c5e326d14ee610b866e84df085413793a5277206aa6d4c57b1b514eee0fe81fb034e06ac9d5837727754ee61bb93b8a77b194c0fd53bb87464ee613a83f08b93172458f53b78b8a2c7a9d5c1ab064e069a9d4c1d903514e9610a826f064e06aa9cec0191ba2137c2ad8540a727130c35b5391884e4b6a9c7c1a706fe06a29c5c57b09a94e2638a871d2703157c39b4f5d8be23d729bdc13100714de62cc8dd0a6ef07fc1bc81faa6df3e240fe865304b54da62ae8bcca6cf11e422348e3882e238a9b2c5bb08dd4d762739162a6af0874041534986423e1a094c3ab02524d162f7818e9f1319640fe4f8784f60de41f84f8186420fc27bec0151b7d3dee0cd819d06ae05527bbc19d033e501a7bac0570f953da67ba8e2500a23da46fa4f758342066c0ce8f750162006474f801d08e239bc9ec8f051bea015478481570ae2166c7b68f0c9eeb07d47b8c19b033a05527b6c51727693da610a8e9e9ecb06740cf80fe950f06840cd819f150e25340488a069ebf1b2c26e4f538cd619b41c185c70f011a3e25c868f04f21ada7a2c6310cde19ac798c4bf0d6d3c6608b840f1e2b20244484f118ab63c0e2f5862e9e0318e43c987129dfb1664229429b85760a6a77bc2db1de31f1c0d94eed84ee07ea770c55f0e6914f62ad84d70a793b5629a86c309b93b4619787369d9303942a681369d630e34185945c9d37046c0a3416380d2058a744c5ed075a1c3c3d04e458ada0cc40a54e239c4601a403689849c472aec03589569c3f))))) (q (q (q (ReplayFast.packedGroup 6 0x349279fc23908f63cfaaced3f30139566e3c18680a7674ecc26853fd8a2e4ff4ac45599884e102aa6ac2df29a9563e22b958eab2f0d640fe559584ee0fc2ac9c2f50e31564611b8ec4ab1f08040598082ab1b145c9d993f0ab1722dc9f855898a2e1032ac3c515081d56162ad84fcab070fc4a3186290a755606236862eaaff119c317848108a155f630f85c11aa155ee00b9564aaf312142334c7f80fe31fc0425577859e0e0407f557586561cdaab9c671086a020aaa2c4692a8a350aab8c3290ac2500aab7c241038955961c0837f2aca0f7c1c0837f01ba01faab6c55b0a0955ae17a81c4a72f4e5c26855698752011206cc46b01b2020aab3c02b133d559604284c100fd558e1d083f088cf118c2335561884e103286fd0df2279557e3a9837d0f013c0e22a93491e05557630986150a09556e30f86250a0955663c9875a967f322459f810b14895556aaa8b450212293aaabc323028d5556087810d13f9554e526810b1685552e26e954b09c155461d7818eaa9f067c0ce80fcaa9b09dc06e554b8b721412aa4c4950bca17ac0f0422b8456088c1f85547884e3edaaa2c5e51b0a4d5c25d849aaa870bd414e53dba7b61c62061c0c3041555062dc85c108a53bf62b2872e98f715840804599881e31ec26a443f8b323bf421f8454aa7f15c40f0553d91421112281c357053d1406281861d0a0154ee3c18746aa73016c0f85537866a08bc0ff446788ce18baa9ad403280a54ce2b0841eaa63121c6a150df89ce437aa97c211047e07eaa96c8b709a553de0cc94f68ec3065c3b049098f522422a3ec19728f952360cc948ca8930164a24539d803a4e72627c193189d53fe18694fe8f6b065c3da549f8946527aa21c19928853ac61b18eb084df0e8c1374d0b80b2342a134c55704d1540e1329502a9bf0e5ca6f54478642511a6c9c05b1b25368e3278da282c716d40b14ec9862a3b223eac7ab0fa953c632694f0aa231b64a885509865e5422a7ec55929f9078636584e083bf07841f281de8d2f085c34b4e9b86463a6a29ec5e30a793bf632a8efca7df1b049f74f018d823c02a95c35702b905260cf8148919716dc46555298cb2114aa27c385289d50762b2941c9ae70ecc6b95433876650caa93c5691da137761988ddc9c3f131c70f4e178662385a3aac3a70ea9549632c81fe9e7315ac79c55238d960a7a590c5710a0e138214dc6bf05760a6c19a8b20aa43085c0d5551f858e0692a8ec47b04763342a8dc3d707ca0bf2a8cc51b0819545e36282f70539545635f86e2a6830f741ef9340aa271554392551187060caca87c7810c3a1cdaa86c5bd0f01542e1398250aa13159439b475186fa1d443c05507832e0c54a2e55058452069aa81c6790d5d5406895914308ea44c2a7fc39d0a9a043437881af02720b9c431880aa87318a41f3862d07d650e2a7ec31d0e4953ce3a094f2a9f7538c09c54f98d7253a2a7bc4ad00d221f4451845ea9eb1ba439a54f387261e32a78c21703f153be32086369ebb1d8c3af86c11eb953b60cd819d02b153ae31c87cea9d318e425554e78d8614c427054e1891e022aa6fc109061e0b9aa6cc3eb07b2094431e8256a9af196c31b47618ab21d82a68c7850de9533e325846908a5523618c948c884b109422254cda7621342a64c477298f08d41f154c588f208e41f1547d863a1564a3e4c4b98961c9aa46c02b04da523409d54c3820e06b418249d98d8a0a8438789d8a983218c17254bf917252f646285208f6b1eb418e85590f6a1c92a5dc7930e2a4e049f754b9863e0c128b7c4e722dd0d161a2829e9a4b015c69254b78bc614eaa59c32901f2159c0a554b1847219faa4fc5490bae1842a4bc65908a1513e03e85c8a83b0cac36d8736a81f09f406f53d98ace13ea9ddc653049207fa9ccc8bb09a94d2622984b508a93e0632486bb0ee21d8a7aac8610ac204741ea81468d0f1a1c25c86b69e2311e47464de986ae0ae414c829f0c6a223c0fe81a904e60ea41098f809b7f0d5c7c44d738bea1e825a7c9150b362cf631a84e093cb0a7c18f82a08d2f19349dd44cf874206ac9a481a8887f12d43638d730d8e374478884de848b139c269408d89de14a426d408b8ca21152031c6bb0cae1dc43b1875d283a0ec434b885880c3188c0ce819b0c3610fc26480610b42018ca4a835d02a9018e0d0819d00fe1cfc114949680c310fc26486290342066c0ce8623033e15c4a58844b0892018c04584e3010202340288061293e3dec71284fd01fa0a8c0aa8335274501862b8843f2962112c2248063011606740d0808100c202362718471048a37a428b808c848b11c4046819b033e141c28a812d1c1a0b5417d82f71be237d426988b311764d4c42e81b5052208bc0f5833503fe37ca046c40f2762133a045c06329621124238843f0ae252a40458061276a145c00c8de880c3006403194b1089211c421f8571276a145c00884070c5218b42188dbf084e0182045c62d0c3652c40318407093611c421f8571293e3dec7aa8407099218a430d81a1033606740cf8155066a27946ef8b3d0a7637a428b8f692732513c6f8808b011a091459b4b3d8336067c59e49e5833a066c0aa8335293e3dec7aa819f13ca2cf659e82d5025a141c9da4b3d833a066c0aa8335293e3dec7aa819f0522216c9d084d309ce03fca5c49e580a2) (ReplayFast.packedGroup 6 0x121c9cc938d2bba0cf402b95a322094e6611a90fc9d4f3a9c02b805321fe40d4ae484692ba64412753cccf2bba08d487f48e183b6238432a86512d4123867518ea703b6079cb5496ab2d4611a483d80532bb2586477b967906c60ce427396be83b75aa421d924d2cce00740ed9231090e11542b8845105b610ecaf795cf21fa014447086672bbe4fdca98908691c31464afd93988fbf3cd4a9980fe83b748c400e82db2bde076c87f8051187e420a0edc2db2b9e009c87e823b2b964e3441a883110660cd43ef8807274223849c3952502220a34139825906c60e2c1ea93d5075e076c0ae857109aa091426983f92d7a5afc592810b00715afe0e581c9286d5af63d787a90cf955fe0ae83af04b155e6abf85952af154ce2b59532ad77141c210841e89d313a406456a9ad524864b5bc0171fb15aa6b5b96a9002e00747d58fdb00ae5864667833d1fce3fb4b5cc4872b455aa67ef922b00225aa487b56b7ad6e005c7f256b79fbe004487b82db2bde0144b5acc3f20f55ace0b58154ad630ca416756af813a15c4b56c3352d4d5aae87b922b2d5308d402b95dcaaff55e42c5957ead4f05dc0ae56a585b6202442e968b822a5a2c14656a388a2574c24796a1a4aa572492756798f9622ec26992190ae2333cb3c8454ad3f0b6cb4ec217286b06aca1a81a6ad370b6c61f5699846a522ab4bc7cf2d1a42ca11fc23f07e15a5635d96938c925062b48c7710eb55a3e10b93d0ab9f1964ae78f88ad1b0b6ca6555ef8f8e0b6cb0c95ef03695a2e151812f02015a260048fecad0f12a447954318ee250c2b12c59f2c4959f645d967cad0b0b746ac56838cd21a143ad56098caa5822b40c2172cff1dc433556098d765822b3ec571048959ee16093a8acf3123c927567789a24ec69d8840cac631aecb1855d38caa574aad1c6552b4559d610b89ccacb7597428b965b1b313afe28a939709a222cc45d935310ba59ac75f56739ad604eab38c2db051a59ac148566f846e318ab36c2310ddd59a60ca9668acd70a8c14481a9038e06cab34c19701dd4e5e28a9397275d318e61782a3051e215442b935326be318c0d84c2f835206ac0e38201185e06c2b33c64d0c9648b2b32c1a90356074c10f41118326065c0885611ac2242aa476c4af085a23b43555663a5fa533c85947438f521eac3a156618af611d47b653f1a7964e84ac483f927e157ee40493c12bf5597e2b894ceacbb100c1fe95b2acb70fe4add43fba7964e84ac483fb27e1596632894eaacaf21043b75655a46e519485056538d724fe2b1cc8b704895156a2a93e4abbf49748428659043a58e29fbc6b927ed1d169c381c3051e577c3a254ef8d7253ba3b3c9130ecd5516aa294cea95b0b7ca5656518ee219a2b1ac64d2c69086e326821b069207f2b27c22927a1593615d81aaac970b8428c8d7f1d0e5342b24c28101b9591e2f6879cac27192cb0956458d7e18dab21c6330ee23e043ae8f452c830f5c42c563f85765192b1ec2011e0d58eeae781fcac131dc4b04562b8dc24ea4b1550c3867a430ab1cc4690cdd532ea329505286b0a8c0e394ca9cd70cd49d7409585b6146426888b3117650d49a988f910ba1f2c73581151afe06cc37a8ebf1db2064c1c88133012a09843d49485054e35dab1bc3b30f49582637286e12a825822b1ac21d08d219b2b19c7c7272957963b895e51f0158c63b886e4ac5f0b749ca506380a2418a0f5c1b503d60a42b16c00d00123e52b15c5650e6958a628c84d12bff0b6caff562782620452b12c3351f01588eaed9338ac4319343e7561f842e069ab0ec053207d333e16d8237199d586e00487c8ac330b6ca385617aaca0b42b0ac23903e5584e24084850c5e11942c58452ab930b6cae45611838e5412b07c05b067a51c2ae4c33d2b9158364618522ac17016c22355db867a015caed4f1180b23c42b04c56509f9581e2f687a2ac0b193c12155fb9afe57ec735560385b60b7c950486f8b0221bc1a1559f80ae567a3b3c7670e89580640a8934abff22cc45d935310ba06ccafec6271d7d57ee04a87caabf3195422a55f78af60cf46c955f58e1218da883c05b00b2441a0c1d3e5030657ce0be8934abd708dc3e48835108a57aaa0fc655283d57c614895ef845e0cd4a9253d385964f440d48201038e4f4aaf6c2372bd707bc68f81b0abd31aec93d55e785c206caaf2c75b2bc70e9c3d255e1858e06aa2c4c6550b11577e3b382a30dc9577616d8cceabb74f1442355d985b6340a61fc3e9187e1f12ac0c46b2b01575e2cf94ceabab057c07955d38b3e114aa7bc5b529ed574602990a4ab3f1f24acf4589aaf2164c2c4957e9d8b08e476255cf83f630fe19a8c3eaaf31154abc8452ab9b0ea412855cb85b64e52ad0c83510b656840da4d539aa611f2ae4c2372719571ea9b81b4ab8b0b7ca6855c3864a1cdaae0c0cd0ff618429b8c47726e156fe30a818eab7b0cf40f948bf917e13aaaddceb72b11110e9e18442ab73228474155b7801a41f2adac00d2b6936862388da0ab37566c38e55b5801e413aad9d58927624fc2ad8c0091f3d56be8e0848f21c156b60069076a09b0034007904cab570034007905ea30b139c8c255a989ce469a493c815124d20f641e88f6ab4f01443e454cba99606ca78cc51b05be3c62ad2c00f22bd568e2cf8454ab4354dc148559f908a)) (q (ReplayFast.packedGroup 6 0x27f43068607079222040cb81930c1e18341e683c90e4d39d61e683c90786009c625c2091096283e3c381ce90db283c0cc880f0326065c49c81911de606544ed96c52caa27fc306860707920f0c32687c503fa57fc192831f141639d439c886d1896283285ac03f140139d60c9819713fa282c0cc8939015206544ed860d0c0e0f2485a8881941a220473a8920a16b0e142e586670f022c7c0ae94970202179c85a4a0f8332203c0c9819712720644779819513b65b144ff860f0c1a0f341e48a0f0c9a07f4aff832514165b24393c66314121ac44118726ad93064c0cb83251416183430383c90786283439e8c4a90db065c0c9860f079a0f0c1de866314121ac44368342ad8f0c7c9d4480f9de6203cb62c3a907425952776c27d1dd957fe0ff81fd04ee0e141f8480f9de6203caff813d064606540cc8193002a00ec17e830512a60d5c07a9456abff04f41d58011031e17a400a832305fa0c141ab945701ea056a407c80f07563a6c08d86150022063a7b0c4c72bfd3cb62048f2c9eb33d7c26e801500261b0c1814e5d9ec2139c72e4e7f9e5a39fc28b8f58ad8700ec4a956c1842a07da4bac20f1217075c0d3480f8c1a0f341e481990326009c00980410076385c4af89750e4e242c40781cead7f0a4ca8b80fb02b55ad61c08b1e89e313c4af756ab80a6002c3de5563863e558aab4c23703614fae32386b51ea53a9e18f8ea72ad24faa175c2eb055e0a72b54c0052b3d555635f829e967f555459f56a58b72179c317423f848e08fab51d56d2a2d550614181a6aa2f1b2c26f5311aa824c429dcc64d277152ce15d81a49dab3b5429a82f72a2e004ca59812cad431b1417a86410e3952e6a5094b92a455a7e44c929f91be36da436caed10d945f68be84e7253d5a5e0aa967987560a82109c213056606aaafdc1d12bf558961b19624acc71b2c14e56558c9a07fab14c6c50d921e7ab12c3130d3157fe14280daabf7083c0d355f18d7e0aec14e84cf053d57be35e84deab9f0a3442a93612a31565e1d4827907e155fe2b4872eaaf3020425d80a31aa15566098800701e154ee3368669070e170c3c053f18c6618c422984df09c21704988c55b1e054ace3279558a16f16e42ad85e30c5d31be63786e2a16b13d42d0509d80aa116c2225077898619a262bc56d06621cd25b4c35f074a055a480c16b02ad21be02896328fbf09ccabf471f846a08ec959449da7e62da2209c2bd0c550fee32583fb093a104c04a965d001a100cb14871e8de70cf49d1449d87f65a3420983fb20ee025400e84870012003416d80171f2a3e2c11a95a3271a0cf47d3441387f65a3404a8001001a00241fd8413093a59747cc449d87f60254000800d0012104cb4f82db0022127437995c9046e597485b938d2ba6167cad18335096a05742f9849a8de742c482285172af64f046ac449da12e427481c85172a39104e00e969f2d1a0b6c20980171f2a3e2cae482371ab23e9c9c688350b3e568c19a87ed02ba11c40bb809c8827005c7d043fb812a59741fd80950012003c006800105b6104c379922b20f63f7c8b2816b0fbe1c8c24e8201046a01fc06790f68fbf0cd419e892b0b3e4952379c63b090e005c7088f911b8205ac3ef957888270fec43783fb035a025400e8255001a00242018401002e38447ed8f911f5637047f49579046a11a427b8c5a87f7025416d841307f63a62209c0950012003416d8413002e5ad2209cc3f1f210a4616581a882231224ad140958222025432585172af64f0442e9670812b192c088809509c9045e62b8ef6812b045c20982910222014c38f80950de51c7e48086390f9e1c7a480d68d21691c7eb4b931085230444272863b003a121c16d805708aa565c2b895a30e3e0cf46318291045e215c35389132a751c7e8a987cf22a11bce26481070dd214fc0d682870606146416d843b27e258a4aff84e307fe1354b528ce50ae22404b3186f305964f4438f86670dcd104e08b811108264c1c66780532d1a42ba9f8d68d20a94286056815c8827045c08890a1035a041c14386e90606146416d96292bfe0fe426a857108aa104c20c8cd8a1430444850863f2666333cb46805321914286088801d2142577466782352285428602980572d1a41243e79046822f045c9f8811120ee4284acbc519090e11542b895ff09a9428600e95ef2b2e573ca75968d214157be88b94eb2231577e0b58c7e822f045c9f8d3f12571045e00e93f102220b6c21d92cb22264e5411d883510664e34aee880727424e1c20b8051051a0a8c1b195cf2bbe1464ae28116abbf076c3e79654ab9f5a3484f559780a2139677b86272bb1045e08b84e509a14fc6088907785b6085cae74e99906a216caf881b490df48ac16d924f2b9208dc92a938d2c4a4942404c63f24e107ae0289076822f045c26a83910baa21ba0edc63f259d02562738094822306b421d81db03d6599c0d681db022207ae16d93f12cb620d442d81ea8223145c16d957b10124f0442e8115022e04440da81b3051a0a4418c8177073608bc130833506c6549474c87b902ba203c2b881cf084e4ff2abdc89111761662484c5d912114dc602c9370a73b1b1c9ce4c4f8f52313a9bdc00726f5540e00e957a887f195421f53998d86550a753c6572b2d238625295028d5b1eac35641db83b6238416d801d1d4e) (q (ReplayFast.packedGroup 6 0x11a475444918402115c30d862d0c4610ec2378229043a197c332849100463a5c752801b12ce386c24a847707c608bc31e86a08eaf186c0cd819d0c4616843ab815492e318a430d819b0c5a348a248c6230c5a10ec23786650cbe0874114820108ae0f644b884912a1627842388e931d2e531c70d49e18d4218ec7498e971c36532475244918c4618b421d846f043a08a410081a10336124400880b1045e3a5c6e0805b13b707bc00493c48923115c3168623087611bc114821d12e21244238845700223a5c6e08ea500b625ce213844292e310ec30d81a1033618b41f583d904a625c4058801d092525c610089679d2e3ad4a628e1a92cb25947998e2b298a3b924b2c3e703360f841f583d9033e258c77c94131c4239b423c823b1a1628e40858b3492c7258c71d8e1d046e11d41f1496388ee53141f182351da5257e0008d54929f172c58f49438d8a0a72477c32f11db09ec0f148758d7e38e2436c1d3055a06a242cc2bb2a2920f636583a52cf10f361e68146901f3c5420647898bce0782393c6412ad5183e00f81c505ea008c2a0460d8d96181c9cc941d05764e047af46078e6a3b842b284dc8bff00540f2447f8f4a21642f681e0879b15842b384dc87931b149a396a10abe55d21dec6c52a85073e2ad85c30c5d05c61c1878082df17743d482710cea510206ac7a3279e1e82067c74d0f4101de21e85a710fa23242c0404180220102021c40908fd010603b80410c1e0f340ca81990326009c067804312a6011c7b08a9b155203543c388ef0d6103561e683c9039d010e03b8041032a066406a803b0086255a0b6c6750d5e217c3c740d580ee00ec03b811b0756063c09485f3002e01040ca819912ba3cb44ac40cf80ee033c06a83ab023617cc0c740d5832a01040c9807703325b0a067c0cf032a064c0208077033200ec4a9812912b9033e03b80410e4e079c0ca81990326005c00a80430076254c4ab895900fe0eac204950b1c52255411a80151d8101de0cb8041032a064c4ed80110756004c393812913de50cc0c786170be601dc0cc893701ae27ac0f380cf13c2005412840cf832e06540cc8937002a005c01f89e7081238a411a8ec080ef06540cb89eb13ea066449b8f6101b620e44f8828104ee19d435181a71d650106067807700820eac393860d032e0644013816d063e0e041f8814f029a05bc13e8e7501aa0a140948171050e004c01f818f2866184c2f996b501f60ef42ff81e914be29845328a670cf2102447645ff8c1a065c51a8a39147a290452184090cea23b21dec60707860ef42ff8197146228945178a2d1466132c3a08ee682e301041d5816d063e05c20b7c04107560c7c0b78171802a50920b7c0cf00820e040a781970332253c39381e7029a0eac0c8831f07860ef42ff828702de565c00a8013002209540c79433060a17cc323949082df250c49f80130022063ca1985f312a225243a0867b0f1e33d41a0416d82da033c03b804107561c9c0f38197033200540098011031e185c0a6945907ca573406d893f127a07a44a1416d80ee01041d5872703ce0e140b6801500260534a2c416d87ca5b1c11640cf80ee01041d5832302360534067801528b1033e07a8cc11d3501e625f846e80ef01041d583c3077a17fc0cb8199002a004c008818f286618542f4814d02d6555c03b83e501ae546c182894f1286254414386e90e82203c1a040778082004c1d5801102d6063c30a955702e205342f985e9025250cc00a872703ce181c1de85ff032e0664ae69463063e0c8403b894f1292250c4a8893f0e8219ec0f4878f127a24b403e88c9128e10f42c04077802e065c03b8079007e0694227816f019e28dc51c8a3d147e05b451a416f832e28c45158a2f1452289c0b6c43d08123c8a067c19703d2297c532816d14c1010639381e7032e06440cc8193008224e40b7817100ee033c06b89f9002a57344fd81e913fe558c01e81a510d905be0cc8193032e010449c803d216a064c0cb89f7033224e4013883d141200447b0416d88123a8a020c03b0f1203d40c9819912ca01044bb80e10c0e0f241e188810edd01060218199032600ec02089610f1203dc4b689690cce0fcc4b5404183321e2407b8193007625b407a813d02da05bc1918727004e080443a83a102a225c400b80150022010c02082fd060a25a44af81a51392545c3c08eab1d46386441e94f909963cfc759487583321e240c980f5027a05b419187270322009c4b381e912c6565c46b897312be20f40218968907b0f341e48875107a073a73ac3a92b29312e265857e8f131e2419181990326005c009803b028e25bc2b38f591cfd22064909421055521b670c82351d21203e67a878c8e4f1c9c1d5880f1de60f0c1de85ff032e0664326886d0f8a07fc0fe82731896053c4408943129e004c00a801104b250cc33989510e820d0c3c78cf590e224d2625c3ab032e06540cc8937110302944404a0b8026063a436c727101e065c0ca8199029a24dc39383ab1de621b410e80111103004c41c8617031d21b6779864d0e4e0eac40783cd07920f0c0cb81950322009c0fd886d029a277c10d83f10642312c4ee486d832e06540cc8277029a24da393c80f1de6065c0cc8193127221b43268eed032e203c0ca819313b60dec0c88cf52ac60c9419089f71cea27e40cb81931416) (ReplayFast.packedGroup 6 0x388416a829b1c7d276e28b851b1ecd26b66e48e2b1e76394479481310a322a1a4b8ca3d00523ddc314862303da007c30d85411ebe14140f68a3d1cfa0aec0dd9662848718f425540298052007c0f6402983da008c1ec83e70602290c3fc82010c52186c31683eb092a1504533822f04ae5364327824312e200a470a8e771cda39ec23b81ef294a3caa014c7f903da00540148f091b8e389478e84770a3613360048f1a80531fe40f68015040200a46ed89db1dfd00a600a81a10336067c16f851b1b6627ec52c89ad099a1ef40148db892e318a430d854107b20f9c18087f90342066c7828e2b1e763b947928e731e520b7c28c84cd12e1299e30d862d092a07b400a8a671c6e2a8c23b8f429547186c31684950c5215041ec83e706023c4c7408db31ee5299e314862d086e38ac520c9e112cd27ee9b08e37002a247c20684271b9925c639181ef066a2114a7693751ae923763ee87bc91ab1b1470647579a4a18869aa8d5883db235400c88dd12e21884100875703da290c7348ebd07ce0f6417e8eb9033606741f083eb13f6560c9f78edb05be2902521c9fb16a907b63ab81ed1d7225c451e820107ce066c0ce83e107d60f647bb8e4b02aa055c19a857103e2364c42284570f9252a40058df0948334d4391475791aa07b44b8862112be3bd40cd819d02aa0cd42b88a3d040206846c981f108ae20fc422935326ea111c3238471016208bc0d881c7148219a434486370eae1b2c4fd4a4187c2188c1ec87530f0239f41af497180c225c4a4a41ed91aa237451e81a1033606747928ec7003207b411780b108e2004451c8dcd1cee0f9c0ce8a411ca63ddca048f0905460024aec4a41800e28fe2138f2083db235476380191cee3ba451e81ed107e21149a981b505b63c247bb8e53147e52740308970947f31040088dcc83db08040f7820100c253b419a81ec947301840ab48d59e863bd446e861b0c5a12541ec950b11aa28e422b94a908b6377a51ccef50402257c2b88d93131f0cd47b848d58402066c0ce88d508ee3b0c692884526ea263c9be89958ae2055a4c7c4572952116c6fb49638ae2257e0cd819d02ad2356100819b033a258c4af8965033e066c46a820108ae52a40348df11bee349411a883f26c24d4c4c7496583360674563808f1545258e10081a1132a08d44b184572952116c6f84963833606744afcd351b39188646e8a3d0402186c1f381a1033a0f8431683eb07b2124c12986210452257c7748ef9282638846f98a3f04762b1c4ca806912c9257e51e82290c3618b446e84930c421fe41f583d904a608040d0819d12be258c51c8f331da638ec7038477046a290251cc96307d60f6412981a1033a28fc51c8e1d1bbe08dc520cac700d2265251cc3eb07b2094c0d0819d033e29040f78ac71472265441f806926c24d4c6f88df7131f06c4a3684210815257e30d862d0926257c7a3496392c638aca628f3292cb0fac1ec82530c3618b424983e703420f840cf8ee91df2504c7728e21147e259411d83ed002628e44ca802d1b89257e0d0819b033e3c947638e2f08f608ecacf8a39132a2cd44af8029021237340098e7691bb23744c78a67148618ec25586cb0ead299e4c788dd14ce3b4c31d84ab0d7e3b5a3f3c3e707c20fac1ec87e694cf263c51e8f7711ba0804533863b09561afc7b74a679df2396c007959e931f237430d83e70342066c31683d915520224a858a671df23b4c78b8499046a008417e8e8505b630ec4c780911661299e4fd8a66955327ec5544b558c360f8431183d906be1684a764aa991ba290c533c63b0ead290e00e8e3a91bb080446e8a4303360674010815700c200747108e1d1c4a385411b82db12be57723abc61b0336067431181570b421d5c77149fb833606744fd4a438402237451e8f77002e00746dc87f91c42387470980072b212376339861b0c5a022424c88dd14ce2aa45aa8a4306b653b2521c19b033a290c0aa4b558c7e18a43168531083e005c21c4aa991ba299c362863f0c3618b43398089093228f40cd819d07b21e8c54d8531083e1c7400b8155052650e40d44a9b8c36066c0ce86230b42055a533c9f111ba298631f8a5f8d823b8a46ec62d0ce60fac01086b711b9290e30d862306b6168246ec3d90c3619cc3d28a410c5a022424c83eb04a628f431483e70336067c18288dd14722cd46348c3b02123a2c73486ed0f0a0b746328e8f1cde3c7c3994a4187ce0f841f583d9148123761f383d9060a06840cd847911ba3d44a258c44948308e411d9412947f11d423c8e2a947b05e41f583e1295208b2515c61b03360674311815702aa0d742d04a2588f6103a0bcc179042e3aba504c2a32a9d27fe316862316ed27e636092b28837186c316841b0c72126a4f5c2cb2a9d197e018894a82f31244311862d08de197c33389eb02f23dba4b3c1a10336259a0bcc3eb07c208b4314819b033a188c0bc81a91cfa0b2c4fc84fd13f7275c4f849f993e218a41f38de70d761b7c39a86fd199927c60cd819d07c20f64a5741798c520f9c31183eb03c6068c0de94ef2a9e0fbc39a817893d71244100801513d627c40088ecf1dea567c71b49f1801e00346f149eb87d60f841168f6f033a52d24f0cdd3084e3cba4dcc009001e36f2248c2290921259e5aa89671322025c4b449678342066c4dc44918922)))) (q (q (ReplayFast.packedGroup 6 0xf9c01881e312f100d63068441033e18a430d819b045a0b54a558e37006a103c23d881f1ed500d630682d5033e18a430d819b29561b14150833507d60f6400f825103da1ba403081a111224f0404c80b5006a3bd411a81b1006224fa04cc88b26be211c6f9403591164fcc44387db00ca041c00280b5006a00dc18c81af0132026c2ef839702fe31dc172422d8c1a007c2208061045a0bdc362802100260a8419a841b1c3a388440f8e3b046e4d8a40fc6510eb318e49eb441b8c5218b421b83eb07b209443628a410836112c31b422d83da0fac1ec860d003e0944030857107c2207c1168f77113e38cc6ef87591c25227e220889f0c9605e4228489f833e18a430d819b2956007c2b8847100260084095889f12a6334411a93b51ddd254e0d089611dc9227e76593b51d85207e0cf86290c36066ca5583eb07b2007c12884410342067440f8e1d1be2227c22480130256370c05a895d131a01b44e3489f803e06840cd80130256370c4b880b5113e272a40fc19f0c52186c0cd881f295525260d0819b033a254c6c1894917aa019c5624949811e024c5ad481f87d60f64306801f04a211040d0819b033a0084009812b103e38846f98dc512e202d444f895d131a272c0368449138d207e0d089491c56377c6dc8971103e26340f489b52696386a40fc19f133228bc016802b103d26660ce81e900ce386c9a58af292e306840ce8acb1332019c5ed49498342066c0ce823515962cdc4cc8bdb0122019c6688df68883183430d819b033a188c220890f0b411d66005949288833d0c01080290c1a007c030857107ce06840cd83e10c5a0fac1ec819f0eb23b94a0980192a920944710847713b611044b888990a0e4d849a9812d08160b5400981b31b8a00bc018894893b706840ce845712a6021c6f9475980321d624aac2d5066a52823acc60d00520fac1ec801f04a238dc0cd862d0042552400f857103420674311819f02aa0cd43ac812d00fe004c16a89b908ee1a7411a8dc31be211bc4aa49b99d861886310884692c337dc6e48235016a26623acc021033a18b428393711d86211c422937526fa004c22b89531aa237da306c3b70923167c4f843b78c4618b40f6846f0052066c0ce815514861d4c3ac866e83db06840ce87d909220202071cab913be03a455f40658026007c032802113c1019600c802100ca3b0c1db8dc901c607b431483e70c5a0fac21b81e328d107b603281ed0042132414383e707b204ac17f86c31e821382071c02100ca18a4316843701c50ede03281ed0336067c16a82dd12c204b2071c19d0c5a0fac0718c7f09223542071c61b0c5a12547158f250c4637dc237845b0c1901961f3802100260fac00f81e30032276c4f0895f00c2066c0cf80650a0e04b416a80e31a060a8c0d48eae81c7038c42a828d0546553c4dc40e3a6c2102c0048dcd08ee36e2032c62d0c5207b4010842f0026276c30d8019092a007c1f383eb03c627844af80610342066c0ce819f133627ec29a8bb1137a35045388af916ae09b403280e3076d27ee00f81ed0026257c14383e7033606741ec819f05fe04b426b80ff1371276e0f689b78b36257a4d6c1a1033a388c57a89b700ce30224cac6830f451d661f083d90eb20d7a4b8c477123e4db422041ed83da3dba4b3c475088507b614386290c36066c0cf897103da101c314861b03360674316801f0032004c0ab89950b3e125421b8da312cd26560cd819d02ae004c00c801f03da0a1c30d862313e2168432c8629080e18b421b86b90c6e53ac20d896793c2259a4c4c9891b71259e1f583d904b2259c71b498988f6375a4b8c995295507b64d68971033606740cf80211ca207b409680130a0e372400381570ae20184a4941ed83da26b40108e5113120a1c16a899505f63b0c0cd819d0032004c7158dc91472001c3e48835272a5964799499587ce0f644ed41ed935a00847288971050e0f9c1ec8f25132a07b44edc01f05fd07b64b88021135a3944792899505aa0bec0f68ec2932b066c0ce819f025a004c28380191b9238ac0038059132a524a0f6c0211e4a26b472889890032004c7158dc900b2001c3e48835272a3ccc9fb81ec935b00844c489eb1d4926260108f369303389c147497180423ca24b2c6290c4613ec7b24961804214d479d41ed83da53a24acc5312a9525560d0819b12a602d46c149538342066c4ac896512a601b44b080971301254e0d0819b033a255404b895292cb066c0ce806b012201a454e495992b201a44b24959834206744c4806d12b1183e6da84271bed18360d0819b136e2d4c0488d3883db1b144d6402992e207b40148641147a18a430d83e71b46290c54d86c505ea18349eb95430e321c540d186930c1d25c61f583d90c3618b44b8849313b6095c0f680150c5210dc5208e3713b7006c0f649ad8d861b045aa4971804607b2014c1ed003600a23fcc19b033e13345298a01021e29c2266c4cd19b2042c5a344cd821a04245ab402983da008c014429b88f208e46db402983da00a400f8a3d1eee1fe44b8829b1efa385473b8e491ce639ec23b8007294a3c6a14dca3d00523ddc0f6801f12e218a430d85410c5a125400a819d135a276c14d8dcd1b72373c6de8477150e2c2c07393b28537276c7bb87f90536394c709847709990a6e4ed87f9026231044228a871a0a) (q (ReplayFast.packedGroup 6 0x186e0148f8684df00a4137404580520112307c02918e118360148bcc89b300a448e4497805223ea248c02929050fc6014862e87d700a41f842f785ee51da1f3c7a9073203121ecc07b281d0bf602c84771e4107b632093d683831924a0341a18f96228423b8446833f0dac286419d846e24e20cdc63f0e2505e62988edc82670cf449c406188ee526201ac6c709b100a631481ed00520f9c31f8735033e18cc1ec80350c860c1414e819b033a243c1f5813302f218ec3168f4510a21adc3078f5310b23aba014c19b033a00a40ab8061136e1d4c7ad965b1e5d067e3078029026605e424881fb03421f640cf41a183da0fac1ec801d11e1067e09981790052183c24881fb03da26dc3a980350c52186c0d0862d033e14ec21782fd038206e43fc804f13c10bf624b862d0c5210bc01a861b005226dc29d8491033606740ab86230ea604cc0bc860f03f601842b8815503da0f9c0d083eb07b2067c17e82590ff21a244f08e030cd6013c006860d03ba1f2c9e888bb048a395a24bc62d0c5210bc01a861b005226dc29d875307ce0f64008801b13c20bf43fc41ed83da183cb228f6e83db07b44af86231e26066c0ce80290c1e055419a895f0ae226dc3a994ad113e259424b800d0f9e383244fc95f0ae201844a98e568c47066c0ce802902aa0cd424889b7113d183e3258028892f066c0ce8155066a055c030857112c10ede6d687ff01d900a609981a1033a18b4311846f00fe27fc01441338266574c1db44379b360a821dbc133086e066c0ce890f076e055a218c3351271106e10b964c826704cc20d8f7b1de90f8628c949283231b14a74413383ce263c20d83e1092e00a430781331c5e18a4316801d00223c94218895d1b9904ce0f38029001a014c22d8f07026625244b1413388b6003402981a1033611c4099895f016215c411793c70fcd04ce02989391b561d4c0d0819b0322067c10182051c363ddc709897100ce251c099896a92e31d4c0cd8191033a067c55089e902670e6c2ef8181026635da4b1c1a1033a270c60b806715fd2526029847112c5183e24b81e700520f840068053131e183c117894908e23d0c22d8963a706378246ac0531271125e1f0800d00a6263c24b89388eb3192c31b4497892e192c228449787c2003420d847111aa121c24b82350eb2263c1f08053001a121cb1e86290c5a005421889e113591d663a986511d863dd4448882f0eb23b6a24bc4971c6d257621389ac91ab125c30d862d0936235411c82370046387246ace3b046a008c769449787c20034029898f0c5206840cd862d003a183c11780b108e2123c00d80110862125c11b8dd7147e3cca24bc0531d86370c21389ad0816080424b460f80a6003449c43e1931e106c0cd819d11aa0f840f68ddf0c1e257451c893892bb06840cd822f0162123c00d8e07046e37c2307c01d1bee079c0d0819b1bf252544af8571127208bc05884710022111c30793c292734f140f948d58342067400780811bc63ddc6f643e19eea263c20d889107c252a43a980570f9221140f982391c0e19442288471090e37dc49c882f11a924e602b87c9108a07cc11c8e070ca2211c6f8863d0c6d0f8645081e7131e106c1f381a1033a0f841f583d90052021c7078df91bde1d4c02b8f771bc61f2442281f3108e08e46f88e07002a18f46da81311272111c2bd8dfd0d9612aa49cc1a10336067c04b80931271237632393fa8fcf116c9be441b8336067469a89f10ea61f9c4af8061083626dc78488dd12ba3b1cb0c800d03da37e24aec061002a3734b0d885b14120a3a46ec7531e12394c00796191d8e1f2442d8ed91ea23d2c3209620883727c44af80610ae223744ae841b12a6393a4aeca2b12ba52a44b289eb12c200346f64961833a067c3e587c91176216c269946b051d25763a994ad07f619641f383e107d60f644a98e4b1cc619043e78e5e92a7003cb1c48dd93e228ac4af9481113f1d4c786865900c2380400696191d961f2442d8ed91ece19043e78f628fcf066c0ce8a390fce227c00781ed1bc637b44f58e08913f27c43f3889f11ba51c46fa48dd8342067410e8086913f27c4a5487531bea0b6c16f8df11c1a1904b108e088fcf003422d89632709127624e87c08ea700d43f344918336067424881568c1b0f8431187530f0114de0728a6e888318fcb104437833606744eb843706ba53b221bc59f1455019646e8036806b01947bd803480cb0194789441b92ca27ac74f422d8f8e06c204cc7710dc100d64af80190882166c306801f0336067c01a8507025a0bdc01080991d963b6c28a8ec28133067c0cd860d006a141c010812d05ee0b5404c81ed083608b477f85151dc9106e72185151c5508b60cf819b0a0e004c010812d05ee0b5400f819d046a055419a89b90a2a06d46ed8e0d106a0014ad340999dde38cc6ac883126be066c0ce8d3302a900d6306801f08820184314861b0336067c11682d5025a52ac009853703da00d46f88dc3000a3adc7618e37103e289476940358c1a11040cf86290c36066c11682d52956004c09685371c6e1b141508335006a37146e48099081e207c4c4409991164d7c4234035803e067c314861b033608b416a94ab002604b429b83eb07b209440f68e37034218b401a8ee51bee08d405a8099086e264204cc1a107d60f64128819f127e) (ReplayFast.packedGroup 6 0x260c03484ad009a0414510905f1bca154c3a0887d17e615dc2bc87a320b2415c3288618809b0134136c10302950136013804d019a09b45bd482581c22c940a58f39004e01245bd898300d212b413680cc8c03059c1b9806901c22c944c1804902950c6e2b1856b164905861c38383016e011c5f3837d17c20e441c48ab907be168c30085b10b562fa45f685e50ff20fc45f585670ac628845f1810b063a05fc41382071486009c01689830146037205bc38706fa0e0c5f0839107122ae41e98617016e16d42d58be517da130425f84b513062fbc5f38091030220a45768cd30ce619d45f9874b0f4502de24f838706fa0e0c1c48ab90f5a06541ee836102c202dc41294dd27c221ec1b985550a9615640708be317d6288425e87f115522f9205bc49f0c3e2f841c887ad032a060405b93e110fa15542a58be317d613642628be70122260a05bcbe10722060424f87ad06c2059c1b9805101c2002c46b800314421f843b080b71306361c26283f517c505863d6819506c22fa42a8887d0c224f840be837301c2235c5924047870e0df41c18be107220e2455c87ad032a0d841ef816117d60c6c023881727c250f4a6e88c703020224048898301ba009c44b8be90aa221e443e8a21094601245f14897870e0df41c18be107221fe40e78bed0bda2fcc449c7410f1e11e42c0431b87060e1c0b08beb07122ae42d888930ab62fa2023c383070e05845f5837d17c20e441c48ab90f5a06541ee836106e6038418d8be9164a15443f888d7020e011c45e898286370e0c1c3816117d60df45f0839107122ae43d683dd06c2170c3fc855b039e2fb42f68bf30636156451087f1020e14bc59a431b870e0df41c18be10e820e441c48ab9032a0d841ef8b2913721e3c5f28675015105861c3837d07062f841c8838915721eb40ca83dd06c20f7c2a5816129ba225c43d84a509420c6a59bc66117c9225e1ef836107ba0e0c1c3838915720df45f0839102c2209c462854b07a616c42d58be917da224c30a85670ac628845f1810b0812148c37486eb17e61d2c3d04893870e0e0c1c48ab90b562fb42d18b3707e105862a587ad032a06040bf80890122041c08589831442036c06e805d004e01245f184a3081210b4449889727c223440b085b101c23aec5f44b29832a24b449993e1105623640b38181094e01740448b28966f0e1c1be838317c20e441c48ab906c20f7c2f185e717d62fcc3758b3727ce24b449993e1105606040bf80890122041c087810b13062f7c51080db2aae01740708160966f0e1c1c183df0ce619d435b8bee966b523c07084fc8e671b5c3994aa9820e0e1c1be838317c20e440bf882527c205f4a6e8625093e187c1c48ab9032a0d842da948f02ce03840348983098e131425d8bef17c62f9c3d7949f10f62fac2aa855717e2288436b8aa90a6a13fa023c361104a4f840b3805d02fa53741c3838301d6138c59280e107ba0f7c0238147029601245f1854f166a18443d78bef00323d8259ac387070612a4257831b97ca02a63308bee808f18942b6856b0ac2037c5f88be317d6011c3d68b7b293e0c6c5f38699015209845e848d797c20e440c983dd06c20f7c0bf8181020e02240a381451c2e1fc431285450ad62fc45f58be30f5a043c5ef88d71306011c06d8b7b00ba0c6c0b3881b0fae2084a2683d1293e1c941308be70dd21bac5e893cd17e5235e3d68be10722064c1b0808f09622f4443e93e102ce02dc377831b11ae2dea598c4a910fa4f840b3805d00d22ca606d8982964b2c4451080e717d12c4607580e514592c165928b11160216945824b118b4e16b45884b258b6216d42d58d5c821304241878138917b064c253809111792bfe26585cf297d22f62ef88bc95eb0cc42b69402958f0e940c74ac58b8212f41f843d989820f62554c56d06621cca551c6f10f1927de4fb8aa31436043c5094aa38212042c5d249f7965227dc0868b248087175c0214a9d832e156446c4a9b8ff216e426b84bf08a21682543c409021a148a4c7c5db021e523a37fc6ff1dc1033e1d380ce896712cc4c749c7862a271a533c8950859290e08581389483517451ecc13041928e639b81df03c609ec9e84a2b86ee0e8c1f54a258cb2568c3db859f06ba3d72504c475046e1a72500c009001a3e424ffc3df07a607f40fb865304b11d1ea6a8ed8873f1d1c0f98783045e241a19fc7a90a9a065c1cf810b067d27ee2cb876293e34e4480649eba396474428a91cc93c3039c3e849db978616b45dd43398672178419e817f2be61e324e5d16f24cd271e074813a93870f443eb8372917f173c2658547117e22e24dcc5d1094201da4dbc3350ec526d62a6887c935b0994a3c4999862a1f424c7c271019526361ef83e505a12626194814492f31674a4d96bf139125c676a853505ee054c0f0496b82ae0dec1af496580b6014c84649638cae194c3d1496190aa22cc676495f88f25a7c223495d884e56ca4a9c57109b525269df81b0805300a4af8423f805208fa0e7c029039d24760149596921f00a498848fb80523c0a478c02927e1227e0148ea690b300a4b5247f9805242da3ecc0292cc91d4e01495808d2f00a4b0945898052162221fc029087d119e0148466845700a4115462f805237a210fc029043d18b601494288c5300a434b462380524da2267c029099d))) (q (ReplayFast.packedGroup 6 0x2882060c387070600fc5f1804707e2171c2e1809181222f9205cc38906fa056a024c03f009202e205fc11d0fe102e61c3838317d22f8c330808587e62f92024c387070600fc5f1808517e6011c05c868b17ce128c342868300922fc42aa804d07122ae40ca83d30b86073c1f88beb0ace28842eb877711721e8431b88c50dd21c245438bde81730f4c3bb87a2810b0e1c1c18b37008e0e1c1c1803f17c602142ec8beb039e02461f98be8810f04a40538983005a21e2042c387070600fc5f184a9008e1dfc1f8837d17c20e4c0248bf10aaa01341c48ab9032a0d84308887b104250f4042867327ca1bac5f581cf0ac22c941b9408587be1ada03bc4a9032a1d044dc85d316622f9c3088089104205f40438167165601a4053898280bf174c6904049809a0e1c1c1803f17c60e2455c819507ba0f7c35b80490efa19845f987371bba1cc45f285450aca157c5108b2529d21bec2548beb17be1764187810d10d101361c183870f5e1ea43d68bef17e62fc4024c3df07ba1adc32386850efa18dc37b8730808f0e1c1c1803f17c60e2455c837d17c20d841ef804717ca013402487a917e617d42f38158809b18541c3838307ba153c2aa8be917e2012e36b8736809312a42e6819516621844044817d010e2cac2f485f50be62fb45f98be70e8201da023c383070e0df45f083891572173401f8be3032a0d8422b8047130601245958391009624d4026805f0c2212bc054405f87060e1c3d780a8809b18542e6838706fa0e0c5f083dd0a9e15542a48be917e22fac39985e30bda1ba45f68bf30e821e32025c36107be20840be8167010e017404480da809317340ca85e90bea17cc2f78bed17e62f9c5f587410f520e4c251949f0a922364438882112660d041a1837302ce2a8c029828d1b0e1f84429404787060e1c1be8be107122ae42e6803f17c606541ee83610962011c0248a210aae012c59585f50be617bc5f98be717d61ea42048a671171012e30a85cd0c260e44025809117ce12442f58bf317d61ea408580c68097060441494dd29ca21ec1e780ca80930d841c4838707062ae41be8be1007e2f8c024837301c20f7402384b10b9a06540268b2b11ae012c042404d8c2a17342f485f50bde3a6c5f68bf317d62f7c3a087a9072615245018aa2809712c430a85cd0c26065404888d717ce537424885eb17e62fac3d4854910f501262588be1157218542e68613032a205c410804b287a231c0608b2b01222f9c24885eb17e62fac3d485490c21011e5f08ab90c2a1734013802d1442500c0a5810701c20dcc40b804b287a537446380c116560e440bf403f87120e1c1c18ab906fa0f741b0804d007e260c02483f104660dcc0708047004e052c592877d2ab9011e1b08383070e0df45f0838915720654026803f130601241f8823306e6059c02f806917ca02e42e6804717e617d459583910302021605f8828808f0d841c1838706fa2f841c48ab9032a013401f898300920fc4119837302ce017c0348be5017217343d480850bd217943118b2b17ce2faca428047094e53745f8887b0a8e15345f4823d94421b5c6ee408586c20e0c1c3837d17c20e2455c8195009a00fc4c1804907e208cc1b9816700be01a45f280b900ba17345f68741010a08f45f585ef02b102161c38383119a1fec04240b9801601741f885cd017209b459585e90bea17bc5f68bf317d60e4c3a0823d119a22b4438893306822a8c681426d87e217341c8809117ce136424885e517d62fcc5f687a90e8208f446688c7115a05f443d893302fe143c3c6423d8afe1604265843b0f762fa2119cbe107e2173440b943d29ba231c02580c116560e44048817f17ce136424885e517d62fcc5f687410f1a14642bf40c18b9a17a42fa85f317da2fcc5f383931125012e40b88c729ba50f44108be1157217340ca826d17d6021c59585e90bea17cc5f68bf317ce1ea41c987410f1a129c2bf850b0c2101261c18387007e260c1c48ab906c20f4c30a85450ad215742b5831b17e22fac510831d0096022402487f5027601a44088be5017f5394042c4b30151012e1b9881b040e04dc4588107031e2caa024c383070e15ac510856917e20c743d6855d17d60e2455c831b0a8a06541be8be107ba0d841ef8089009202fc060837310361f5c9f0820707a221f4458838f0bae2cac5e880af17cd01262b58a2100562dec013856917e20c742ae8beb063615140b4881710362074119820729ca04dc1dd810d17de2f7ca1f81e327262f440d68673071e098c11e403f87120e1c1c18ab9032a0df45f0836107be0124510803f0a8a15a42ae831b17e22fac3d6831d0096009c06f80dd00ba05a440d87d71042081c4588b2b014a029c5e88be7135a175c5f7861109422cda025c31d0fa100fe1c1838700922884026838915720df41b083df07e200fc41b80df0112009c0258b7b063215dc0708085164915de55c87d106e6153440b8beb29ba09b2042c04d0efa141201fc03f010909b62e68be10bde2cac043c391030102161c38389282a0212024c3dd07be0124a02801901b901361c4838707062ae41be83dd06c20f7c1e986130c3a171c3bc85c30b7a2f94300881b103a4f8410394e5009a021c024826c810f2ae45f48a21010e021406f4087804e012c4678b7a809b2ae45f2882517c22fb45f48195010e) (q (ReplayFast.packedGroup 6 0x1245f6804b02ca038401f8047096a2f9c2e884c1130616ac3d78625093e187c0ca83dd06c21b5c39986ff09fe1ba437c8bf30a6a0e4c33a83cd02de51cc09a8a2080970e1c1c1804917da00fc02384b517ce174425e8be307122ae42d587af0c4a127c0ca837d17c20f7440b93e1287a21f42aa8bf10e661bfc37494f317e5011e1c3838307122ae40248bed0b5600fc24f836107a62f9402385cf0ba217545f58be7165612ec25b898317c601a41388167133a207404494e510c203340168a20808f0e1c1c18be506fa2f841c48ab900922fb42d587af007e189424f819507ba0d840238bf1016e2cac03b804b130601a4043816728a22faa025c3d307ba0e0c1c3837d17c20e2455c803f093e185c31287af00922fb405b8b2b00ee012c5f985ab0c3e065426284bb17c62f9c2aa843d11b221ec4dc88f5118e1ce4470857d0f461e845e884c90c721a4c68684fe810f1ebc0ca806902ce26749f0808910fa3d542ac8a2080ef16ac0ca80e102ca4f8443e85550ab22f8ca6d8a2080970e1c1be838317c20e2455c804917da16ac01f86250c3e0f741c987410ba6012c5f886d70e661ba43c6892d27c223240b2857f01c2013626484fe8097174c1c3837d07062f843a0839307122ae42d587af007e127c0ca83dd06c20f4c05b8b2b00960384026893311b22a742a58a21017e2faa026c78d0f1e1bac37686750cee2fac5ef8be717a202bc094404b8ba61d041c985ab093e06540b28077102e4f843c693ed10fa1ba437683410ab22f7c1438a2102360c02024c03f0c4a187c1c4838707062ae41be8be1008e2fc402487390ee61d2c5f98393009a2f942da804b082a2faa03bc5b5093e0654496893327c223644418555130613145f1404d893e130425a898317ce09c42ee816c80930e1c1c1804717e200fc30b849f0c3e0f4c02484c1097a12d44c18be317ce09c42aa84610d62168447584c909ae230c5f584090bae147437486eb0f422fca024c3870706011c5f8803f0c4a185c30f838915720f741e98be50b6a0124369804d09ae168403b8bf3010e17e42aa8559016e2f8c51094db1655021e21d84d707120e1c1c18ab917ca16d43d7803f0c4a185c24f8195010e14e4203848117ce177433a8d52810f0e1c1be838317c20e4c1c48ab917ca16d43d7803f093e0654374808708962f9c2ee9474810f0e1c1c1965906fa2f841c98f89008e2fc401f849f07122ae40ca836107be0f4c68694ef0e22094c5ef8bd1062219dc13293de80ef1e8cb2c87a0809b0e1c1c18bf10f5e00fc3128617093e0e2455c819506fa2f841b083d317d6152c0258bf30f4603543d094eb0d221a4c5f38bd10bae0e3c13280b70c221d84595882114420ee474d404b8a961ebc01f849f07120e1c1c18ab9032a032a024c389070e0e0c55c8be50b6a011c5f887af0d5200fc30b849f0c3e06541be8be107be0f4c02487a117e60e4c336864d0c8e192c2d084d717d6152c37585d9016e51cc59586750cee2f9c5e880af04ad0126354953b0c2e187c31886350c8e192c3d185a109ae1c4a023c03f0c4a0f74025403f87060e1c1c48ab907ba00fc2d88be9008e2fc42b2804a808f0e1c1be8383008e2fcc1c48ab9007e16ac5f685b117d21fe42da8be50c0a17dc2d1836107be0f4c0b08b2b0bd20fc42b18567144202a418e8be317d61bac5f083932a2651f4481827104ca50f44c18bd127ca0294339867504b2095c5f3802326dd011e1c3838307122ae401f85ab17da16d45f285b117d221642b185650ace2f8c5f88a2101520c741e9838707060e2455c85ab17da179c3a587a30f421ba433986030686544a01fc0c1070e0e0c03b8bf3008e0e241be83d3007e056c3a587a30f421bf437b84aa807f0e1c1c1808717d2151403b8bf3007e2f8c0248bef095e011c0268389157206541e98bf101722364308887b121a23d441088c7018e2fac11987a30f4219cc37486af078e1c92119c38707061ce43a58c4b17d9031e1c4838707062ae41be8be106c20f4c2b08a21164a0594063874b17d902e61c3838300922fbc5f8808700ee2fcc023838915720df41b083d301722fac2b08a21164a031c3a5815a818f1e84374823281730e1c1c18bf107122ae40ca836107a6173c2eb85db17da2f9c595874b1ae61e8c31c86910d362f44132947f2bea2f7a043c387070601dc5f9803f17c601245f784af008e0f4c0e785650172159c5f58bf10e9628843d187a10ce61ba443f87b504ca175c5e8869b17cd01de1c38383008e01dc1f880870aca031c5f84087808e01dc1f88387070600fc5f1804917de12bc026838915720d8418d808717e10d0e41186aa863715140ca855f0ada2fac59285d904db18440bec82106e501de0268387070600fc5f1838915720df45f0836107be171c2e185bd17ca2fa45f6854f00ed021e1c38383007e2f8c2aa8047009a0e2455c837d17c20d841ef808707e2171c2de8be500ee2fb2043c3870706031c5f4837d17c20e4c01f8be30aaa01245f784af009a0e2455c819506c20f7c0658beb0ac22884592817d0bba17845f38b2b010e2f7c3768233a9fa24140c0d3e106e505f618e819511721d84479820704e2017409d8983004e037a065c5d90dd623644868720818f0e1c1c1803f17c601245f784af008e170c0e783f117d6159c2ec86eb0f6a) (ReplayFast.packedGroup 6 0x304233ac7a90cea28bc6128b83183630ac5f58197006216b425485d329c6271a33ac675183230745fb8c0317ca19de26586f105124b9a33ac5d90f5212a41f98bf9145a309c1cc86f1032e169ca3945f7964a17da311c6170c4a14ea226c6550899182635d86492d21181623d958c8c07192c48a46018c9609b22fec2cb27a20a4447786e28bf308a423594308bef1b8c72280e28bab18cc37145d187aa0f74157835e8b8f17bc56345bd8b820fc22d5c51509a1160615e947a8aff0ae4a2b4579853a15e414f457d857a555414e8579866a0b5431045778af61bca2b5c2b9053e133c14e455d8ae24dc22a5c54b0ab300247f2455587420eac0aa455194560ebc0aa454b8012408c29c851f19de0b2c00f816b2811150e0b580fc8a730034ad84527898219b21bcc64706f1147e00780091f8d0de66a1846904524f7424784350cd90d1e007800d00123e32129c30503a20faa0dcc3d705da078a0dbc1b9036e0ec4436824107d60de451581aa83730d1c12981b9034d094e1a383b12c5221b412987a32c0e1e7c30a95932c9a1cda129c1b70762094c1a3851e836f0ec443681b72c520d1c14f82b307d6147e13a81a6836f0ec4436824107d60acc28f81b70531147e436824107d60acc0d44347876221b43164253868e0d641f5886d04a5147631294448a1f01649b344158d921052174c2e9055e0a62285c6c312b10d061b182891d6221ac1a044ff84ce0dac1e844d98c4a187423744c3861e043409b44b78746186a259c19713690936256824c894f03941b68ec912460dca24cc5e5096a0fc2225c805270e5a2a216c3fd0885058631c8160882f015cb0a441586b20a5614f8295054110461f496350d1e350a1e7c82f11fa3b621e6c6c309be13742c1852707e10f2e2f785f3169d0dee0ae815706f61722128c27504a20f540f143c7846e3de21ddc47908b6526214ac31f2a4a3e249ea804485270a4c14a8e0a806f00dc0d843b9918a24ba1c8c6550d7650621c7d57702010e1e0ab8ac702b50d9e0b5892b003a2b1c0ab434386ba4eea18ec4712b450c6e0698080862313d47934301aae203fa173c56101fd00de049803684e305acabc426d83c2243ca8b4265905e146c44684172b89095e14f89e5008908f6364949b113e140a119c6090c0652220dfc92302d1060e2ec8aa282df0df43b4416d85060c841f5410b86ce042ca47416581ce16c4702837282c31e4c327869e824b0494623414b861a06bc17341478946010a09ac7a906c61d0472641298bc2025c33d8182823b1294454411b86a21d941d682a081ab16dc1ba8166819b00b418785570271032e2f28498818f0ec43d040c185ba340a05fc3a107d502e61d0861a816f179c2d040af8962155c016831501ca34da054c06901ca3e32043cf3d07960f3c2a1813a810b003402a952c80ef0cbc1f5404d9bc2016c9c1404b8d7a13d426e40498bba128c46c4047832a16dc20888ca807f0e1c1c1803f008e2fa40248983098a13040264049808e00fc1c1838707122ae41be8be107ba0d8402580490bfa01dc5f184bd096e130c5f28be717de01a42ee85d70ba209c45f98beb17da1d2c37f8e8917e22f7c188838d11c901de1b083dd07120e0c1c3837d17c200fc023804b00922ae45f485b100ee0dcc40d944d010e2f9c25a8084810f00fc30b8383070e0f741e985dd0bae17442ef8bf317d62fb4595874b0dfe04a43d08bf117be1ba4188951280ef0f4c1b083dd07120e0c1c3837d17c200fc023804b009217f430b849f15720654044807717ce17742eb85d117e62fac5f6874b0dfe3a243d18bf117be19cc188838d010e2fbc25f868d17ca2f44034826311c9021e13893de80ef12d425c8be517de01a4469888280932ae40248be90b62127c0ca808700ee2fa2043cbef0f5e09b2025cab917d2012c5f78077898612fc026c08517c5012e59283dd0c4a03840a58027028e041c1b08be100922fa42d8849f032a1ebc025806917ca12f425a8be317ce013443d94dd1186235c595811d17d61024273851e809b175c2ef8beb023a2caa025c27117d216c424f80cd037e1fca024cbe90b6218942fc854f0aa2151c5f18bf117d612f425b84c30dfe2f945f38bef17e60e4c33a8601102e50f4a7a93e4808f00fc1c38383008e2fbc2618be3009215542ab823d17e101261c4838707062ae401f804717de12fc5f285b509722f9c263898309862f8c30b849f032a0d841e9804901c2220c40e882129ca012c308949f0bba17445f58bf317da1d2c4ca8a9a80970e241c38383157200fc0238bef097e2f94263898300d2130c5f1849f0f5a0f3c5f880cd0dae54240178b7a80930d841c1838707122ae401f849f008e2fbc2638983097e2f9403485b50c4a130c5f1804909722f9c30f81952ab613f436b8bf10f5a1844a4f85d117d6135c5f640499042059a023c03f0c4a127c1c4838707062ae40ca837d17c20f743d7804917da16ac02384c1097a12d44c18be317ce17440258beb293e152420488211172059444a80e1085a009c016814b1441012e1c3838300922fb401f8047096a2f9c2e884bd17c613044c1837d17c20e2455c85ab0f5e189430b849f0c3e06541e9804b02ca038403b8bf10aaa236443d88f5118e334c339867517e61e8c39c8773009a15fa03bc38706fa0e0c5f083891572)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15942b4810503020cc401f816502d203ac07489ee82d346440b482891a260fcc68d416999ca0fcc66c41659cba0b94075816507e616c40b48c1514ee337c03681bf098505a62d885d902de2fd4662806d072651540b4416f8b62082c496892f27c2081c0b483c100da289a0b2c0eb0a9a0594535816f19a915365418ceb1a3a0c54261810d071a0a24a60880a82cb16c407587a90bb205945fb8a55198e0c541c9826927ca51cc08589a9125a128c5a493e119c2029c0b4805d1ec105962d880eb02ca082a172c2e507e62c244f48ae501d205ba172cafd15c62bbc17289e682cf1ea42ec947307260e64570403f9cba0e241be8361007e168c0b3854d195a0fcc65045a3994e0d061f98c9a866304143398331077232c2198c67306622b9c5878b1513da2bc4172c30b04160e640868289125e219417243318ce60d042e180e50b460cc22e1c19514de2a3c53d8a6309521ea42ec85b5072651ca2d1c67301ca168c6b0816f19c5168e07283150b6a01b40b487f51036009c10381e31d92130c458801b020e063c5a64341951233dc69480e50512463a0c0c389020a06940c089cb19622c3c1a08a8883030e24082837d06c2060401f83b91cba168c0b3cadf15aa2b4c3d485d90cee059a2d1c54d195a2e6c5288c8b194201b418680310fa515362d885d90cee4f94496892f27c2081c29080e7078205a40368c848a43292c289c3f314910f0607384c2877329346528ad7190e32dc64c81970b6a0e6409bc7a90bb204da0c0c1050302272c5738b15156627b4578820b07321ea40cb943d157e099cb124181820a06044e583b917722f1c50c8baf0b6a01b43d485d901ca5a1a1dcc19504ce0d04547890914ad0d06072916a830306540828b250302272c1984181944628cc5148a2d144e1ea42ec839902cf16b409bc4a928e5038e17186b70ce6198c6ee95110dd21e04a8685a30c3a170c2e58ed10e6e04140d28309026e038c4ef8a2f145a28c4592834081c7038c6168ac117d630ac5fd839906da2c942e993e502cb060449640e38a9a038c5f98ab917be082c592816681c704140b28abf1586038c1a041658a9a0db4592916902ca0cc65fc816f185108ceb00820a82cb05942658bfc82df082c0b3d601098504de33086632a1a1e042d1861d0b86172c198830907aa069408286130dd2059c09b8b9b155e2e5c5c78b951b7628443d4837100da17642a3810d0ce904de09b8ab7156a2acc32d89dc826f0dac339806d02de03ac0b48817103650f410383f3026e284c50d8a1d04170e6428941378aa604dc08389f7031e00742178bb109862e7a0b7c195178a2e8c5e18bc71432174c1cc810d0a9a1ea4072823328e5059e33086632a1a1e042d185c30b960cc418481a5020a19cc13383c10f52059c1b5816f032a01b4106884f18261f5ca2e8169073203ac0728a5682df0dac133867313962b9c4f68691161d059e374816715b62b6456b89e3159e174c2a384cb073204349f283b90a41059e0ca837100da059c3d4830907aa20743eb884d07a2082c33b81e702dd0f0608283c1197e32dc65e8adf14a2322c2a384cb0b9e0dc403680e7021a395433ac23311e50f0613383c1163a2c5458d89f50cb7132c074916887830dac036820d109e1f5c0b480eb01ca2a3a198c1a5020a0cc46b28b09195a35a41e08d6086630c240d28673066204145f28abd18323074588834118350cc608283310cb62b5458189e915ca0dac348465b832a0dc432d8ca7190a329452583e70a8e039c10384c28cb70dc40ca87a90cb633946ad839901d6270a32dc1951212339c67183c181d60d06265916886630f041338bbb17422ee45588a1702cb04342a3816485c70f7c1f2950e85530a24171413580ce236a02fc05f0e621b3ca6b405f87ca0f74184833106560cbc19286b70cb6198433186730c6e0694367957f0e5e18742a2855f0aca1e043a887390e921b1c364874f0cea017c09a82a9194232b41f98cb685530d041548cdf19d60fcc67d4341977e2f1c1f98bb48553099c1548d2d1a2e0fcc68e42a985120e347508340826b065c52e8a5114d20a2474e405f8552017c09a86930d361bc47bf469b832e295c52d84cb1d551a4e1b585d90d26099c484869b198e0fcc664469b8f520e4c59c96248d271ea4349878f126624d4286825f0d361aae35585a70b5a2f12355cbbd0b4a2ee234dc7a911b201242548bb70d1e2e22349c39307322e7209ac5d90f5219dc3c789330d2604d45cc8b930b4e12a446c4693832e1a3652583f3149904d613385d90cee1e3c49a87a90a1a0d945238031026919de1c98399190104d62ec87a90f1e24bc49a82070a1a04e41b2810d1901017e3d4805f04ce04d465c8ca7149e324c2e985a70952065c1c983650ddd017e3d48ba51776276c50d8bc9073212a40cb805e826b0dac1338677199633f452c83930ba6065c09a46778f520e6433b8d2f1a3629942e985a70952065c377467785124902154c7a90cee336464d8d4714e2344c5d8819701d2099c15446778f52176433b8c83191a2e44524839906ca099c0cb8e4c8cef1a345d48b9f175e19dc5d9468d86d6099c349868d19ae1a44537469399b629cc348c19712111a362ec84cb24d23aac3788cc5072604d233ac675183e3054341c3f3185119d633a8bf5181a2f8c6078c010cee) (ReplayFast.packedGroup 6 0x2612184c3131a9631546068d470f520e74a7f836b09fe335c06288130f0e04e4a6181cc84d3271c10380e3181e30542ec87a92886198460440e386260dac0714135819a3ab464c8a491936267c65085d900561ea409a80e1129e01743308c95095a16b4ae0413580560c6409d82072886198464a406780ce05a409a9567149104d618980cf144e25144f380eb0b6204d2067c313005603a44e08991130a1ea41ce836b286d019e0338945133e033c4c24067820a09a41848c9914922b4c18c837100ce1f4a184cfc106122bdc07489e6861303ac29b4269820a289c5f18c1517a617dc55d87a9073a0db4a4641bf87e628b20b7c313150628a451b839d09fd0326057802f18ae0b8c198820b07ca3b840c0827f034a0a1402787350c2a15140b7827f050a3ab413c825d0c62032401881bf019e268c33083f3134106fe4c583f30cc2261a062c7a9073a0312067c31906d6038c4cb967301ca256c0fd8fdb03d226cc067814d13a625b419f89ce81c703a46b589c681930a1413c827f04ba0f5c4a68941129624f449f831306d61ad43d2866112a2251c3d485d9073a12a42d686ee815f082c0c0802f06620b8c62b80e3037e0f941428ee10e6a18540578199032e24ea057c28504fe0f7c12e80af07e609741ef827f050a02bc064866117750326142827904fe09741eb83c10cc21ad45c98b89142e2dfc4be87a5062a03a41b584b1005a2efc13480c9067e2ac4355814f164d02be1e08a19015e19845dc40af92fe00b42588b95062a2e0422b806b1a6e02bc0708ab30106253a0dfc02f18ae0cc40c0820b01c60f0417186330d6e1a1c33086630ce61a1434481bf0c3a18542af8309072a2ee45e38a1917162e545e08b81178612a43d4839d0bb2097c18a840906d6143448480c9126a22bc5d186ab0f1e11f419287390876181c2d0439598ae0cc418483c105c60fcc5c98b89142e2edc5bf8bbf17760c54074825f09460dac3d4839d0192242406285b11742081c558832511620e24593838f87560faa184c19714320fcc50b41bf98ae0cc417187350e5e3d24184877b07e20e3c1ca81bf032e0fcc50c43958f520fcc5e341bf89520f041f985cd037e2f1c5c58b9517020dac12f83950ddd0f062a7855714310e562d686ab1746178c48489da871f17340df8bb917262e2450b8bb716fe2e845df854f032e128c12f836b12121ea43778bbb0bc61aaa105c02f0ad221241f286b70c7610ba0c0c02f05c60a0c35b86630c7a082a071c0e30cc22eaa071c02f18ae28541988baf0aa6065c17185ad03021adc34386630d0a1a2407143318dae3bf2171c32b0db21cc2105c32f03560772071cb7d175a2ed45c38b91142a177425087a9073a097c18a80e283030f5c12e83e504fe09e414282831dc21cd44248b8716fa2ec430a85450ada2e444bd8a15062a0dac0cc84ad01922ed4066c6850f4903263d4839d0bb21bba017c6e90dfa1c0c31c86410c7e1c1435b825d04fe09e414282830cc20334a8882e30e521b5c3bd842f07e2173401780c9037e082c5be8b91175e2ed45cf8bb112f60c2c1b585ad0f52151c0cc8180841706fc06485cd09520fcc5c08bc317462f1c5c5897f172a15243d4819906160dac37789090d5619ec2f28bc0837f2e141cc8395171903262e68bab177225f45c98b89177e2e845dd8b7f0a9e0664258830b06d60e543d486ef12121aac33d85e5176d00be2e681a504ba06fc105802f01920e3c1988bd4871f0e643d485cd0b5a0fcc4c28c0f17a60664256854728e6236433d88671816052c2f9810f1659032660a83f3183d00be2e6802f01920cc462e40c987e616b418689c11942353c62c8199095a0dac2a38395035e3a54377402f861a17343d48399005e03242d683f31322267c4de81af06d6151c74886ef28ba117451e40c98662264a017c3990f520c342e680c9071e00bc1988c32805f00bc0cc830d06d6283c1f3438f86623142064c1990b5a01ac1f980c90a8e326c1b58a40819301ac256819911a22364a7288a509fe032422f8c310112024c21d825b192d082e1058c8507e6320a105c20b17ee0fcc5fa420b86260dac1c7820b18720fcc61b438f99be0fcc675420b8416269c1f989a884170e743d481990d325174a1e8c1327ca082411b921e837f06fc67d8bf919c630f44d58c870f520dac035839d03320c4c52041bf834a06fc1988c34837f06fc1058bd9066306bc90f420b86d6487c0d78c6d132e0e643d4830d033200bc1f3945d0f0e304c0e6820d035e01ac62d41bf861a30346a58d3b137632641b587a9073201ac0cc8a40830312b4377416f805e3f92071c36b0ddd033631c86b705060a1413c827f07ca1c1438186fd0dd21ce43b88ddd0e6e15942b480e302de2f0c5d18bc714322ebc5c5897f0bb204341ca80cd2c021e320b7c5650ad205a402781a71fd105a60b4865f137505a6017802b14dd05965e381af19f5038e31c86b7050609fc38180e306b60f943b887370aca1dd4aaf8ddd034e00d41c789ca81c718e435b83e50ee21cdc2b2828304fe1c1431980e30542069c3b88ddd0d6e0f9439b8565071d038e3b881a71e4e272a02fd185259100fe02f803f0d82535a01fc05f0dd25444a6b86350d721b1436186f90dee1bec6ee86610cc60b8c35b867301c60f4c1b083dd06fa0e2439b86150a8a)) (q (ReplayFast.packedGroup 6 0x59404b8d8a82cb04ec0b282e516310596075919107e634541448cdc82770fcc64f402d805a04ec1a0814d87e6051e650899f095a033a09dc097196100b609d814715122c3c4e7802d1a8d051e352891b10c6038c5748af306160aa209dc09705ca038e07587d4812f02fc06780971a95033e2ec8048819302bc06180cf1a3235846ad89c519c6329462d83690191033e0668ad505ca2c0a066c375018a2a0c53e8a55146e251c52580c984c62422062c0e70fa9030e6558a811ac62c1c674810d094d02be05780c30b5e16c458340c3815e2c042db8d5e815f16b42d985b51625021e04387a901224f94496892f12662104432882b11b202bc06180c5095212b44d394df12d103160628b610d4a2d02062d4df166605fa061c0bf16ba537c67140bf895212b44dd40af815e05fc59f80bf0d4a0dbc53d894b049a27b205fca81095229d2057ca0d13fa1a9450240a98326065c72e8a04812317642f08a07168a2d7c4b78aa7005a2d5a043c08701220fcc04bcb15151e274c65b802d805a02a2048ca771a9e2bf465084cd094d021e5418d6519d632b45b18b09021e129a033c34b0eb9013e380874d054101263d49472807f0e6c094402f85060772015c03f0c6200bc17183310302082c05780670d6e1a1c33086630ce61a14344863b0c7a069401580c90092013c04882e30662033c01885570632065c05f80c50f520e740618c19184212a42ee80970dde23441b68363114a2afc6038c4d02a201740438c26812f0e743d485a70b6a309c55f8151180e053cb128b2f29ba025ca4240c38f52155c0cb8135102620541e8836d06c60fcc60b8abd1806128c061819e817f155c0cb833105c6315c07081050276081c40a80bf018b1a0c60f40bf818a0d8c05f80cd1806301425485ad033d03363d480cd182e12a42d688b90ba6054461140cd8946067c2d680c38b4a054460e40bf9832308460384a9033e169c0a88c26809f01241718331019e00c42ab8319032e030c1b5921f1fca06bc02780cd018a02fc10380e10275033619881651ae20c9477087311b1a1df420483eb074207e469681e9245502fe1b581970f520e740629507040e304c09d820d0412039402e81e9189a2bc4573837d064a02fa061c0310aae0c640cb833105c6315c0668ca5196e32bc25487a9073a17740a380c3033e1bbc40a837106ca04e456b8c91020e038c0a695531961030e2d385b519662b5c0a88c4d192201741b281e90185051e3d4819701c2041409d8813040e0f4445c83650b4e32440a88cb2819b155c18c819705c603341038815028e03141b8836507e6328c56a8c8f0946067c0a885a5195103360188319119e155c09c810706620b8c066838901c60fcc653810d148632145a08325071d051e1f98cac81c7157c2a0853f0e5e178caf740cd87e62b52024c2e30662033c01880cd009230d41f98c32809300c42ab8319032e0cc41b58fe5009e316c6368c5f09521ea42ee80e3027603840728ac90712172c58f805d041a213c609804928ba169c1c98c6b02a23122071c7a91026081c27f88b90726169c2da8c4918d60544564404f98ae013c1b58135101a304c0b4820c819b155c0cb80cc819f00c42ab819704ce0984066cbd917aa2f5c5e88bdd026a12a42d68815033d032662b80c904ce098450f40c98662315c0648a3b07e628da064c0c91fca109c92640c98662315c06481bf1451032619882e318ae1a3462b831306d6487c0d780cd07e62a3c52b8a850f520e7419280410a1a517477088af1826032454440cd835e0dac1898c57150629e452a87a9073a0c94020816f28ba3b844398c1314fa03260a38235041100ae0c0802f05c6019c33181a504160cc433086b70c7a1a243428687015e315c015802701920c4c06780cd146a289c5378a7714da29ac1b585ad0bba12840e68e910082038a0e6c39d0f52315c06286ef0f0e15140e68f4901c706bc52940cf84ce09845e940cd832e315c1718331004e032418980cd1a76302469f8c51026a0dac10380c4819b065c62b82e30662009c0648313019a04d410380cf18a63514605836b0189033e09a88150b5a154c0cb84a1019e067c62c40cf8aa6065c18980cf033e038c60a419f8f52177430840cd809e3034066816980ba004406d40cf832e205406781351a9630341ce819e826b154c4e340cf8f52182c4e38d4a819332645248c3119422f8c64b8c950aa6065c18c8261073a1ea425085dd0b5a21f430886ef114620541b0837106ca04ec5698c8d01c2253c0a8805d193a021e21e845e805700ac64c83ff192900ae06481350056099c067402b981a261460a8bd3181630242a980e90056024c25085dd0b5a021a067cfe5032e033a09ace1f00ba04d413380cc826b30341ff8c08819b0c4c1b5820d109e212c4269421019a352c07482aa819b065c3d487b9073a31546288c530aa616b425085dd11b103261898a35144e29dc5368a6b04c20e741b587a90192251470f805d041a304c756945c8193128413083130332024c03584e909fd019e057820b030200bc19882e318ae18cc31883d704ba0f7c1f2827f04f20a1477087350e62069402786150a8a3ab406680c900ce04d41898169146a289c5378a71128a29dc1ce836b0bb21ea4286866114d612b42d6861082d309a4067c0cf02d109a618480e304d2) (q (ReplayFast.packedGroup 6 0x3634587873d01ca46aa054c0a9162a0e4c39e85d90f1d02a607287d4809302bc5788d2d1a3234a46958d1106da1ea42ec876f0952210425940418cca191c33980910cca01044f685c31511010633280af032e010407291a880832c540b4839315e100be04b86e5065e186c1c583a5074e1ae439a861d1dc219cc02080a9009202fc0578169005e2a3c5378a89026e29ea04bc32f0da21594a748734809332d46528b43193232dc2d985e109520122020c32f0172186c1d386e90e6a3b8430e8565017e02bc0208097005e32c465b86f1190d025e5478a890de2295a020cae7161e1bc458a402f862a0db407280c2804f00b414186650d6e191c339832f0056138c37296310d721afc35e8c570e6a3b8430e8615004e02fc08280af0082186c25b83a7074a02e4017819502ae16849fa8109019a025c067836d01d60c54061d42306e5025e0968b3f012e039c8ac4097949e29443788a44805f059404b86f1005d02fe1c280be8083138c05780c9018a043402080e31501010606284e3020a02bc08680eb06da0c5406a8d3d0fa2030c2138041232d043606780d5021a0fcc6a6410d81d60db408684eb02fa2302086c519094d033e0718180818b1484062813b1955032627180af02ca03249e480970f5217640678ad515ba2b4c4f18ad109520da4b2b84b2819f033c06a8b0707e62bea06ac0e9062a1a941b78880819f27a41f989e68193059401786f1012e02463458d7308a216840ac402f95ca0fcc5714027865e0a0c013838b0c5a4daa013c32f005a00ac27186e50d721cd430a861d1dc2315c35e86bf2c62009c0174087923a089c9a0404180460084181402781720a0c33284e30d6e191c33980c90b424fd4228868b004e18b42ff82fe804f138c1e983ab017e138c08280af2352009c06e8d510082025c04893e5125a210404380e90d4a27ca043cad507e62b4a020c195010d009e27180af004e0104067808781d6039c0438a4e819f138c057809702ca176406793e5125e081c0b384a915aa03a44f440c981920eac1f5838502b503260ac8101070a2c7ca3281bb03b900be197802d00560a0c27186e50d721cd430a861d1dc2315c35e86332c62199435b8647005e1e843458d73074e0f4c22885a102b202fe0808b1f28ca4daa017c6150c3a0a0c33284e30d6e191c339802f0b4210ec9fa84510d1e02fc0828109235202bc0648195019a0354073810c81ab16b4256806908be229c41080d502c603ac09d410d832a16b44a8816f129903260648199032e24da084c03d086902fe1c28151029e0ed41f5402f8ce6051c0138108805b0a0c33286b70c8e19cc197802b1bba1cc439b95090dd218e49eb861d0c2a157ca7486c10d861bdc37d802d028e009c017838507d60e2c05f8109821216942d785ad1acd04260848139029a0434352891b124250f4103878b27ca04d439d85d9152104362898197033e17ec25493e51936320c64e892f09960434a5e419f8f52033ca3985d3197105360a693e5125e081c0c08197026a01242548c9e83030fcc53a414d8ba617646cb413982720fcc6ab41398f5604e45288cbf197a328464581970952043457f41398d4a2484103813507e629da084c109195a2a0c09c8d6e821304246558d63150233a41198134821304246548a7f027304d449386a48213174c39d93e5125a24bc42082070eda1a941df8ca7149632140868138817f0e141f5838b0ce602fc6ae8d611abe32942d485d30e764f941b789290ed902fe1c283eb0716009c3398109029a00f405f414d829a362c6c48d8d15121eac2e9819728e505360a68d911b2a2a3c67d8cb70b9e1eac0cb830b021a53ea0a6c5d9019e4f940cb83c3125a2a2c54688410e761db2084c5a70b66363a054c193032e2812017c2830d6e199430e8615005a051c0138673160a0414017814d0c360e941c580a9021205a65808b0f162a04dc57b4109812e05942ec80cf27ca24bc103816709522b944f481091541059e4f3813515a50536082814d1cba025c0b282e502ce2b542548ad2829b05a44f68b01161e2c5457b8197026d00be14186b70cca187430a802d028e0534017416982d20e341c98cfa82d334b41cc8cc8829b0e2c316934e805f0a0c332861d0c2a00b435b8147007a00ba043ca4b149204dc528402f8cca2c141418147004e19cc04386650506051c0138673005d051e32381e303ca008c00d862d0496241c229851c805f05a4017836d01d606041b985d928a900be01780c3018a292a017c195028e033c65f8cc3134a173c3d58375049900b614186650d6e191c33985a108764fd4228868f005a00bc0f18229044e18b401388390716040458f80af010e39740648169019a05bc0a6818181c60db40758999153105be3d485d9019e53dc254814701c626fa066c0cd0185051e254814682d305a465d8c89149e0dd418789e082d3038c1b680eb13322a4a064c0970192059658183f315f103262ec80cf27ca24b442080c901861a9456a40c9895212b44ab409796120fcc57e4087815e021c04b8b01161e2c5405f80ce812f02bc04b8d8b19622a241ba80c8812f021c1dc836d012e032618a80e50fa1025e547894b14de12c40674087833206544ad402d835a005408081e501ba08a4113862d163e0e2c0168199032a39744ad402d815e021c0a980c9005a) (ReplayFast.packedGroup 6 0x8d4116429588f208e434e42938d920a843b1829f07060c7c1f540b79ae605540ae85bf016d0a169a4845308ca0fc213ec48d07e104564b0811484f30b6c16f922484ef0144005871a84e70b54acd426f91f24e7c488426b9b5a1ffcaac426980b656f2075c0eb0205017e271803f00bd099e37086e50aca3d22131c29f099e250a130c3d70aa1097627b8c6e84af015c762402f8b3a00ba027c6f7009d094e1908252849b0cbc51c423380b2257a111c2f50791082e3249680839b19240e641b987aa06e208dc6c9023508261a79696840f015c6bd41838732060a0fcc5bb093107a62b18ac483cb17d4b1b41dd8ca654ba0e6c6bb2bc906fe38c85ed0e29067e02d8e8c833308d423b81b127fe37820cbc6230ff106562af83f08327095413b8d7d04b106062f585ed0d4d05fe2ad82e682fb11ac0414169898e149a0b3c55b18f5058e27b803e8297139c4ae41298bae04a20a2c9eb028a4a6428b92a0828b146428d9294827747fc16e91e0827315c49b94135801a421a094c5490812128cb06887a807f58c409a803f0d761dc436f832b06fe05a208ec3b107461d72087c5ed2bc5024e25286b0811f12d424c84910c11011e1498e0b07420bfa01fc7710c9219a4b1886bb0dbe0cac01f873518ae023c02395a30125011e1ad87710c9219a409a96310d761b7c01f832b008e1cd4312861d0ec6167ca4d83ad02f9023e0238771007e58c435d86df18ae0cac39a86490cd2023c3b18449012618dc34a8e0b2935024eb18813506fe1aec3b886df06561364114807d01fe0b32047c0470d761dc436f9631065600fc39a8615074e1e9434a84aa808f1aec3b886df2c620cac01f87350c9219a430487710c921aec3ae9631026a1b7c195859f0c1e088c26c403f8ee219243349631026a0dfc35d86df06561ca4023803f07d61e5c1aa875c808f118423283f10b261e54304403f8d761dc436f8649007e05143ae403f8d76192431b8047007e04d413d82730442088c35d87710dbe1ca437486490cd258c41bf832b0e721bf431f87050e06182409d858d02a212641ad846f059a127c070808f1b1635346cf81390a9e313a047c1930faa2ad457c8b0b15d22c3c58b8acb16360c342a785df072e19e43564047807e04d411186bb0ee21b7c39486490cd21ce46f386fd0c7e1c0c304813b0b1a054c0a8849908de2dbc5b28aa716e62d5c5b88b6b093e1ebc2ee854f008d00fe35d87710dbe19240a2803e8087169445f403fac6204d41bf86bb0ee21b7c195822106b60b34070827d04f609cc12e87290c921ba433487390c12059c2c6859702a20fc424c860d093e00fc3828636807f052c2a3803f011e05fc0b18399030624b44988841115606545ac8b3b16ce25dc049867b0085023e2a381930bb6043c0c08cdd19e6310c68489af1a1e102433d808f023900fe2a3812902c6064c2ed818119e6310c01f8d0e82c7058c54f4129825205fc1cc81830bb2151c496892f10822314291819516b210245b341958b5e1daa0bfcb790faa2ab2094c5470326176c1cb818102fe04a4a6e85b1131e0f1443d414b832a176c0cb810f072e05fc413882b10ca24cc0c18bc7029631b20cbcae70faa33e20cacaa50faa2db20c0c7ab0b5e060209dc13b097a41da0c0c87d10821daa0bec22b08dd05be3cb873482d319243b886bb04fe183c1f5875d0f321e5c35b86250e69059e32487710d761d740a9860882cb16ec2f183f0829b1e640a3c60f0eb904ee2b4842e82532c345918aab159a2bac1cc8128826b192435d81350c6d04deb2086b6826b19243b886bb0dbe04dc3b1875d0dfa04d209bc6bb0ee21b7c324866b286212fc09b856d18ae1bf409d8608826f05341aa963106ee1aec3b886df0c9219ac19583eb0d6a04dc0a38608829b0d6ca1896310d761dc436f86490cd60ddc19582cd029a1ad4307416396962d1c5a885d709461eac023414d897e550435b41478dfa1cd430a95e4828b1bf431b413b8b76165c1f841398b6216bc58c413782a203fa09ac6490ee219ac3aa86852c85043613584af0d61042e31f8531083d04262c883f0820b0d5c447825703f903ae18084dc81cf0ac415b83ea81cb167479389c906b6526c36e8ecd0ebe0eb432789d908fd038e15e84f50201036e31f8659062d035620b8239253e20fa067c6c309c10336a82803d27b9032621384751e4103163e2826f07d1030e36280bf86ae0a5205cc23526fe3492057c32d028902a60038131076d029e0b5807e812f166c30c844f0c6a121424084df09c20e1c2ad85c507e10246ab49355078d021e16e81b280d3146c170951c80931b0ca7440418a2a4ed2017c35d0f6e057405583af268900b68ae84e723f9009e1978027050606ac9b5402785061adc197802d004e151476894f90e6900b6197884929f2549a013c2830cca1adc197802b005a009c04b86e52c6218cc35c86bd0e6a3b8430e861518ae02fc0178105015e010465a8ca5149a32646588ad70f560dd43b781970952249446c85d90bae32dc3458cae80830a0c33286b70c8e01040488049151e2a3453789ed151229ec53187a90e7a1764254804680930a0c33280af0d6e19cc02483630152357c6a48d951626362c25487a907261bc42ec80e511e633e4085805d00d2021c5b689d1120e029c06d40a986c61dbc48d943d0152)))) (q (q (ReplayFast.packedGroup 6 0x152204ac0952b460ec4244922a812b151c1d892292b5a025427f45578b3e568c1ad90a08aa711ec63984c68aa30b6c28b8cd08a9b014488545478b3e568c32a85468763167cae9835d0f6e27343338a2507621d7a2a3c5470a99153e16d886e8a9b1b241ad854d0be21d922a6d49b06b6311c0ae454980ae08d43f545478b3e526c1ad8d068a8b1f24263438580ae0e1229bc4e9064d14ae93893ef24d9149e03880212381148e87b807121fd148683d80712105147691580712465144e275863689ff48ac01091b489d7202492644e9a7424f2c28a8598899b00445004437846e10dc49c40e781ce1ad4b3f44c7906a211418a44c38d920bc41a882a0893318e424c41fb832607ea25ec63f283d12de3b882d289671f2419344b1847608ca257d3752c1504e643b8139009512b602d8cce89533d7ca8b81398a0e04e2253c57b1d1912962838571019d128e78d8dd51d1912863298636893f0b7c6814499a6a64d843c9864f036606c416a822f27de368435344918872247a099c23700b604ca246c05b116e521a21bc335086d121e20182fc89071f2cadc4481866a5a620b2c78502c911fe35f883a88fb1afc255445f88ee5662225c6bd107511266e58830887315c428381e0886b4d4c043442f89c6112a1f9c86d0c5a52ca0efc1df29a10f9e28a95608387070c0d443d188f608ec4a443cd85ba340c3e482a3106a06a40e3808687930f74a04437d85720a7a179c2df2b9d0a7eb3184cf2a45094e15d86bf10ea099c0dc82f304a60df414f43c5857e4ea21e1d35108ea36c21b2c4ed06c90f062c284f0877f12e401343b9896a16f21dbc4d72b090ed6a8083b5262e11dc98343b588f611e497c439d85ba0b6c8fb41958bc606521cdc571067a4e9a1ccc96b02b90e5e1eb83df06bd0e561bb835e871b1a2c3ce438b8d86137c48780ce871318f40634385847224e20e6c6090be207321bac21703f90dce2228371a802521a1b7d1d3003a438a037c0b500dd0dae38995c30e390d9636183cd0b1e137a199cb3d0c3109f6241827c812f166c30c844f26b6025a181d5d502b5086e260954c812f122404b41e9a3ea405c098919e83bf23fc403962682cb08dc1b2411f823e192c34b8450823f192c232846102ca23ea063c6bd0955030e9e087cd0629022e2cd88f080e30084243863b003a022ca4b8791002e115c2dd8d4308c218a408f83f11e6a01c408181511f12080433280c72cb2421488080731fd101c604596b9090e1e44a4b85bb00e2132431d8461002e047c061821b07e254cc011862903be350c50081e90ae20dac06383030cca4fe49de8f890d9a08fc19a872d06660a8c9208095295a4e8c273917e86d7022c2438791292e16ec038863b08c2005c08f80c31a8618a450083f103d215c422b802329f214ac20f92a508420fec16484e723210d86a278f8883d307a4a7c920483d318ec24383610a0e107c0458791292e16eca988595097a0fc4a99807108ae15c400b834108420b2427381e9018e19947c4815101fe45621b0c08b002e54c41a084870f2215c4038801d292641b402890ea868300340048f8e8593134c9d684048117121c6a1808a82ff05ac081408b82fe005cb16808b02fe0074889825180a2426a045c4870ca2022c2b8802302fe01c431d91d725120f841fd92cf27ae4ac2061c4870ca211440618dbf0cca031a0bfd53102fd070e0e395e68207040c1b080fe82ff008c038801d02fe0b240e18053206e40cc82383fb005240ea0e1c01d0592005c172871b273e070c12842e5801a00247c542c982fe005c011805705920034004851f1f2608d49e98fa28593015c7ba88bb1232094603887c9108a05fc243865108a2022c2b896b90c76524c12282510dd214640639159240a19949e8425184a24ce43e7933a84a30e7c19a833d04a2469c99b857f25d5094601487cf25d905fe243808b0ae2005c0388a0102fe015c8df926f29f20f84938417f803a43f2038c48701160dac038863b090e3cd432884510b7613ec00b8021282e107cb2c853c80e318ec243865108a2005c230811f00e253e41b59324823f18542f18439083d01c6243865108a2031c33286b5002e16ec011836b2d7218ec03889070f420f540f182c880e3121c328845106da031c46e86610cca005c010802306d608bc08f91f9090e19442288d4308ae005c011836b003a141c80e929d264e42fc89c8009016a0b846bf8051106a34143f291a300e2057c0bf411f803a18ec24380c70d6a350c1b596b9083e15a408f8dbf04a20b260d39262823f554436686e723f2047c9e882c9058608fc935922f247e43ec1b4921c823f08bcb5a8155066a0b945158e35247e522c90e40c7ad72121c31d86510d42047c1a080c686db119423083f086d71944243891486d30cf4b4c436585c235fc74386f486c700247f14361865254d21a0c4870bce022a19fc1d103a60faa198c1d103a61f6416383ea86570af4aaa407784f601da193c2dd1d310c9607d93b6863301643e443178d920a843b1875f0c9e509a18ac84718ea3562189c2b506890c3e23d8f2b082d0c3616e833d0c410c2e28a957a8613141c2ae43018b3e057217fc56102c90b9e260816485cb0c9c51542e3843227fa166c321064e598a15bc46927e90ac6a7093f5091e4eec1248153277a0f6405842a980ae) (ReplayFast.packedGroup 6 0x4772306c021241d181e16d8ef72bba071cb1982352c3e4b4a285c50b0c0e00848f14607846609cc0cd82dd00b20c64b19969d106a3564965450b846609cc0cd805905c2142c17095dd2c665a7411a92ca8a170c6441a8606877700848f342eb835223b40d542738a16045e0cd843b022e09cc17580cb8052032a175c117033600a411982730042481499b82e100b258cc99842738962045e119811705d60eec31f86c3004214c4901823b08f2016418c963311ce09ca1ddc02105d6045c119819b0c1a479c8f491e508f208ec6db88e711d24dd49e08175038e54141dd90648c1b0bac08b819b04661834b4e82dd240d183618c88350c1a4834909813323b91836b17968523b114ae29591d885d7183431d82ea8c1b18ec06392eb0c76031c0cd823326724cdc18686292599070e0608627010d045e08b81c3046618340cd8619063220d429886c30c7e1104303871f05aa06c438c81c703521b6c26e46198632239c02c86c30a6218fc41d871f25e211e413996328c1b08cc0e181170336182e02c87cb11420c6441a860705c24bcc1dd961102e9181e0d981b5038e587c38f411784660164aec82a3022e066a2fbd59f09d7347c15441c38c76070c175c6c30955070e31d81c3018e4baa0e1c2330c760bac2558233063220d416d819b0d7a070c6ac92d483870164aec82a3063220d40e142eb8ca601642fb419b833613ac175831721e90bae0cd84eb05d616c487042eb85d608cc0cd84eb21fe12b401790f289d7066c18b819b02f2066c27585b1237d17eeb19923289d708cc175805908320b842fd84eb248117ee017819a89d75774b1985fa8833491c305927685d7142c0cdd0fd09d61064a7385710a623d7c36582330b22066c17584b18d962372175cf110c0d032e29894e70c7e164417586cb0195106687e84eb0d9608cc02c84190c2249c4258857126b21832258d26d096249ca306d1bf0c1a49b2308c63b08f9181e30392328c1b0b84b1946078632131a29ec32b0b02038c1a783230609106693d84eb0d96237420c852d8c9a041220cd27524fa035491a41038a5a0d9c0b58017083214f408144eba48213ac87e45ff89ea18aa275c233080e181c9f485ff09d5181e02c82330042181c93691bf0c1708ecaee4607818e49ba2ffd27308f208ec224962e8bf708d491945f7ac3254dcaee45f386ae18bca95821328b5178602a805900b640e21b5c6490d96167476e835b2936509c3b242eb9ebe1b2c175804b09de1cdc9ed836a833704142819343283a0bc44b1819a8bbf511c18245dd8d960d5c9a196c529710e7e238839e8467008c11945db89c6254a119d10904661b0c31f94e70ae23c4425592a2846708cc90f80590f96228436388dd25460eec2b4908f08ae08a4a1892a4846708cc90f429b842e5484b0f8e470c9a0a0c7a9423380b21f2c450831911ce4aa495392a50d7a2374951829b07764a24062908e81ab035411c85072a7e08ca2e2c33d052903be0af80ee8afb1afc2be45578c261712243c3f9090d0a4e08d829284c71b14131426187aa0982142c64b05090dd63268374876f16e41db43338b360cca1c6c5f10719135e324967e832f135c0cb4379819a0de22a3c5570a8d0c961c0832485d71b141754047863e011a064c0090191128631d84a0820b4d0c08283a9111d035623c85db12aa03522e2c5870b8a545a2edd4d111c60a6a2ecc3f10b0e136c2e2c5c5070d13c62c384f08baf184c0b98587070d174e0038fdc822b22349b088050229173600c91f8806704c401945cb9bf637fca2e45c7802240322d2c201066a16922e1c475046e33422dfc5970316055a2dec5c109f910de3e384368b6f1d6c08787628b6b3ef46d18fb88b331b042cc45b382d6167476e89d71256049c2e3402f86ba16740178edc8b6314cc76e45afa8b605722d6c35d0f6e24acb598597075e282a2d4c62b27b2150a2d3c649286259fc22b86a918f916967c08dd92861168e32487711f0250c4b3f875d097e04da2ccc63f0c6d16161ae87b70fbe273208ec7710d7619241ae87b713f61d7408e87a48aff3e04087860880c70d7403187b68adb1aa4a58411d8c921aec3b8811c805f222401743179dba167407289c929360d6c4bc8317063e1ddc169456988f25262251c4750945158e3e395e6861321dc184804a8ac315c44db450b8c7658121e8c17507a220d4283937509c215c428740cb8a62539c28584dd0c4a032c79a455da78221740ce452bac5e477227fc4af098d00ae9f78f0105aa06d411781610d4e12e401584950bca27e2266c21107d5039e32480e689130084875419d85ba571c9d7418389ce467a086c00f22c9022621f92632bae022204ac5152ced02260ce84cd012a067424495a30e72420423880531e421f2c3de87c91e3623a49a988450a2e11c4044810d003256ba086c237078e1a0433f81b50306217c086419d8a8e122427f903520f2015c1fd855f033913fe2448053001a06760ce8673012a1224ad184711e36141c28a90fd0f9220d46ac82d50a55067604a84892ba6568c25a84710b3e101c24d85f302ba13fc19a819d21fd12261d89230812b0254ad18557091248ec1fd80192371025604a95a30b3e151c238855d206a41e402b83fb09fe157e83080131401157604a90fd001a014cad184710b3e13fe11a89392d5a)) (q (ReplayFast.packedGroup 6 0x99c926426d80223f7a133c58f24b2490490f826d0112207c93886450d1249cc87e94e1002249bc2b88fe50d7e0cac2c082bd07ce0cd4133876711151a26937857d06560d5c9184645903e49c428a86510c8a43f48b582b709ce003c93790811b321afc02981052461191640f92710a2a45ac273800f2766366423880511a864202136d2410ca209b4931458fa4b2487c2c792410c8a48c432c868b0209191692686450d12004487e468b8d7e49ba344c0572cb6004c8df4645a4da49347f284270d1243f493786bf1fca49349368019237e4ff43228571299e4202344c47b2b32224493786bf018519160028053086d180635f84368b1f496493192410b07166c30043658b06163c32286870c4a0d92343c64b04fa0db42284069a20a49fc03491c68cab440432a8581057a012c27a87072a291a168d3803f2355077e16f851903bd1a0e45d938a8cff01f4931441780b6143c23c82392d5e105a33dc7c72d0910be16f85190e3610bc6cc46799136427232fc57b2139144e20385130d8257a22dbc33d0a4915fe3e4883510b60672299c4e722e1149616d865e8a4721749e08521abfa021a09dd60302764732286c00d20e9131602d805521150ee64b2928486c3016c944411f85b658ea049c50d11ee024a063c6c71dba167479386492ada1dd42db407d803a01f4063859b023e0782170c3ef2289025e3c2874680fb0084063807d0b36025c08f8b4f09c2136c24286bd07720e1c277944f275606ac1c082d0823f047c06340cb80a2015c84540c7818e032a0ffcedd0b3a15fa063c0c703fe00848f941ff85c2031c98d81ff0d8618fc41d41ff818e07fc03e84c50d960d82262c0c703fe01f496e82db098a4b0228ec00f001a415a20dc009001a3e6a170c0c700fa0b8428e841b2631147606381ff05c21b2c03e8361a6320aec2bc92c085c3031c96e82e103fe01f416e969c85c3031c0ff82e125ba4b04186931c85c301f406382e100524c62170c2e1018e3b7429991f285c3031c96e81ff05c201f406383612d3a4b021b0c53100f907fe0638023253501f60ff807d0b36078408fc525023d0b36006908884e7591c3c4879c84db166c13641ff818e496206dc00903fd01f603e80c701b507fe00b8fe081b701c492c40cb818e44c203ed241004609cc06581ff24f2488429384070a460da428e865905b6041c06d801724ee19a4193963b2b4e14842cd8097122a01f4242838683ff43f41b082cd03fe16ce01091be83ff08ec063810706d20b6cb33938d066a166c045891502ba18dc24295510d7a07fc91a42cd859a042c90a808b27f21af49114361a44e0d842d8c021238d0d86ae582db106a20cc9c3859b012e539c00b927f1fda3b64004961b066a21bc02b815b211248e40b583608a0b166c43b42738046031c28295b724b648f483e90f92436014411d95dd04e5141601180cb018e48f487c921b24c205e4139c021237505e616d8369187e48b2085c33d0709032e21f80c7019656dc011802f018e042c2d891ba8217496c91e907d243648b40298cce819705e40108f270b3a3b742d985d70a4a15fc28240c78196042c063827306fa005c1a34273821609cc0654677850231fa33ac00722a9042e06580170a3e031c085837d0ce9042e00b810a8ceb031c01180210a7a032c00b80091fd119a60048fe68ba7174c8b140c7802e031a32dc00f22e1189e007916c8bb308d4631453185ba1312063c0cb0a3e031c06585b30622189a262c65b0ead031e00b80cb0a3e031c065810b0a62012c313410b8d8614c426e84ef29ce00840b585910bb219a41388081098a042a334c6c30a62137427787528cbf1c8c32dc2012869195600790d48c8708d419e8c628c4f00240068fa2818f0084063462380123f72063c017018d0eee007800d2061031e06380cb00123eda081c0091f55031e08191e3002e040c06380cb0c46189c1dd862f80123f5a1ddc2dd077650d4100875700123f32313c1030196152c8e7462382060d040654103802e040c06580092019186e004800d1f2d040e00b81028c17003486341038206031c065860b2d1a00240068fa68c17040c063968d0206031c06583690c15186635e84f50bf91836004800d1f49182e16d94350012085c0068f94889300242244103802e040a258c00d212508ce006908e820708cc25881030c863fd2258c4490195040e065854b0a3e040c0258ff8889300342a58f928467002406540c78196031c00b8bca818f032c06382330962490c924924708f208ec2248d7e896312c42eec009002e3fb2258c01704e60da416d8009187e3f6a166c023002e38c2063c2330196002406380171fb9031e31d82cd018e48d41b4927c859b0b6c61f8273802e2802119c0cb00125adc065819b802a152a08bc2dd2869032e010811721d609cc06584b106d5032e139819b005210ec0cd82730962032c166805b0466045c0d681070bba445a166c11704e608cc0cd81ad020e451443a82bb2a460cd41d08305059a52cc10082170f9221140f89112896312c41394607931a391a285c835108a57b2139c233022e066c890827309c90eee10a943484e70b6cb46969d0bc1045e08b8179077609cc1b581168777142c11982730336181c30583ba8c0f142c1198273022e066c02c86070c1a16c490684790476169c10082172b3e) (q (ReplayFast.packedGroup 6 0xc3e006855e84e70c3c13940ffa4820d7407f830f21fa09cc1fe840107da4962139d259020f016417e87cb07ea3402081c4871b5103fe1ae80ff07f603542038103243e5974aa283fb0cb2487ca7791010d164212081c3fb01aa1964081922504e6489a081c0d50cb2101c08195450821040e083800d0d160f0c0814411a10e09cc84440ff81aa0d7407f8410893b19642574411a37e10441e1921f21fa420411d8051093a004c7f240ff81fe035432086590f9e49ba07fc35d01aa120407f80d50cb212a4257c21d08d20fa40c99356895312a4286819f026912a6254847b095e4894843823b00a212740098fea895f067c09185ee895343c40cf91028903007c8df43c388f643f21aed2632482120406a84590a2e12a432b835d0f6e2064117925908ea0f0c7b685510f0615c430492228953120422c92592cc249ca248c4e3007e49721fcc55d112222ec72c83f90b551206920845907f6006c90f4459803246fa139c51704e510e6002907c883b187430a85a084b319641e983df04b24dda20bcfed220a4224913823b0727014424e430f88ea11ec87c4273ab8a13a447f40ff81fe46f212dc475094d09560289086833f196429b4123a1e2014483a40ff8cb2471429b91b2812f146c04b40c783fe031a061c0c309fe224424840e38b02012c09180e281ab49b491880ff0d4e170c06a90fd033e16746e885070802342a0cfc0ff0d4e035402d84a281ab170c353805b01fe0354254819f04aa096c91184f52b4a0d8a12dc6cb0af210e42a942558c06016c36590f10b8a195421b419f8336067a0bdc88b27e6105a06ac5c301aa1a9c02d80ff02f60d8c2f582550d5637aa12ac23908ea095419e8401083909560078475238e489c24095cb0ae212bc41a417b8d4e066c1b14103a1c2441487a82652205035607f86a70b86041c06a90fd04721ce402d847509923b74283830f26e61efc9a883c307261164445882d2b39035620386a70876170c12d805b08ea03fc00f825502061b2c4b884a904e6180c2e2823901aa31a40bd92248c071b2c913869d087215e22e2d1030c0643c2081c01308ea040c06785712c1622649b095991f563fb42e28fdc82070d8c3118e31020600247f6830d1fd5170e35380ff003200442e1419f80b611d478d8439033d1ab609c90848b87016c2e180091c2204e47f445c38b86006c365805b019210dc7ec45c380b6006c35684a31796188c71882db1dbe170a356c05b01921aba355c1392489180e23a82370af210e47164481859a49249139173090224aa2f5d0e1220a43d4ae490f0889f115c238844e89c3166c26f84e10ab615042f586028d4f496407f846781161a9c9374333921e1382093c59b02d602340ab83cb024e119c19946a78d7a1d62209c64b29dd03fe931841301fe1a9c91886ad050e101c00a82668d3b1a7491346a7a462104c07f86ab0d5a490435380570d9e1b4c00890f88da70fec00890f08d9f004487046ad80b61a9a355c01501fd1a9eb2d91be8c8b11ec78d46018c961f3a2f7c7cb1122145472c83f91b31104e00980fe86f7574c2cf837a81ff03fc91992650cd23f9c213841300b617bcadd91c08bdf3f9c21382fd0bdd104e07f8fe724ca48cc92d84132382180493a895d09ce45b415e84e3246618ac35590828c034704334924307f648848e08fe700361b62209c0ff24b61a9c07f8fe70cd2180423884272466104c790460181fe19a4921801f2466568c93c92212bb617ba209c0570bdd03fe07f923086c711d409740ff81fe3f9402d80c8825f016c79083f50099044e912860124f503fe1b192571fc20024213868921f200648dd851712ba5624add84e309ce22340299167100a41f40b580ff025e044c0bb840d13362234029939f20fa134426a84e70ae224048b343638c8a1b3c3568363080e1b5c20986d28daf152c01244138dca109c4ae95bb09c6139c02b805321aa440420990348da72f2c36b46ad8d5a0d8e7f190fb06c61b4a356c6ad0a961b5c36c86e59f5611ec02b8da68db3109c4ae95bb09c6139c02b805321aa440481a816b0c5603fc9fe82c3280615c430a83868daf3f2c87086d3884e1a22367c6cf0da30a1c203801b04cd1b3e00d86ad247e48748de80892b9249aa356c6ad01123f648d9895d2446138c01f46af9fba3fb47ec95c91f951ab63678a010d5e109c35691b720f2014cadd46ad8d5a0fecadd805320e91ab68d990610d5a471a367cd43299e11c42b88f6d237d1abe7c88fcb0d57014cb2d46458c8a1a9e1438407003e099a322c019003e1a9c32286a98112487a322c6450d561aa470846ab88e2191435586a988d209c2353cd430c8b280435380892b463f648788471084e1912353ca010d521a9c213868921e2441481a86ad846e0cf446a46ab8d52109cacc8f21111a015c9cf90fb21aa597c12246a99fda3eac0858fdc8d4f3f7483c90f5084e014c23d8f208d4b15c406745ef803243fa067c535019d15e623a960b11324d4c50489552699065e0cb85410bde055a0bdc57902f621446334417a6be226c20b469d8aa6441214ac57b05291a6e053809f2d651a6600384368d2f4984186925e893b001424e469380a641f2348c50727651a3e00391728d1b09f4afc468b88f601446d3411585b6562428b81148d1311ec322c0571e41163e23d958684cf) (ReplayFast.packedGroup 6 0x14d600783b0885b0f0c90f441780fa0f0c2ab81932432064c03e84170a6a495421692508a6b01f4264855f24a649442be804b247614d41b485528abf01f4186923b0afa49422abc3c3009201f492685570abe49049379271243e0b7431083350b3a3e022afc557248249cc938830d243d155e143807d04ce487c061c4770d96030a2a9d1bd00fa46e20f5c05703d515462ab81e12a2e0e1c07d956c81af035c053454f8d7e0af4281426f8a321ef4137871a8a6f17a40c7448180a2425a1e1d0fd09020f0c0c9838924dd12061e1853724c6120491880572cb514de00f9263237e064cb2d80511b0a4202296cde724dd144e3b889f883ff0e240ff43b188ee01641d8450d9f0250c419a963c89ff1aec2cf95a309aa07040e644e980a2426226ac63d0ca218da263c47b2b3112de02b87bd0fd23dd4474889108f608e41c2858f1b4e1a0419c809c8967109c81344af80123f6a254c0bb24d912762cd833289232a5cb58862a890b1af427a80ea860715c418143338d7a0cccaf7447f82ae0f2c1c3443980b6587205ac051016910b61888416840f192423c823900ae169c1008207298a20fc22b88df0ada59420ffc1c103fd019e3248066884318ac2b38542816b02d4032403589c600d220fc4391fc110660298f06882f02ec927406980d2492a1e4c63d2c090266161809881ff03fc915439189c600fc0c140678eee019a1aec03f09ee13e434385930d190cde05d9278861f062c2d042c986be0ddc1e4427982622e9a12ac80f2c4d08be2139014822718b433640bb817601f4339835c817719cc05d8113047a19cc1174113a4620c3c339811304aa0b2492c80bb04f243f2187c011246219cc08982550592496402d867301761b248b586991fc90b2690f867306ba02ec08986c92d2509e623c805b046e1b2426384ff0fda15c404e817706b6057212cc05b0d25095633980bb0a8e044a117c0bb022608bc23f926e845f18c431981048227498c91880bb085a0d941ae822f243e0d7408980171c21044e05d825502ca044c3628259086d044e88180570225096602b90fc84ab16cc1ae422fa20a489c2ee8057086e1afc93e41658a3205920efc383096d04360e080c681770d7400b924106ca0d7408680bb03be384401190fd1e2215c42c240bb86ca0d7408681df1c2210b411780bb1fc908be70890f3242a0164b1982dd017b192428940bb80b61f243de884511ce1fa487e847904720e1410387a707260cdc05e80bb08f252c41068e610d61077e08681df06ba043492c839124dd077e3549258821b064c086812380fa4932086c10d002e0d72086ce1124820d74091810d0cfe095401192730af608bc78881df21e2440461f844105ba440a117c57b1f82091445a8fe912261f1422083351b4a3faa0efc12306ba19fc0868255004649cc32683e90f8a087411783350032077c31f962124dd077e0ef8e410951095633f802304aa15ec00e8f11206a4354273808484ab00740109227061e441402c963283bf457c8d981df2449048e708835d24b249040868023003a1274011801d0042095409190fb20fe48742a791bc84ab3f647d58f910a9e3f2a091c10d004600740108259059211c4242841704aa18fc13c84190ae2107c4e584d3116622ec9a987cb02460144248441f8c7e594a20cd5290b920e1a164c10d0046007401094970f22115c2b8841904aa18fc13c84af0a0e107c210844113960b22257c4d5292622cc091805126a61246ae59060883344148b99089048a4e7c13b4279aca6440212ac279244a440c8e28255083109e624884af03be09e48af886f209d12be8d9906100a212ca248d0d503be4382225d161000e3f6a086c1930896384400b810c88970d942169241246249cc87e95db243d10b60c983c3804649321b2c01d06bb064c92641258d960d5c9a185032d7e5acc2c88124817f02fc92d42658d1e3fb20c9c06901aa03fc0bcc6cb0a59047e2b2871280d349b406a80ff005e01a2083c3f51d0501a606a80ff020e01a408f84750002066c0bc864d043a0fa40c9808308ae10b20bcc00d00021ab4ada4069a482035407f810703360994004806906ba56dc90d90f902f20f0a1aec0ff06ba166ca67435d820e00348404069a4c2489c7f6801306ba01a2132c0d5020e047e008801900362f2c3118a012d3638c2083c265023e11d408390fc84cb496407f80d50116112c937411fa4820d9406a80ff0036124400c811f0022099208fc21d0c9a487c08f91be8953471408f922484cb11d432682650952105402a908089533fac84380550191099623a826523664184252c0550afd124e22d805512cd124623a922700223fb400c84272b320c3c4488d310f9608bc02a83e921010d9600d925901aa03fc203926f08960d9447844878cea3f2a20acf1b094a3a32208c59109250ec6a24838b96423a321aec65904e50c3e91382db238d09ce2cd838a81ff03fc93641ed87fa102a07fd26301fe035411e81ed01fe035413986c50a5a0352139c27308ea19341874273a4ba1afc29641ed81fe09cc1ae80d50cb210ec143840703da099a1aec0d5082a11ec32c830f820a223c35f822f24f61454716927c84e743f407f843b0da103fe931835d01aa03fc1d890fd04e6145c302965d28921242139d0fd01aa09cc39f830e878700248dd80131fc1))))) (q (q (q (ReplayFast.packedGroup 6 0x1c41fd801d14c2005c25784a8873b051c23e84cf14c20e74b4e44cf828e005c23e850f003a2984267968d0a45133e267800909d5148e8ea805721cd143e00b841b09d2298400e84eba6364b0410384e521cd13a600e817e895312a4004862f1f5214c47e644cf9ff640642988fb2895f12bc02b8053206512be83190e289531f2441a84a90a164834b4290ec895314ac87144a1843e069a23ec021028d07b61658e710bf9051e31481ad028e112c0f641478d8219240f693d105220b2c3b88221044e1b8439580770f2e051a0f6c1ed26110de61bc8d4327ba4f8ca6741ed835a07b4225847d266e128416e94ca89434cdc992860b218e121e02985ee88fb06b40f6847ba59a112e35d829105961dc401f86e109ee58ac12641ed889611f415182cb057e4c940f6847b0c16431c0e38053034e1f246818201108a06bc7bc41ed8d8208a4b469435240a0b540f693310c7252ea0f6c1ed0032451223ec6c10c9206b40d481ab28ca071c113847b0ee200fc37084f7049a01dc3cb86090eba15c419a84cf185e004c11b94b727de4c8c7b4920288f7182c8638053082e1ef424c93308897112c3608649035a06a40d58227259a4b1c3b8803f0dc213dc12680770f2e18243ae8571066a3da400991d688970b2c9664441a28e00649034439a2860064901442f80a600343e5417f82fe0c9a216c0092bd5041e23a805b0a164f2c9ba81070815107e291830a882f00341fcc0532bd507b602b847b0a1612dc9e581ec833f0ff40cf43ed846a0e4c23c92e887c340948a390c9000a13acb5443b980a642f21b4c0f702590ce614181e2866f1b242b541818c72060438b432ba2920cf489043278bc213a488743198af64df2184c33d2cdd0b3698292010fee4cba158c01105610a5641a885b2ce109961a983ea84a706ac0d48201038e02e204cc6bb0131081e02b867a81c7038c29e413b850e04ea0f5c1d504a502d600280b483bb1924b28419d898a0ee2019c007006505fe02b8438823b064c92740db80360f0a05fc6bb0b45022e28a855d0d0500ae87e808b24c600ac21640bd846a01640ce402b805649340bf84a9017e05fc93780bd0882047205ec08916ea005c0ee80bd01b6081c25740bd8112107c0f5922d247a19ec05e41eb8476022420f84790f923a3447385710d021e0c30441dd8112107c919925b0cd208d40cec7c11272567c44d85a4817f49bc0bf819d017e077400b862314020084b4d8bca83bb49bc0ce817f017e07740f5826504760a5418482cd248249c419395a721010b3601082cc861349bc220819c859b0b341fd91c505ba30fa166d1b72c96491a14ad24907f616c2132d23d04ca41f443782dd0882497a132c0212d3646ea0f5d25b03d6490a0eed26f02fe067405f8059002e0774334968908f2100c6d441dd80b2077411d8479094e016492495dd0b61077602c92790af61f043e5889b117611141ff9486817f1afc0ee854f017602fa0eec0590a9e02ec19b916d0af6189cb1c419da4de05fc0ce81dd04ca036c00b862307f600845e54265a4de05fc0ee92732462576c92041dd8d7e077405d92330c4e015c2a241dd8afa48c20cec17f24de067400b82650c465a24257833d03b9099602c87cb114209942bd850f2466576c9214265a47249e419c9248833b067413280bb0c4d09960ce832b066a005c0eed6890cd20a54257419d80b20c643e588451176067405d833722da139ca43419d8656160419a82d5108e17ea0bfd26f152a0994937817f00e2194c31d847d247a005c0ce93f724bd067616e8c3f05ba105cad0417f84ca49bc00b817f1c2228040ee821d2bbd05fe16680590ca605fc18c883510b611040ce92490afe49fa0cec7cb1176521c9ae819d0a6505fe1668059063220d442d94f9002e194c0bf857b2492067493f417f8f9622ec31d8e8d09a60f8423884e3004205fa166c6bf094109969378a9524de0994038922d24c2107c184923d002e0b34aed430980e21afc2be9167002e3f84003854484cb0c2493783f9002e0fb42e98265089600841b4848687db01c420f83190f9620d442288bb085e521c9ae813507d910be91c92492d0a53e493f43f98c7611f493743ed89ce4582184d26f0612184400b82cd80422f2c31182cd2d110c26038841f24de184418494f906321f2c41a88a107da0f842bd92392d0a49fa1f0c7cb11424274010906107c2421a1f6d2490cbe41e2184c07124de184400b841f00421f2c45094f9061208043d995df08ae0f5c1ef844506be2f3a19cc479046a01641c284ad063219ec2a488e706721a02184d59f236a48dc2179228859b0da425741eb87f6149a015c08b0056498a0cfc3ed08020bf209ac23504d100ae216926f026a067c0158477007e138c9d9851524e100ae09a819f032649bc3c9802b0ae21822015c7930c72193c02c84770876101c22393711132141c9a9802a833f49cc081c05908ee040a09ac1350112496209ac407078614d40cf8267061204d4a678d430ae211c40209270826b07ac09a92710cf648c209ac2cd026a0c34ad6419f880e099c0c98653033e0fe492f419f833e49c229ad2590326596493742e386920b8a20fc05700b248b220bd07d083e569a184c6972459022e03e924d01161af4937408b8326105c9188653061218dc0459258861314d48b5830924dd) (ReplayFast.packedGroup 6 0x4b340468011049a45142989336849b00dc3258272828f004c046c1ad006e18649758629035a00dc30c8147011a4b3490293392d1a16dc02990c6811b0064046423b85ba583a116c05b07710236314808c841f002451f408d835a00dc30c92eb035a051c01b808d00fa4b349848037028e4514254933900920c3499b41f780fa01248f741f189ea0b2c02581210201023603e859b004a0234142859b0a5e0f2c26d839902ba055c1d0836883b7083c0d3827503ed05c635b8f310c3e05c49dc40fd85b6568201bc629006d01d620d862c806f01d401b81f10022076c01482b9035a06a4175832d064203f414c8335185e054411b94e1266107c601b81db0572094c0f6c0292289076e01b817580524b3201bc03703da00740ed817483db07b40088175006e076e0ed82cb04a644e20f6c03700ea06b40f892af25b2402c116911f003247849728291038e51840f692e6845b015c11a833683e300dc0ba81f1260201d400c8147264a4f4414882cb0402071c0cb83e1035a08ec1169659027606cc419938728a6407c21382cc847708dc04890c3185d08b6860837923f507c601b817500ea051c0ed93d105220b2c10081c7032e094c820914100a6024419e913b03e2596441f8435227d076e01b932482eb4b1c01bc03706ba01d40ba81db00220e720edc2cb28ca076c14881c7059606b430d81ed04a608b400e864b0c3608ec96d85172af64f0421795e7215508ee00e906523ce121c8ef422da1ca40ec89280530ac5076e00c839c82eb00dc1ae82cb00ea0fec0ba80130022094c875417580ea00dc1ae82cb02ea51941fd8291038e4f441008147035a0d0415481ed045a007432581db083e0f34029906683b7484c0ed9070845b12bc1e690ee83db4f4414882cb0d72180412e864b0c7e17f412684f90dc2009413e866708a105d601b835d059601d4a32801927a20804165814704a60b940ba822d03da014c010903c83db0f340f6422d8c0218fc895417580320b2c12982e527a208040a381ad02ea192c20f81eda2a641240edc33d083105d69e8829105961ae412e864b049a0bac0f686e1288e0cb4271866701fa114c228814f08e21a44096403786ba00dc95840b980e60fd405a403780ea0fec8eb82cb00ea519400c9113002658b400c8291038e00dc05c92b9079a1f2403881db106a18040ba92d2806f09441e687cb0f9208b43de8891106a08ec3ee8481084e00dcacc4481a0025964801437980a613921aed2eb259a01d41fd920506ba00840cb435d87f6051c90280190c16588c8a2427b884e3ffa05cc0210902443203ac35d00520d749e8822900ea4b841ae8291038e01d49e8820104f602e41bc805b217e44e40068ef70b9909ee963807586f209ec1ae93d1040206b4299857b0a6a14e41e290a927a20804006845b00ea364c1ce815f066a18b40c481548a730a449e8820105960bac30d832d01fa057c854807580b6116c03a909c8a6b15ec02d833d03e2364c42293a107fe134a299c14725de0d741bc827b028e432c14881c727a2080405c805b028e003477b852ba29212e600c92088837191c35c86390f36241c34f84b90cc6009c370427ba5620de41ae841b0522071c9e8827b059606b429284e302020cb40f1813d213601540068ef723ad14962bd9487116a19e484d441b828e4b421bcd2c106ba4f44100837925ba0cf420d852b0a4a004c8f9441b88363c1c295c05321710de60a3931c86bb0d741bc84eb857251921bcd325259a0de4275835d28ca0a8c97585278af60cf414793a310b64dd41ff831889d74b341bc835d28ca0a8c96f833d051e215c9af8847226a5a3400c91f486f34b341ae83792a0a071c114814725ea5a3490880210f664c4c22b819909d5148e0b58b6912550b161628225035513ae00c915089d3006489a4379828e4c821aed32506ba4c648638147085e116c450831926710d760a392d725924b0c84f845b00aa15ec0069384832f0de46a180a327b9051e0a3843f028e0df40a3802f032e06b40a386c706ba368c27484ce832f0d742758197028e06b43638da309d24baa287c5c72241065e0d681470d8e368c274807d1e4e3b7427785070a46016c29382dd0a1e45140088019032e05ac29c84e52409149e0d684e9266d148e0a38da3035a1b1c27493188a1f08d46c044eb828e0d740d686c71b464b34274c4f500960b2c37185fd17fe3b821aec14706ba0c440a384cf80fa4c221aec35d028e0c44254d319020e4cc21aec14706224b3219bd3d325c9051e19b814706b23bea0a3c337028e5a3c9754337866e0d740a38a61035a112c975435d866e0d7223ec3eb0c1e0d9e0c496b286bb051c96d835d028e06b4958810725d20d9c975435d828e0d7423e436786ce112a1aed2eb06ba4b7223ec147073a4ac223dc51522490e7697591210596094a1b3c7930d8219249e882cb0ee20884370875d0e56183a0a3c629028e00740d6839d08960d9c964913d0a624cb21f0c00d00123e721b3c629028e06b41b383e114c211ec2259505038e08a400e81170552453a23dc017035a0024114844b022e40b21f0c1ad14c208a4225943505ba4b521b3c147003a0e740a38367087613a400b847b08fa005c1e683e088fb183429882e488f706b423d439d94c2051a1b3c629028e0e7423e84a90b1218542cf83668953)) (q (ReplayFast.packedGroup 6 0x10c01b851f061a4b1c3e588a1117600dc03284e72582521c9684065a30e197c8c04043805a00dc021805180fa4ae2021d2b10a3e010c3e487cb106a216c45d8051257201c496392cf23064b2c1fd93af048a58bc8eb83350ae23d3c8894051a57218fc30092cc8087014416692c6806b475c1fd92c6805b00d47cf8035008600b4032843f201a014c01b851f0f92216c76e8507019e333c25186450555033e2ce90212046368c7c08e6b204901967ff8035808600b401b851f006a426c21f90a9084e019402d817f20ae3b7400c8507022a41a201ac043005a00dc28f803500a601962138edf133500d6021802d006e147c9588427006e10fc03292c108b61f2c4cd88a1110a141c84e84050ae200d2032c055064e460400c8edd00ca4752021c02d006e147c0748043019e3e547cb8f9b1f4e583c09982dd1f4201247d240cf9ffe403428f842f1142014c0f88363213a15c481387c910b60cf4b0c93af019e012481240cf9fa6033c81541f1a0360cf4aed96190555010e074802d006e010c0f890a90a3e42e41b190c50092432c11d90c8841f016c85c41f1a136010e10780e9005a00dc0218053084e147c217899b1142221428381f125b9010e01b851f00a6109c217899b1142221428381f1008600e498e4043806e010c8d0420f81d200b401b84270a3e0c343e5899b1142221428392c103e3116c84e85db0809045616d825481d300b401b851f022a03a40f88f971f4e576c7c5859b003253847c795c91f4107c608a80e9005a403401b851f0b36014c3e4885b0c9609cc199902f205a0b74a2940e9822a00b407490a90b36192c48a8273066611c486790cd2b320cf447e93ae81d300dc28f802d022a014c1078471084e03a44cd411580d600b2074c507169d01ae02f92cc80cb0b6c283825480bf192c24e402d80ca407401b806500be00b40358f9f006e3f1c273851f00a610bc6cc88bb110a09142b880e9080a1024680901481d3014c22b845b0a1a405a035d00d1f3e3f1c273851f00a610bc6cc88bb110a09142b8806b08120fec28f837b03e205dc15185492c120cda035cf21080a11c4035406580be00b403290bf006e147c21380e9085e22141188115080908c622d9314822b138c01f932481d342fc029831d041d019601b851f005a017c032811501d20a9485440e9884e414c8c58053085e116c4cd88a1110a03a42024115884e147c11884e7022a093413b8cff041e22ec4428245080a15c422b843d0a1a42f213bc05b02fe094600c9068849b109c27396770a121ce4029842f0e36083c45d88850ffe091420296690ae2115c21e89b90a1a3d32118d05b084e014c217820f133622ec450888501d2134c202857108ae10f4286919e81d3132c1ff84450721019601b806520b6109c029842f041e22ec44284710462138c07484d284631ce4342405fa58e00b47ff80372136109c779851f0462017c21384e72cee142439c851f061a33fc10788bb110a0914202843d1dd626e202fd18100aa116c02f87cb110a1012118d18300cb139c03240e9880a15c4035c4570899019621395a32ba611c422b95990f861012016c02d25c200b413b80370a3e0944032901c8073014c19e80391301019685f8427085e09f444293290073014c3e4885b2d561f7419e945312723c1c0d7803900ca03a403584048087109c2178919046100b60168277006e147c8c784e70086093421788bb054a0914807857b20110a96273842700a610bc10788bb110a0914202843d25b9010e01b851f201a0c0c854402d84ee00b401b851f00860a9427383411f3612347d3434189ce014c217958b1b3222141a0901b08b604bc20484048683576c24682ab9f6600647e742a59f8a3f247c6845b085e228418c4043806e147c02184e7054a432c28f848d21710a9621384e72cee14442848053085e07c438d820f1176221448c82a7054a1ffc12284052cd2116c22e83411eae26e2021c0370086415c82f805b091a15ec3e583ff2a79010e213803700a610bc107899b1142221448c82312342399c732845b08e6111402184048463014c3de87dd0f92216c19e94530e86260449c8f0705b20b5c11881af040a0aac01c943b2a0d0d7622d8318805b09dc01b802d1f3e147c3258fc709ce014c21781f10e36366445d8919054e0a943ff85090a220914b34857108aa11c47908423204e0d063e4885b067a514c2ba89390e860b64b3643379faa00647dd402d87f6147c01683032196576c8218321803241b2181c4e700a610bcb3e8302805b416c28f864b084e0fec029842f0bde083c442847108a2115422b8571080a138c01691ab0e360cf4aed87450d721102016c51f005a46c400c95db21bd09de96392b1213600dc8c184e704ee0c8480281491ff50c8601b851f084e0c343e58885080a116c960430d80aa4b0213bc0372306147c16684e700a209dc9cf82450ae23ffc181c7cb110a109c107844f08090b361fd91130032475a13ec05313020cf49944251806e468a126d0a5091a42b20f8c4e700a610bc38d898111761ffc19a8303048905262bd8084811b109c1794037806e0df4046414783e20522046c037011a051c0a492ea811b18a40a3808d2c9e5a34902408d811a004401b8147029209340bf92050c1613920a4c4f505960a4435e825d02920402126c0370a0a) (q (ReplayFast.packedGroup 6 0x545c7af950d0bc619c43a9852900490546428867100fe115c236956d03c215c40a881f1a9420b540f7c1b3106a4dd49be931883970ed420741c987d6087c48541b58c720bc43cd9388817f00d401b80bf035f00340079052817f00d401680bf0bee0696008903a817f014c0168035017e069401a92e1005a00d42fb81af0bde004489241af8f92142c01a92eb2cb24ba20d2c5f70022446a05fc035006e02fc8569053214e00e485240bf806a02fc3e588a125c24b741ae92ee81d30034007905c80d700340079054806b00b400b80e9006e00d4006800f20a100d60d2802d002603a40358034834b00b40d2801101d24b3435e92b925820ec488941a581d2426c07492cd006e4ae496391832582139c02a845b0a4a021475f848325a215c496785132595044600b802c81d300b400b80e9005a00dc0d285f7036903a60748111001a014c38d93870f9220d429087c126be139420b85f7006259ac14681af039210e20d7c1c7035e1ec40d341c98f7a126422040e9a15e03a408841c3808650c2074c417260e014c00680e8822304440168037038656ac0e480570022412a0e4c4e5002641ca0e1c02d067a17640dac011208504460888053001a105c0d8c0cf0e361f249c388350a42047e99a80492675044601b8111023e0696007905a823f00b408f805700b642fc85c83fb0022004c819411f819e432a088c03700a60444ad5833d0b6e176482680190775044620b80530222047c0acc0cf2671047e029811f019e4cd208fc053023e0f34067931d2cb24cea08fc05309ca116c2fb842f11420c642954115a61a01b48cb411180a617dc27285cd22710196a51806481831f2442287cb12320cf42bd839f094d02fe02d95d0817b1d940f2815880cb18e44fc87930b720edc08f84fc806301944c0402d8062403405f8031005a404c7ff80bd097a00dc28f9025040e04447db40bd806e147c8119015152a02f48108fb7095a00647e840bf806240340188fff005a00c480980bf006e147c03e901d07f63f4481395db00323eda05fc02d0062404c7cf807d006e407481390151f8e024e22d806d89ce01361b8831880630134958804d006200b495c809300da0fec01091d68127426c01b851f14c24b049678055079901b603e92c6809b00c401680370a3e013496d806d097a42a402980710f92211497592e9046e024c9cd406d809a42a40168031009a4b6c03692dd07da0074890406d952a4baa026c031006e147c036804d097a02fc03880c1106a1f2402b8111208502fe02984bd00e21f2441a81c300a61f244229333266e08dc1e380939272080419a80be809b00dc28f804d041e1f2441a809314c2030686281f12191024e54a8da3219a081c00e9046809b00dc28f8093022a014c3e4885b106a00dc530804d0c6218cc0d882dd040e030404393af036a0a8c0e38335046e06941379143044e517c90141b1a6364ccc99b80bd095a1102026ca6100a61f2441a80370386379c0264115806e147c54a8da30c76014c3e48835006e070c026c0530f96221498f91af08b601342738d9908e25aec202409380a601f401b851f0f9220d404981150c7e4c8c0f89326822b01f452f811505ba06d411b8de72655045603e8de72659024e03e8a95264901b601690af006200b401b851f00da014c01b851f012606c43e588bb2612465c9838245046e15c408a41b1806e147c074cda3079a4c2a049c43f260101b602980370f96228404984c901d246543f3857100da4662074c0530f9622ec04982450ae2132401b80e8822b10c47c040e9a61201b6036803e8127014c3e588a10f92216c01b809301d24c1c97c84ad08b647ac0268019076903a6363864f1b464c2497c930b0fce1dc42b093ae8127014c3e588a125ee4c0c3f3803f0ae201b6286804389b216f2018c02d008600c485480370a3e42bc03690cb2bb6024c82183fb0641024e038807d21825724010906a80db00dc82d80370a3e024c865807d2bb601b481f90bb2b920942049c63b0126191c86787cf003a4344103904a812701f485c806d867a016cb0789811e0e24e416c82d7054e097c1068c130b9600e6273848c8063010c01680370a3e024c01892db00fa014c01b87cb114200e48c6919306ba462a01cd2ef00fa4b84273848d25b900c601b851f01d200c401b91ab00a60cf4aed9619003a1222018c05300061ff43e588850f92211441a8039022a139c00e81c9127206c40da81ef051203c4079803100da10120e4c2352291045603e9328807301f4aed8039003a44e2049c0370a3e045496d8037231e4bbc029807100fa07240e58f0f1e164b8c04992e68397014c0e480030ffa1f2c45d87c911ce01c427382452cd215c400e81cb046e5af404992ec8397192c891823518f20e4a0e4c0710c7e10b430092f08127014c3e488e7108a20d411b9569078e1e1449c8db70392072c102867d0676024a08ac0370a3e03a408a807100fa080c99483fb00424822101c05300fa0cf401c9619127208dc01091fa83e308dc6b6411580e200dc8d58053006e0cf4b0c8939046e00848ad40e980a600dc28f930d019f1f2442d833d051e01964d88f068073014c3e588bb048a139c26885cf00061ff4b3488850f92245c42d833d28a600e42ba828f1e0e1d0c16c82d7085210ac15382030ddd010e84d802d00a2) (ReplayFast.packedGroup 6 0x109c17e9112825f03c4003805b0bee033c8a440f181e240147d681031ff903c600780f0825703b4035812b000e04bc00c8148825f016c06787c9052a12e2095c00f02550366076806b02c2006400780d9084e0bf4097911281b33ffc02d8363019e17dc1e680d882c3003c095812f02935a348eb412f801e016c21681b082573ffc078c05b019e409a076c06b018a03b400180112562003c00180f081db03b403540f18bee4482076c0032562016c0078003035a17dc38d87ff28ca541411482a31c8e448400780191b5e057c076850f0262478a03cc4771122228448f8b212c1501ae07892f9025600f4001803700d601e401a406b825600dc078806b215e03a4986812f2602139c0a4412f80aa1f2cb4e88a105b60b7484e91eb0d4a4c2a095c0f100064b6a094c62d2bc205ca078c12900064b740788129800618a401a40f18c5203c203cc217007e01e40e140f1800642a422d802d00064ac4008912108ee08d40cc8d1f07c501e610b820b078201e4a1840ef88ea0e2c78d40e9800600d201ec629007903662da8fbe807b03a406c8003006e5194a82822903b20b441c0803d00fd03a606c8003006e06b4a3286072a090366001803525d502fe00180be8017001c0058f98819b404c00290ae8007000c4ea80d906b20dd2038c0cd00e10366001854701b1037e1f586b50225036696680f103b6000c32486c9040a526c0b982d507ae046c2b880e901be541411481c701b21adca15845703dd03a6001864901e2076c364820502e6046c2cb835b29360eb43ae83a911ba04a406fc00301e203bc36481db040a05cc06f8037035a03a2094d5050452004406c84950d46198401e808281e34b3407895050006526c16a81c7006e147c778805b263103c69668037025e000c36481ad025203c4095817f006e0d1c00186c9041903c6001949b006e0d1c178862d034e071c078412fa59a04bca8281c728ca0ab41518229000600dc0d68e4707ae1ad414082752856115c0da8161035a526c1ad807f05aa0c140af81b3106a20049ba81650722147c079919c82cb4df42b88d06825f000c0c88037035a04ac0bf80370006526c16a86c902520d1c09780df0c5a069c0e38ef0825f000c0c8949b05aa06b401b812b0bbe06e40d382010eae4512095c35b19e2517c0744129855a511c14e40f1a9360b541168ef081df076c67884c302e503a6678949b13920d6c2d782ad07560c1206fc35105de50b2061c7972711000e06182bb2a42000a061c0030186193410b897503b606ac1598f5302e605c41a6824729e1030e00181ad053502be1ab934313ca0e3a042c35702b5000e014800280e3065c9ee95050452192c00e807080074b340148003003a005c01b851f0bee4512038c1692c91000e04281970052000c0088037228a03a42fb400383c2037c06180df015e1f24042800300e2142c99a40df806e0d1c06f80ef010a000c094801d01e104a63e480710a164cc2078c07100ae014c07890490042059425740df8006037c04240f1803a411206fc63f0d8a1d62061c053219d02be00580071f4d02467e1800520a9000e01b800301de06a40d581c7040202bc12980c320ba024409740c38186411c048914a818700649988091025502be00181ab040200dc1a380c30a0202140d6959f015e411c0298f07066a0a64a2382ea815f06a4131801929c24fd4057853f05d610cc197856f0b2a0db2001c037234e037c01b83470bee000c8a583f9208d000e07780df006e0d1c151801900060fe486340038252014c00187fd09ce03c48148131241504be01b91ac825742cc273920512ba408a094cfa12162052c83740df83c2021409485f7055a0acc8a2820327ea123c1f584610312037a094c00b000e3e7a077c029036902160ba8029006e06d40428129030600748cf9135001e015c11a8f7512721c6c45d83350ffe09140108571002e056c0f480ee825302140da81e1003a139c007848d0bee4542042c1b5010a4c640f084e7001e04a424693128253003c273805b035a1f2c24687c91176142c2d5950528ca08a499e933f055a4fac362812b03c502160da8037010a467c01b81b5010a147497e822d217a17bcb5587c9263e596c9a988450d8a47d418a84e8810b00dc8d384e7001e081c98990cf1f063e14217845b010a2214202857300b617bc0978d992cb604a2103c00f0071076e15693a8836b030c992412b85660ab40da81c881871b2c095820501860d5c2f989e5107a076c1f540c3818600a426740c38b0605d4014812b045a081c01b91a726324cdc06191450022408c71e80192409081e014812b0d9600dc074822d040e083621b9330840f1b2ca74420585660d12101c22127d5037e1f580df049e02c20f8c07d215d078601b91a682e70fac316890a82571b2c095835704264e949a196c103b60ea41f5412b805204ac9664151801e17da095c12b00fa065a095c029006e04ac00880130bae07842b8950528ca08a40e381d703b200f415983eb01060d3c22b81f0825700a401b8151293627241b58f270b3a3b746d1812b2aba4e742a8415182a200a403e8037053e0acc1568203043e0fac0d380d11b5e09d40b993eb02fa07840a7841101610786b5181e084070a7c15681ad07ae078ca82415180fa00a401b81ad053e0acca828229038e391c141828102a2)))) (q (q (ReplayFast.packedGroup 6 0xefc0c0871702ce14ea0bac3c327a24512063d4110c5a05d40d340b3818e44e40599695228902ce0d880b3225506c63239406832b44ac0e091390167451c0598515002a3edc06fd4cd07cd02ce271803f2289020e04380de80bf45140d881d9078500ce02f86bd0006442412181470a3e00cc7db807d22561ef49b0807d084e0ed42054033806613b40019109003e01f435e805f0c52051c0bf81b32a0a519411481bb037a1b7436d95730ea606fc89081e1228d00ce0019109003e01f435e824300be18a406381470a3e1374283819503c605fca8282290106071c05981b30396221c3ed803300b6551c86b8fad26f6438a019d0db1f6600cc87341e38f7a4d840e5912d2236033c88641958d7a137428395ef0ae201f400191090486017c31481470a3e13c422b819508d605fc3e087bd11364d8422281cb224d065635e846f032a541436f81bd0cba0fba0f0cfb7084e43ac86e851b05be09520edc003221244840ecc87505ea075e17681eb07e5073e16f88028393014c00280ce836f06dc1d3833f0e4d070e16285228367038c88640c7836207040e181b3018d070e1889144836b0a448a241b3879206c688481af800600aa0d6c1a90356089c19f41a58f6e223c924419989c600fc8be419786520cb40d4419199de0cc425040898006022205dc0bb2441060e36381832ab6137a0c1c6c709be3744aae81ce82eb0cfc3168c6082e319cc00091f300aa41b40628192800300048f9836323ad05a600d817e82cb4ec49c5414d826a04440a4c00303260d0c0154135820e0362082c2870211022e31986312d05018e0a48003026a18ec31c86330c6249c49269263029a49640b2923100c60414939808b2481059602d815182d217ba0a6c0030056498c31d924d0c7a10ec04482b129c2099c939839b246105260a481350c7218f40a6921f0c66138c273917905960a442fe825d0baa076439a414d8c7a05240b2814d02a205a42d588b311764d847ba83e7221200447fa416987fa100c04a41658c7618f494b414d829a18f40b0c629243d054631c863d254d053631e9288829318f494e41358c7a04ce937812f80064a92095c47512e504a6326821d03f6029a08bc059270615a208ac0db243d04460019230821300dc083c00301e300740154037806e0362074c02b001209b2071c05b00ae449a06cc003249902fe0b581270b3611fa01bc03700cb000c920404d82d6004400c8484807b027c069810902ad00e615e85fe806f000c0d6800704ce06b40018193006e00e402d802b24c6596c22c40398092038a01bc05b0d7e000c0c98647006e00fc3b884e300ca0c5c01c80bf24c500e6007865b07fa02548b4403780b6000c01b8039009a00f405fc5ef24e1013600194f9032500f600192628073003c201840122d201348b9403780b6000c0c9802b009245ac9388459006b000c0158e3d00223f92016c0110a3d001e9378003800e01c40014021a5c24b6c806814b23c5000e3148039000600d4010803701b1008601e8021000e000c01680df0b3e021e30483a71f0100860078087000600b401080bf2556425495a92af09ce14546cc80110a99037eb3d81288043021c001802d000e00f435e8020810f000c003802d007a59649588037000606bc00185f7010e105c0d240878022448a010c01309c1001e0038021006e4672010c087002e03a401b80c5000e03c4b46801d0a3e00848ab85f721a5021e0749465054606b401b80c5000e00f406f80f1010e46ac8d185272305021e0788037000e06b401e80e901be54140e380c50222041c0248115010e20c49af91ab230604d486e4107806e001c07480c5232e00dc8c181072349045601b80072351044600c80f1006e001c074968d22b103a631480e901e300dc00380d98006463a035c35502e5001e3148007258203c401b806b01b254140e380170a3e0aa4b46802100d6001c00e90e681e30364a8281c7006e000c0358017000e147c956801d0552447206cc06b0073000c0884007800601ac203800700b6016406c80c500424ac4b46836e800f01ac00b807d007a06b406c80c528ca541406f82a3038e00e407880070f923bdc42d828f0042040e904833d23ad03c680e8fff0a4e409a01cc07d000600dc28f92e1256200e497740d9800601ac00b8629005901ae03582290206045c06c931b00d6036406292c100d603640818115035a00f406f94f900324c7418480f081bf037c0764115ad1a47ca081c00301b24b72078c0d902a244ca06cc03d00d603640d680ed007a01ac06c81ad01bf193c35d877128ca541406f82c70582075c0a681c881db19243b894652a0a08a4076866b05820ce2076c6490ee2541411485f90cd6075c35b40df8c9e1dc4a329505045219ac16086b503c5036603580c501be036407680f1257a054489640f1a256190c95c40df80d6031406c806b01da037c0088019006e5a348f691f123a6147c09940df81b203b40358103002200f401b81ad28ca541432382c70582391c1eb80df08ae4ae402d80f1022a4c12081c0d901da01ac00c968d0452045c0fb40d980d6031406c812f02564b449638103222504be01e86bd01b203b4035812b2a0a08a40e38117259e012496583d1222504ae06c80ed0006016c00785f7065600c2078c00f019d036600880d901da04ac0788007025e) (q (ReplayFast.packedGroup 6 0x2ae026808501a2028c008803d0b760f642d082c5275611f2042c16b010901fe0268011007a05ac30f862501a6020400c84b51a4e01fc27d8543281a0a42051c04d02d602ac2ca80a308c60c6a051c0a301570134020803902d6055c0e180a5815a568a051c04d0036000c2c583f10842028616592a480ff05ac03f804d057e087c0c4826101610216114807e809b013400a816b296a04ba026c16b0452541433b80a680831cfc0508a970082170410e87b2808301340508a97008202dc1a983490a8600f40b5821d014e36bc1f583e90586029427d841d02ad010610e803d0142150c0b58041152e55f40268085029e13ec16580db058603cc09440418142150c54b8085009a00f40b58011002a0b8c09283530082053c27d82c307d6084406b40a1809a00f405580a1002204c40a085ad05c6028c09240b7807a24acb5985b9061d028610e80a70f660fa4050821a815f18742e08d26815705ac06d801b2bf608540988c7e810b087400980a70f660fa400c821a809b533c02681530f8901361f496b303ea11a43d9403d807205ac01e843f0b3602fc093892b02ae00441d282c9015a1e4201ec16b009a13cc2778085007a0204055818b0ea502ae0b5804d09e613bc042803d010201fc00c801100725acc4eb815703f202c40fa83a30591021601580850006013427a92a481470844132408587860054063822907ae577a02fc0a709821eca026c0390146013402f816b152e012c0908485010a087409840a3818a021631582a3152e0ca4793807d007205ac04280a70f6604c408c845709825acc0ab82ff066a0e541bb83a70ae216442c384dd00960f5c13083f10c661b0c2488c7f027e000c00d80a32536241c046805b26fa22749c3828f251e3fc40959292811b4a0c94091c9251a02347f7408580720214114804c810b02143158a97065205ac05583c3003e068c10f80eb0aaa098431981c48157021401c862b06fe2a5c03e80250242012c0978490810b3c9c01c862b06fe148c2c88a9702d600ec0a18753010100e614384eb027a00e404280b702d102160b5817106ae021405796b30bd236fca928211043202acaa883af05d20faa0b8c039027a13ac143816982d24a6c084922c82d313ac0b58d4308d20204051802a823304640b580a70262027c63f940307ae56fa01cc039027a13ac90f414f8c3a18542d08386807300e41438109087602bc0a782bd09d648d20b3c18f0022349a0a7c16b029e150c1898209053a0c8c1f584eb045636bc015414f82d61b2435f8125052e0d3c31585430ace13ec309861f0b7217046918d79010104960b5892b2d6617a42d0861d0b7216ec54b8081023200ec69340af82d608f41ab80852d6617a42d085b90b762a5c31587b306520ad410880af07d618d4130888e807313ac05b8287021200e491a40b78d9605ac10480b7024904f627580da809b18ac54b8329009a1244a0d83770d3504c601d80a681e7194c9de81fd069208fa02fc49102d618ac54b83d306ee559409e805e81530cd40ad815d02be05dc054828904f1037e27380f2816f0c4c2818357055e133434d40b380ae054204bc57b06e501d6008910880bf056c29b81548083184c2dc83868067064c90c402785660aec3628223036e0a82000c023000200548a283c300be00ca000c001225500160eb88748003101c0ca9139004e0f0c8a280010c8258843008015000a05fcb27954721ba450c27395b3003e05c2002d1450002190430083c32c420054013854b0166076a000c3c30c52101c0138195002a45141e18001000a01c4b27963f0a3e01048a0911f019e4442020c407016611ec0f140058786009c00a8407032a000403a80050082192c04b82e50f9602dc067830b22a502de2f79118812f009c2038195000201d4002913b2282444489f833d012e007c874404185ca02cc89d90411f6a010489740b3816644dc067910e816702cc7df80c9229902ce067825b222901d60f683c2800b00547d7911f2076001473c95bb003e4392000c407004e06541e1807500e2450c00f8001229244c4b30913880eb410c02991128083116c0954027a28a0f0c01380150c8e0e2402082a30576007ca778fb721ba451c89c912121d604c428c81ce80830f0c02080b300ea0e240138023002a44ac7db90dd228e44e4273851501bd01d60e98075035502ce1e1804103a6092c31681ab07860104125833f058e4512020c041078618f405981c504824e3c0d483eb05824512059c3c300824e3c0d3944704420faa020c3c32a0a009c31e83d3049607141d583a10b5d009e1e180c7078606d431e864705c20f0c31e801502ea08a40d182170496007c01180b30c8e059c013869f0d420e9c1d683b308e20a640ae8571016e447c88d8041224902de17280b70302444c25780531eda410205bcfb1225a40f40e4910c804f0f0c011801f02ea068c0b3863d002a08a41728217049602cc3598663004e02dc0dc83ad120e11c40a78169036244a488d912d224e030488641b185ca06020a7c75909161b3437384f709f20fc205bc1750cca008c1e1801f0346059c0598647029e0e9c1c68451016d053e31e83c3049605d40d19411003e08a400a94090cca008c17282170c8e241c238814f08a605a48958181aa8e3c820a7c14f28dd059e12586470c7a0be43cd89070d3e) (ReplayFast.packedGroup 6 0x1f2c450845b00c101ae94d80432212423c90f9675033a003401e84770ae23a32021d08f243e59d40ce929b007a101c32480430992116c95286bb007e1dc40348291059613dc11386e100ee0d540c4808702aa1d744fd857101ee1e5c1d6842529560512027c34b00d5010e94e8311254900f6324804f0b32013c0118085009e008c01e92a50896487a01ec04f0046487c027863b00f601f4045803f011a01a4021822103ba00f435b408dab46167c0e6408b809e008c952407b809e008c0208033011618ec05d80ed00f5022e0278023010b379c952407b806608a4a3293ab2a060b42027d29700f6013c98484ff0075013e02784ff261101ee06d803300f619240638355010202140d581c1011602343638f2707920c9405e408d818e0d54040941103821cc40d583db08664bf4180801f02b6063429f80f501f615bc142408580f60212045c59f25f90216063835501020214045859f2631022e1aa875f07660572042c6672ba64c62040d411018e192435d803f0ee20b2c27b808080f7192421d807b01b64c2435d803f0ee200ec0639411059613dc1aa80818dc205bc3ae403b81b6192435d8771007e07fc110822900860774677862d0c1e021c3ae858d0f2e1e6401d813680f710ec027c04f00ba01ec06d93d1261101fe360864105f2030a03dc07b01b601a4984407b87920432034c03f28624f44021404f809e42bc32480db2a0a4eac0e8860f2612019e35d87710322135c3ae87991e61013e857804d808200cc06d94310c92519433793ab0eee0b42023c6490ee20fbc7c086090bda1c2c08787530115002e0058090808b5044307404180820d6c77d80db16ea08f4143921f021248d2020c649008a2724a4d831f047a151c364835b009e036c02681df0eba0eb4020804706fe125c13f82d303ba010c01f40478cde19ac25f93648083526c324835b0d92272418f804f03be1d741d680db00820c1402380131392526c18f822b0032039cab282d280832724a4d831f0456013c36480410f26039c03382d280830d6c4e4949b063e192402780db0d9201a41f5838300824f5a034c31f0c920f7c169877100821f3a027ccf11392526c18f804f285e017e316833f034d013e4ea812e809b192402289c929360c7c364835b1f021d943b1811b052614043ba877705a605cc316804d163e54140ae816d04ea0a042fa811302fa1d4c02f82f7009e1c3c5308989086615ba02fc5f51392526c18f85470d92079418288dd0132006424a404d86b6056a022c6c906b603942ce81830ec50106023870d0eb900f630f803b8c4a13f201cd2831fde47244ae9286806700e4020803b014e017c022807b0066150c03481312d660e5c06e803d07aa02aa01ec0330076150c09880a702d601a402f803900820114b59839701ba0064164403380f6011401d805f0f66029c0208039010216ec1f885e92d6617441ca83d7006604c405580dc806705ac02280390082020401d805f00f61ecc2dd83f10bd25acc1ca8555009a17441bb82cf0b2a029c173803d152e04b436a807f003a02142558032810b04b4031803280f7108403d8081808a010401c892b06ee148a03dc03d007601143d9846908390116026803b00be1ecc02285bb0b2e0212034c03b00be1ecc053862b0a8610842e0813107e2062c0c380dd07ca500a022c04d005605ac0ab803b013e029a01dc041007201141e9803b12560d54291403b809a011403485e90bca5acc1d1803b00f602c4015403b808a01a42f496b3066a178c2f386150c2e15c4050804d008205ac2aa83d5007a00e404080a3014a02342a180ab00763542055c011294d0236271820101b60a8ca0d80f90db604b438b802b0022023494d80ab02124e8c92b408d81b602340568110811b036c718808d00b63c1a056c1092a724e8c421813b270e0a2a055d2ad257e4adc9cb92c4814b05ac052406982d601a430e861f0b7216ec052ca97010200ec0b58d2700323542051c01d002e3542034c0a1008a0f4c03483550c925acc1d980a30d76502a051c3d507a6013401e8039059e16a2050c04d008a0f5401c816b299e11a46a1858b0b2a020413884bb00760fc454b854309ee506a03fc04d005501a6020803d007216842914045809a00ac00c816b00d2055c020801100725acc164858d007a01fc05080110c4a034c693808109f612d41618045016102860b5806902ae010400880392d660b242c685bf009a021605083f080d301340b5818b00d218740b384f924dd01a60c5803d009a01fc00e8041007205ac04280a50146059c1f880d309f6020416184b5097e011404c803381b600cc034811d032603fc8dc923b01d212b204cc64f0131028e042804d0143058c937409980c61a82042c18b007a00e403f837f0082148c2d080ad1a8501fe0088041007205ac3158543084201fc27c801928122bd41ee809906be5acc05b818b0d0d01fe937804d82d6013403f81570312021410f82bf032e150a042c07f125605ac0268157031201040088039030a0b241a5803d0f6636bc9e880af07d60afc2d4407f809a000c03f93d100364a9203fc07f0bd25acc2cb804d0022000c020803902d608941af83d500360064050940880ff0134008816b00fe18742dc80191a4d01fe05587b3009a0214068807f014600f42d083f108420afc3078367043d))) (q (ReplayFast.packedGroup 6 0x2404387c111361ef49b08067006e4b04967845b1d0601249654047808e00b400380db00961af436381588097001c025807d09c1011e01680510d86011c003405180ce021c00380090f7a4d84967803781b6127ca8c82a329a609ea016c00f000e01f4016804b09c21af40298067259900b6007805300aa019c960400f801e019c84d400f801e00bc865400f801e001c06780da801f001c02b8038801301f400790af001201c402e4009800e002403e802d0036038a016c06700fa4adc00d8059036500260288009001e07c2004c00900ba001c0ea95048013001c00d8009010e152c01680070a961ef43f48007003601f49838037225500b603e92fb224e40441c2810b25fe00cc2ce80a9232900260048015000d0026016806700fa4aec003854b0ce601741e480cf0011017606d8006801f00bc007405180fa019c95c400f80ce003c028404b8d86011e3208758801f001c007812300a6017403e8025802a0334067400f80fa4c32003c087000e003c01280890006019c03e922b0056495402380910239009600780070006019c015809101a9003e90f807b001e021c01e80070c96423c0298025067a09cc48a8471019e0f3c2584025887e4aa2007c00f002200ac0388006801f001c038807d004a001c01e8067056e0352003c00f000e00f2007c07d000e0362004c07d262600b49874007810e001c007806700123fbc008804b002244240cf929a80974a6c884847700ce441c3e58891105e1054946400f800e00360338110800f00340018007005a064a006d2a52536016c00486bd005a0034077804b00ea3fda006c6bd2536016c006813908ea147c008910900f208e43f787cd04d207cc04e92a9066a05dc2ce815c801b003c00680688013021c0458133005a023402d809900121af407792a2811b019c08880672516109c0648475098a5664019888722ea1f6c9bd81c72a0a064a045c04524b1021e04591f30136027c000808f00ae023404f854b010e036c04780cf1fa2109c4cd850726f2482204fc09b011a01f4012409b8036473c00191be8133000c0c940918ca2123c48a408d811602349018091005a47d2048d1bf240a000c35e84d5239d023e03391d6811b01f48f586730326000c00a91ce8117023400a843b00ce024404591d9005a476a045c091011e0234045843b00b6033c901802d07924842048c08d010e024402d80c91fa102460338fcd0192016400d90e2811f066c046c08b0006473a045c0870876019c06a802d2385021e03e91ea810b0064015407f802200aa03dc0672511012e7ba8078805b00b4014802d0096041408a402d871200b40019291005a01fc0258003005e4aa403d800f2c1e473ca7c82df254d01ee0168003028e45e2016c07f0096036c03d921f0056016c01691bf05b6514c017927280f7042490b404b80f60e24025407b8006019c03d407fa4b20e24022407b87124a22025c06702224852016c07d10aa216c9b093750f9203a4016804b10ee141c2b8840d07ee4df2033c06b000605e4920806b000600ac042819304920fa4033802d0ca601ec0249081094a49c2033c03300d6000c0158011010a064c9dd824900f649bc02490811fca21dc02a845b084e1d54221847100cd01ee03d807e810b01ac041c0030245020623b841480ff00ec035407b80d6000c233407785da0a82035c62901b60582034d091006645ea033c6a31c3e054c058404f87aa01fa026c1490269011eae48108808b000c94d404380524a92020c0db243100fe03e92da807b01f494b403b8006496201cc01b000100de02d823908f2095c08b958f013500d60018037245100be01a801d005d00d60d7802f080e00f2017c03b008200fc21f802f00724a42017c03f1e4e00bc21f8003035e053406c80d50032010c12c800324de46fc02484f522d600d493840439dba3c9c2ad859d0066011c0c1955d13f2150201fc03b007e036494b403f808600ec02280392b4611c4ae9846108ca575c2cf8649009a00fc3049467011e4a7427184f70d2a17c4ac6837b093606148e740458076010494840438006064c031852c807700ec27f804c8077036c021804d03fe01a401d8221008a0202026d26f00064a9400f926f00060104975803d254a0134b3a92cd0c92481400d9407228a4cdc02b804f066a183c0e98306809f013c98c95a3060211c40bb8f18809f146c9b884770ae25a9c78c404d844207440d34043808200cc114950528ca0f6c02693ab03a2183c02182d100365592021d50503a208a4324806680734a6c02180330e7e00e49528f81066a01ac04180112b4a441c027406ba54a00e47c083350e7e00cc28f8361009f26041519465243d00e695280330b3a06642c685710e7e00f420386bb007e1dc427e85650dc20a8c01c804f22ee003c03591cd00320684884406b84d63a347f9847700e900e602d91070022006401c404f806616740cc857109a622d444d803d088a111c22b8477286244241148011003238c4ac591b2808f00fc76e84ed008d010e021908f243e59d40ce929b007a013c95286bb0ee201a404382270c5a0b0437080770351013e22d800d1dba141c68591090022266c2138ff48087423c021929b0ae216740cc909d113a4e7c269929c80874a6c0219109211e487cb3a819d00d601ec22483c5009e3e04952407b807a) (q (ReplayFast.packedGroup 6 0xbec0109158802f0034002800b003a005428f842707ea3dd44508061203a007400a800b084e147c4f8800d00ae054425b90250c8200b2007c001001e0bec0068005266e02cc992400f801a015c015965b240900260048027001d001e00880030036001a009c0230005001e00e80150002001c4368cef0049001e00e8015002e21d40098023000e002c000851f003e0062003c00500c607141258049000d006600680050002002c7ba889100ae40849918a3f07ce0ed420993328027004c00681c7002e21d40008057003a005428f84070032007c8108427147e02d41da80712189007e002800d1eea22442038689098e27c425b901c8033005c00082430d76003400c8005080e21d402b801d002a147c00f8029019e00c40819329096656ea00bc001003a00540198017004b147c0178024806700d4019801d002a000428f804f004900d601380338046003e00e8015001d006e00d8002801f002c01595a9266e003c04a402b800a4c92014c0050042463a00ec015003e0072012c00d00ae0564975401d803a00cc00d80010a96504401293d105960804a04815f0052003402b87c10fc6403403790a8805300949e882010522071c019801b000200bc2a5800d00ae033c86580b9204d0096006801b0002015c017854b004a05640064025a5d6007615c8024802f21b40d682b300bd004e011800a8007004401580032536004c002800d00064a9494e801722f2139c00e845708b6423c014822928ca4a44a1882a30aee4aa200bc00d000a000c94e805b2c9e0b2c84782eb08b6065c080802f09c6025c9544013801a0014001929b00b6005c005929d2cb6004c8e7401d800a003494e806d003900ae008802b001a000c9528071008a423c0298029019e4a42015c0110006007601792a8802304540029263001a004408483fb007d004692c802b003a00442ac401d800a003400e810900b600bc03180c124e500760c980f1001500660f3800d801a00d400c801d00d60a1c001802b002e00f200ec03700d50066006806b000600d40158365007201ac001802b056200ec002806b0006498c0358003009a00ac9dd8335003a002c0208fed0af63da400c8fca808301ac001807e807301940354035801a00d4005810700d500d6002806b0006498c2138035007201ac001803f88b200aa01cc06b0006064c329802b0492145cac48165279603f40d2403580d6000c0c9802b05624962006d2310082007c0238043001600fc01a91d7001a257201ac01f008e010c005803f2306052c8eb400d808e48c496693d104020ffc01a800d0071011e7ff9231000600549444043804603c4020c003251100fe00292c6806b593c9664025809606b2005c0d9008200d4857802500a20a1c00592f9005e4c2422d92db007e010c9868093232d010e01f93d1040257dc9864035800a4c0400592f9006600d400d8015007e016c021819107ae08a4a328c7f0546147c0af871b0ffe037c8cb4043808600d400d80152a0a51940e99616808700a4984403f807e4ae2005c03f2572002c012d30900524b6a005c0030016014c02b8071008e40f2005c02f261a0cf400580e10086147c018400b80860094038800b0006015402390d900ae033c017919a804b000c019929726124f441008291038e00a4021801b004a44ac80380b921450156984802923110146002930080970bb41a78298804b0a1c01f800100e2015c0178024809318b4a8f404780364a5a021c0d9002a4a5a01fc0d900d500f600d803d007e010c948403f822a00f601e800301b2064c9dd8357248100f60848110806f000c7f2402781b60bd401383bc805b409481090150ca21f3c81140078496001a012c0db25724b6c012930c801b01cc84d40098052036a003c01b078618f419f956f07d500160168009000e00a40028105243d00260028007020a00b49524005801a019c9448007000a1b2c1214005801a01ec01b8193000e00240338005259900de041803d005b036c00386cb005a0d3c03b402d800e1b2c102886d00bd002617a9399004e036a003c007001201f4016803580064a5a016c0090245001e003803f001300b40048007803e001a004c02d00ce00d4004802b000601c48848045006e4a22022c003046500de001807100ce032c01780cf255100d60168035008a000c95286bd001244240cf83b0806b00b40428006805b4bac016803507124ba201ac07d00ce00d4948402d80fa019c01a9291005a192c24e92ea805b4b7401680670ce6035401b822900360f6c000900d02f6117a01bd0a90926109c00a900c805b019c958400fa046109c98440098032001e003800901b6003c00d800100e2019c01b804705fa4b04007800701b601c400d8001005a011c37480570091011e0cd8006806f001c00a854b005a001c00480db002a003c00d800100e2019c117827b00b60202016c0070012036c007801b010e005401680370a3601c4a3280010546512411782f2806f001c00d9147000e002406d8015005a019c81292cf084e015c344804a805b152c003400f800e066c0238009010e00b43de93610f92216c007800701b600dc02882df093e5464a2982a329a600bc2594051806e001c00480db0f82226c024931b08b63a0c025d3330792033c99d4049800e002406d864114be00540679027263a032408f4037800e) (ReplayFast.packedGroup 2 0x22000c00d80070026002c004800f0002001400682d5002e002c02b801d002a147c3e482fd10b60064970800d000a514c01793288033003400582d5003a005428f95bb02a20064a29801f0c820bec35c875923e5007e017933a8033005400e92ed000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38865 : (runProg 6 (evenMask 217) (s38865,get4 s38865 0) p38865).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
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
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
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
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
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
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 60] [15] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 60] [63] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 57] [63] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h34 h50 h66 h67 h77 h98 h116 h118
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u50 (R u49 (R u34 Z2525 34) 49) 50)
  have u54 := (R u50 (R u49 (R u34 Z2528 34) 49) 50)
  have u58 := (R u50 (R u49 (R u34 Z2530 34) 49) 50)
  have u18 := (R u50 (R u49 (R u34 Z2532 34) 49) 50)
  have good : Claims4 f s38865 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3418,Z6825,(R u1 Z4 1)⟩,⟨Z1095,Z4927,Z7382,Z1095⟩,⟨(R u50 (R u34 Z1731 34) 50),Z5454,(R u50 (R u34 Z1731 34) 50),(R u50 (R u34 Z1731 34) 50)⟩,⟨(R u48 Z2461 48),Z6076,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z3620,(R (R (R Z6953 u18 18) u52 52) u116 116),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1244 96),Z5027,Z7567,(R u96 Z1244 96)⟩,⟨Z2004,Z5587,Z2004,Z2004⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z6270 u52 52) u116 116),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z3857,(R (R Z7092 u18 18) u58 58),(R (R Z509 u66 66) u73 73)⟩,⟨Z1409,Z5158,(R (R Z7776 u52 52) u116 116),Z1409⟩,⟨(R Z2186 u98 98),Z5696,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z3032,Z6488,Z3032,Z3032⟩⟩,⟨⟨(R Z748 u13 13),Z4799,Z7230,(R Z748 u13 13)⟩,⟨(R u96 Z1557 96),Z5320,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2319 u13 13),Z5831,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3207,(R Z6704 u58 58),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z3458,(R (R Z6870 u52 52) u116 116),(R u67 (R u65 Z129 65) 67)⟩,⟨(R u118 Z1134 118),Z4953,(R Z7497 u18 18),(R u118 Z1134 118)⟩,⟨Z1818,Z5481,Z1818,Z1818⟩,⟨(R u112 Z2479 112),Z6122,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R u67 Z332 67),Z3670,Z6980,(R u67 Z332 67)⟩,⟨(R (R Z1306 u73 73) u81 81),Z5064,Z7616,(R (R Z1306 u73 73) u81 81)⟩,⟨(R u48 Z2032 48),Z5616,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2836,(R Z6359 u18 18),Z2836,Z2836⟩⟩,⟨⟨(R u67 Z547 67),Z3876,(R (R Z7122 u52 52) u116 116),(R u67 Z547 67)⟩,⟨(R u96 Z1444 96),Z5191,(R Z7816 u58 58),(R u96 Z1444 96)⟩,⟨Z2212,Z5727,Z2212,Z2212⟩,⟨(R (R Z3073 u52 52) u58 58),Z6532,(R (R Z3073 u52 52) u58 58),(R (R Z3073 u52 52) u58 58)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4829,Z7271,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1599 96),Z5354,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2342,Z5865,Z2342,Z2342⟩,⟨Z3260,Z6727,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),Z3521,Z6894,(R u67 Z175 67)⟩,⟨Z1181,Z4975,(R (R (R Z7516 u18 18) u52 52) u116 116),Z1181⟩,⟨(R Z1893 u33 33),Z5529,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u113 Z2616 113),(R Z6160 u58 58),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z366,Z3715,Z7018,Z366⟩,⟨Z1348,Z5096,(R (R Z7661 u52 52) u116 116),Z1348⟩,⟨(R u112 Z2071 112),Z5649,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2930 113),Z6413,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z605,Z4738,Z7157,Z605⟩,⟨(R Z1489 u13 13),Z5238,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨Z2240,Z5762,Z2240,Z2240⟩,⟨Z3121,Z6602,Z3121,Z3121⟩⟩,⟨⟨Z980,Z4867,(R Z7316 u18 18),Z980⟩,⟨(R u32 Z1633 32),Z5390,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2385 112),(R Z5974 u18 18),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3321,(R Z6750 u18 18),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z251,Z3566,(R Z6918 u18 18),Z251⟩,⟨(R u32 Z1206 32),Z5004,(R Z7545 u18 18),(R u32 Z1206 32)⟩,⟨(R u118 Z1953 118),Z5560,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u118 Z2774 118),(R Z6224 u58 58),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z459,Z3821,(R Z7054 u18 18),Z459⟩,⟨Z1380,Z5127,(R (R Z7712 u52 52) u116 116),Z1380⟩,⟨(R (R Z2135 u73 73) u97 97),Z5672,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R Z2994 u114 114),Z6450,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R Z692 u13 13),Z4769,(R Z7203 u18 18),(R Z692 u13 13)⟩,⟨Z1519,Z5283,Z1519,Z1519⟩,⟨(R u112 Z2275 112),Z5801,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3155,(R Z6641 u58 58),Z3155,Z3155⟩⟩,⟨⟨(R Z1039 u116 116),Z4907,Z7346,(R Z1039 u116 116)⟩,⟨(R u96 Z1650 96),Z5432,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2411 48),Z6032,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3372,(R Z6798 u18 18),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3430,Z6831,(R u34 (R u1 Z39 1) 34)⟩,⟨(R (R Z1117 u18 18) u54 54),Z4933,(R (R Z7387 u52 52) u116 116),(R (R Z1117 u18 18) u54 54)⟩,⟨Z1770,Z5464,Z1770,Z1770⟩,⟨(R u48 Z2465 48),(R Z6090 u58 58),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z300,Z3644,(R Z6958 u18 18),Z300⟩,⟨Z1255,Z5036,(R (R Z7572 u52 52) u116 116),Z1255⟩,⟨Z2016,Z5592,Z2016,Z2016⟩,⟨Z2820,(R Z6284 u58 58),Z2820,Z2820⟩⟩,⟨⟨Z518,Z3861,(R (R Z7101 u52 52) u116 116),Z518⟩,⟨Z1413,Z5164,(R (R (R Z7784 u52 52) u58 58) u116 116),Z1413⟩,⟨Z2191,Z5703,Z2191,Z2191⟩,⟨Z3038,Z6502,Z3038,Z3038⟩⟩,⟨⟨(R u77 Z764 77),Z4805,Z7239,(R u77 Z764 77)⟩,⟨(R u96 Z1561 96),Z5331,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2329,Z5838,Z2329,Z2329⟩,⟨Z3228,Z6712,Z3228,Z3228⟩⟩⟩,⟨⟨⟨Z152,Z3464,(R Z6878 u58 58),Z152⟩,⟨(R u118 Z1140 118),Z4957,(R Z7501 u18 18),(R u118 Z1140 118)⟩,⟨(R u34 Z1831 34),Z5493,(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u112 Z2483 112),Z6133,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z336,Z3680,(R (R Z6986 u52 52) u116 116),Z336⟩,⟨(R Z1328 u18 18),Z5069,(R (R Z7622 u52 52) u116 116),(R Z1328 u18 18)⟩,⟨(R u48 Z2041 48),Z5620,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2840,(R Z6370 u18 18),Z2840,Z2840⟩⟩,⟨⟨Z557,Z3880,Z7138,Z557⟩,⟨(R u96 Z1451 96),Z5202,(R (R Z7822 u52 52) u116 116),(R u96 Z1451 96)⟩,⟨Z2219,Z5732,Z2219,Z2219⟩,⟨Z3081,Z6574,Z3081,Z3081⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z4840,(R (R Z7281 u52 52) u116 116),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1603 96),Z5363,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2351 48),Z5872,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6732,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z185,Z3528,Z6899,Z185⟩,⟨Z1190,Z4981,(R Z7521 u18 18),Z1190⟩,⟨Z1899,Z5535,Z1899,Z1899⟩,⟨(R u118 (R u113 Z2712 113) 118),Z6170,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨Z377,Z3735,(R (R Z7025 u52 52) u116 116),Z377⟩,⟨Z1352,Z5108,(R Z7670 u58 58),Z1352⟩,⟨Z2083,Z5656,Z2083,Z2083⟩,⟨(R u113 Z2937 113),Z6420,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z616,Z4743,(R (R Z7162 u52 52) u116 116),Z616⟩,⟨(R u77 Z1500 77),Z5249,(R u77 Z1500 77),(R u77 Z1500 77)⟩,⟨(R u48 Z2247 48),Z5772,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3132,Z6616,Z3132,Z3132⟩⟩,⟨⟨Z995,Z4875,Z7320,Z995⟩,⟨(R u32 Z1637 32),Z5403,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2389 112),Z5994,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3326,Z6763,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z262,Z3589,Z6924,Z262⟩,⟨(R u32 Z1215 32),Z5011,(R Z7550 u18 18),(R u32 Z1215 32)⟩,⟨(R u118 Z1960 118),Z5565,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u118 (R Z2781 u114 114) 118),Z6242,(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩⟩,⟨⟨Z475,Z3825,Z7061,Z475⟩,⟨Z1389,Z5132,(R (R Z7719 u52 52) u116 116),Z1389⟩,⟨(R u34 Z2154 34),Z5678,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨Z2999,Z6462,Z2999,Z2999⟩⟩,⟨⟨Z697,Z4774,(R Z7208 u18 18),Z697⟩,⟨(R u32 Z1523 32),Z5291,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2285 112),Z5810,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3168,Z6648,Z3168,Z3168⟩⟩,⟨⟨Z1044,Z4912,Z7352,Z1044⟩,⟨(R u96 Z1654 96),Z5436,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2431 112),Z6038,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3384,(R (R Z6803 u18 18) u58 58),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3436,Z6848,(R u67 (R u65 Z115 65) 67)⟩,⟨Z1124,Z4939,(R Z7396 u58 58),Z1124⟩,⟨Z1796,Z5468,Z1796,Z1796⟩,⟨(R u48 Z2471 48),Z6100,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z309,Z3651,Z6967,Z309⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5042,(R (R Z7582 u52 52) u116 116),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2022,Z5601,Z2022,Z2022⟩,⟨Z2827,(R Z6349 u18 18),Z2827,Z2827⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3868,Z7111,(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1420 32),Z5173,(R Z7794 u58 58),(R u32 Z1420 32)⟩,⟨Z2200,Z5710,Z2200,Z2200⟩,⟨Z3045,Z6508,Z3045,Z3045⟩⟩,⟨⟨Z777,Z4816,(R Z7245 u58 58),Z777⟩,⟨(R u32 Z1575 32),Z5342,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u77 Z2334 77),Z5846,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3236,(R Z6717 u18 18),Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z161,Z3501,Z6884,Z161⟩,⟨Z1149,Z4961,(R (R (R Z7506 u18 18) u52 52) u116 116),Z1149⟩,⟨(R Z1866 u98 98),Z5511,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u113 Z2511 113),Z6140,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z350 u69 69),Z3697,Z7005,(R Z350 u69 69)⟩,⟨Z1337,Z5079,(R (R Z7637 u52 52) u116 116),Z1337⟩,⟨(R u48 Z2048 48),Z5632,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z2866 u52 52) u54 54),(R (R (R Z6380 u18 18) u52 52) u116 116),(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩⟩,⟨⟨Z567,Z3884,(R (R Z7146 u52 52) u116 116),Z567⟩,⟨(R u96 Z1458 96),Z5223,(R (R (R Z7837 u52 52) u58 58) u116 116),(R u96 Z1458 96)⟩,⟨Z2229,Z5741,Z2229,Z2229⟩,⟨(R Z3100 u116 116),(R (R Z6580 u52 52) u116 116),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4848,(R Z7291 u58 58),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1607 96),Z5376,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2361 48),Z5938,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6739,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3536,Z6905,(R u1 Z195 1)⟩,⟨Z1195,Z4990,(R (R Z7536 u18 18) u58 58),Z1195⟩,⟨(R (R Z1920 u69 69) u97 97),Z5542,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u113 Z2719 113),Z6198,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z382,Z3758,Z7036,Z382⟩,⟨Z1356,Z5116,(R (R Z7677 u52 52) u116 116),Z1356⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5661,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2975,(R (R Z6428 u52 52) u116 116),Z2975,Z2975⟩⟩,⟨⟨(R u77 Z654 77),Z4750,(R Z7171 u58 58),(R u77 Z654 77)⟩,⟨Z1505,Z5256,Z1505,Z1505⟩,⟨(R u48 Z2254 48),Z5782,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3138,Z6622,Z3138,Z3138⟩⟩,⟨⟨Z1016,Z4887,Z7330,Z1016⟩,⟨(R u32 Z1642 32),Z5418,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2403 48),Z6004,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3333,(R (R Z6773 u52 52) u116 116),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z269,Z3596,Z6930,Z269⟩,⟨(R u32 Z1221 32),Z5015,(R (R (R Z7555 u18 18) u52 52) u116 116),(R u32 Z1221 32)⟩,⟨Z1977,Z5574,Z1977,Z1977⟩,⟨(R u118 (R Z2786 u114 114) 118),Z6252,(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨(R Z483 u9 9),Z3829,(R Z7082 u18 18),(R Z483 u9 9)⟩,⟨Z1399,Z5141,(R Z7727 u58 58),Z1399⟩,⟨Z2168,Z5684,Z2168,Z2168⟩,⟨Z3018,Z6468,Z3018,Z3018⟩⟩,⟨⟨(R u77 Z705 77),Z4779,(R Z7213 u18 18),(R u77 Z705 77)⟩,⟨(R u32 Z1533 32),Z5301,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2295,Z5822,Z2295,Z2295⟩,⟨(R u118 Z3189 118),(R (R (R Z6664 u52 52) u58 58) u116 116),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R (R Z1067 u17 17) u53 53),Z4917,Z7369,(R (R Z1067 u17 17) u53 53)⟩,⟨(R u96 Z1658 96),Z5440,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2435 112),Z6050,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3392,Z6807,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3452,Z6861,(R u67 (R u65 Z125 65) 67)⟩,⟨Z1129,Z4945,(R Z7492 u18 18),Z1129⟩,⟨(R u67 Z1809 67),Z5474,(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R u112 Z2475 112),(R Z6113 u18 18),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R Z321 u3 3),Z3663,Z6974,(R Z321 u3 3)⟩,⟨(R (R Z1301 u73 73) u81 81),Z5056,Z7603,(R (R Z1301 u73 73) u81 81)⟩,⟨Z2027,Z5610,Z2027,Z2027⟩,⟨Z2832,(R Z6355 u18 18),Z2832,Z2832⟩⟩,⟨⟨(R u67 Z543 67),Z3872,Z7116,(R u67 Z543 67)⟩,⟨(R u32 Z1430 32),Z5181,(R (R (R Z7805 u52 52) u58 58) u116 116),(R u32 Z1430 32)⟩,⟨Z2205,Z5718,Z2205,Z2205⟩,⟨Z3049,Z6520,Z3049,Z3049⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4820,(R Z7262 u58 58),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1579 32),Z5347,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2338,Z5856,Z2338,Z2338⟩,⟨Z3252,Z6722,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3510,Z6889,(R Z165 u3 3)⟩,⟨Z1164,Z4971,(R Z7511 u18 18),Z1164⟩,⟨(R (R Z1870 u98 98) u116 116),Z5523,(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨(R u113 Z2612 113),(R (R Z6148 u52 52) u116 116),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z357,Z3704,(R (R Z7010 u52 52) u116 116),Z357⟩,⟨Z1341,Z5089,(R (R Z7654 u52 52) u116 116),Z1341⟩,⟨(R u112 Z2064 112),Z5638,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2921 113),Z6402,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z590,Z4734,(R (R Z7152 u52 52) u116 116),Z590⟩,⟨Z1477,Z5231,(R (R (R Z7841 u52 52) u58 58) u116 116),Z1477⟩,⟨Z2236,Z5753,Z2236,Z2236⟩,⟨Z3105,(R Z6592 u58 58),Z3105,Z3105⟩⟩,⟨⟨Z969,Z4860,(R Z7311 u18 18),Z969⟩,⟨(R u32 Z1628 32),Z5383,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2375 112),Z5958,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3317,Z6744,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3559,Z6910,(R u1 Z207 1)⟩,⟨Z1199,Z4996,(R (R (R Z7540 u18 18) u52 52) u116 116),Z1199⟩,⟨(R u34 Z1929 34),Z5550,(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨(R u113 Z2726 113),(R (R Z6212 u52 52) u116 116),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z392,Z3762,Z7044,Z392⟩,⟨Z1371,Z5121,Z7698,Z1371⟩,⟨(R Z2130 u97 97),Z5666,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2985,(R Z6440 u58 58),Z2985,Z2985⟩⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z4760,(R (R Z7182 u52 52) u116 116),(R u77 (R Z668 u69 69) 77)⟩,⟨Z1510,Z5275,Z1510,Z1510⟩,⟨(R u48 Z2261 48),Z5795,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3151,(R (R Z6629 u52 52) u116 116),Z3151,Z3151⟩⟩,⟨⟨Z1029,Z4903,Z7339,Z1029⟩,⟨(R u96 Z1646 96),Z5424,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2407 48),(R Z6020 u58 58),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3341,(R Z6793 u18 18),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z288,Z3616,(R Z6948 u18 18),Z288⟩,⟨(R u96 Z1236 96),Z5021,(R Z7563 u18 18),(R u96 Z1236 96)⟩,⟨Z1993,Z5580,Z1993,Z1993⟩,⟨Z2797,Z6264,Z2797,Z2797⟩⟩,⟨⟨Z501,Z3852,(R Z7087 u18 18),Z501⟩,⟨Z1404,Z5151,(R (R Z7770 u52 52) u116 116),Z1404⟩,⟨Z2181,Z5691,Z2181,Z2181⟩,⟨Z3028,Z6478,Z3028,Z3028⟩⟩,⟨⟨Z741,Z4785,(R (R Z7221 u52 52) u116 116),Z741⟩,⟨(R u96 Z1547 96),Z5312,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2309,Z5826,Z2309,Z2309⟩,⟨Z3194,(R Z6692 u58 58),Z3194,Z3194⟩⟩,⟨⟨(R Z1090 u81 81),Z4922,(R (R Z7377 u52 52) u116 116),(R Z1090 u81 81)⟩,⟨(R u50 (R u34 Z1726 34) 50),Z5447,(R u50 (R u34 Z1726 34) 50),(R u50 (R u34 Z1726 34) 50)⟩,⟨(R u48 Z2457 48),Z6070,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3397,(R Z6815 u58 58),Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),Z3424,Z6827,(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33)⟩,⟨Z1098,Z4929,(R (R Z7384 u52 52) u116 116),Z1098⟩,⟨(R u50 (R u34 Z1732 34) 50),Z5455,(R u50 (R u34 Z1732 34) 50),(R u50 (R u34 Z1732 34) 50)⟩,⟨(R u48 Z2462 48),(R (R Z6078 u52 52) u116 116),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z3632,(R Z6955 u18 18),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1245 96),Z5028,Z7569,(R u96 Z1245 96)⟩,⟨Z2007,Z5588,Z2007,Z2007⟩,⟨Z2815,(R (R Z6272 u52 52) u116 116),Z2815,Z2815⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z3858,(R Z7093 u18 18),(R (R Z510 u66 66) u73 73)⟩,⟨Z1410,Z5159,(R Z7779 u58 58),Z1410⟩,⟨(R Z2187 u98 98),Z5697,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3033,Z6492,Z3033,Z3033⟩⟩,⟨⟨Z749,Z4800,(R (R Z7232 u52 52) u116 116),Z749⟩,⟨(R u96 Z1558 96),Z5321,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2326,Z5834,Z2326,Z2326⟩,⟨Z3211,(R Z6705 u58 58),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3460,(R (R (R Z6871 u52 52) u58 58) u116 116),(R u67 (R u65 Z130 65) 67)⟩,⟨(R u118 Z1137 118),Z4954,(R (R Z7498 u18 18) u58 58),(R u118 Z1137 118)⟩,⟨(R u34 Z1819 34),Z5483,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u112 Z2480 112),Z6124,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R u67 Z333 67),Z3672,Z6983,(R u67 Z333 67)⟩,⟨Z1307,Z5065,(R (R Z7619 u52 52) u116 116),Z1307⟩,⟨(R u48 Z2035 48),Z5617,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2837,(R Z6365 u18 18),Z2837,Z2837⟩⟩,⟨⟨Z548,Z3877,Z7124,Z548⟩,⟨(R u96 Z1445 96),Z5192,(R (R Z7819 u52 52) u116 116),(R u96 Z1445 96)⟩,⟨Z2214,Z5728,Z2214,Z2214⟩,⟨(R Z3075 u58 58),Z6569,(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z920,Z4831,(R (R Z7272 u52 52) u116 116),Z920⟩,⟨(R u96 Z1600 96),Z5356,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2348,Z5867,Z2348,Z2348⟩,⟨Z3261,(R Z6728 u58 58),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),Z3522,(R (R Z6895 u52 52) u116 116),(R u67 Z176 67)⟩,⟨Z1186,Z4978,(R Z7518 u18 18),Z1186⟩,⟨(R (R Z1894 u33 33) u53 53),Z5530,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u113 Z2617 113),Z6162,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z372,Z3716,Z7021,Z372⟩,⟨Z1349,Z5097,(R Z7664 u58 58),Z1349⟩,⟨(R u112 Z2073 112),Z5652,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2933 113),Z6414,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z606,Z4740,(R (R Z7159 u52 52) u116 116),Z606⟩,⟨(R Z1490 u13 13),Z5240,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨Z2241,Z5764,Z2241,Z2241⟩,⟨(R (R Z3127 u53 53) u57 57),(R (R Z6606 u52 52) u116 116),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R u67 Z981 67),Z4868,(R (R Z7317 u18 18) u58 58),(R u67 Z981 67)⟩,⟨(R u32 Z1634 32),Z5397,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2386 112),Z5978,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3322,Z6755,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z256,Z3572,Z6920,Z256⟩,⟨(R u32 Z1209 32),Z5005,(R (R (R Z7546 u18 18) u52 52) u116 116),(R u32 Z1209 32)⟩,⟨Z1954,Z5561,Z1954,Z1954⟩,⟨(R u118 Z2775 118),Z6226,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z470,Z3822,Z7056,Z470⟩,⟨Z1382,Z5128,Z7714,Z1382⟩,⟨Z2136,Z5673,Z2136,Z2136⟩,⟨(R Z2996 u114 114),Z6452,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R Z693 u13 13),Z4770,(R Z7204 u18 18),(R Z693 u13 13)⟩,⟨(R u32 Z1520 32),Z5284,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2279 112),Z5805,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3156,(R Z6642 u58 58),Z3156,Z3156⟩⟩,⟨⟨(R Z1040 u116 116),Z4908,(R (R Z7347 u52 52) u116 116),(R Z1040 u116 116)⟩,⟨(R u96 Z1651 96),Z5433,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2428 112),Z6034,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3375,(R Z6799 u18 18),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3432,Z6832,(R u1 Z40 1)⟩,⟨(R Z1119 u54 54),Z4934,(R Z7392 u58 58),(R Z1119 u54 54)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5465,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2466 48),(R Z6092 u58 58),(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z302,Z3645,Z6959,Z302⟩,⟨(R (R Z1276 u17 17) u57 57),Z5037,Z7574,(R (R Z1276 u17 17) u57 57)⟩,⟨Z2017,Z5597,Z2017,Z2017⟩,⟨Z2821,Z6286,Z2821,Z2821⟩⟩,⟨⟨Z519,Z3862,Z7107,Z519⟩,⟨(R u32 Z1414 32),Z5166,(R (R Z7785 u52 52) u116 116),(R u32 Z1414 32)⟩,⟨Z2192,Z5704,Z2192,Z2192⟩,⟨Z3042,Z6505,Z3042,Z3042⟩⟩,⟨⟨(R u77 Z765 77),Z4806,Z7240,(R u77 Z765 77)⟩,⟨Z1572,Z5333,Z1572,Z1572⟩,⟨(R u77 Z2330 77),Z5841,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3233,Z6713,Z3233,Z3233⟩⟩⟩,⟨⟨⟨Z158,Z3465,Z6879,Z158⟩,⟨(R u118 Z1141 118),Z4958,(R Z7503 u18 18),(R u118 Z1141 118)⟩,⟨(R u34 Z1833 34),Z5494,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u112 Z2484 112),Z6134,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R u67 Z343 67),Z3684,Z6990,(R u67 Z343 67)⟩,⟨(R (R Z1333 u18 18) u58 58),Z5071,Z7634,(R (R Z1333 u18 18) u58 58)⟩,⟨(R u48 Z2044 48),Z5623,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z2861 u52 52) u54 54),(R Z6373 u18 18),(R (R Z2861 u52 52) u54 54),(R (R Z2861 u52 52) u54 54)⟩⟩,⟨⟨(R u67 Z558 67),Z3881,(R (R Z7139 u52 52) u116 116),(R u67 Z558 67)⟩,⟨(R u96 Z1452 96),Z5209,(R Z7827 u58 58),(R u96 Z1452 96)⟩,⟨Z2223,Z5736,Z2223,Z2223⟩,⟨Z3082,Z6576,Z3082,Z3082⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z4842,(R (R Z7282 u52 52) u116 116),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1604 96),Z5373,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2352 48),Z5883,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z6734 u18 18),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z186,Z3530,Z6900,Z186⟩,⟨Z1192,Z4982,(R Z7531 u18 18),Z1192⟩,⟨Z1911,Z5537,Z1911,Z1911⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6182,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z378,Z3739,(R (R Z7026 u52 52) u116 116),Z378⟩,⟨Z1353,Z5109,(R (R Z7674 u52 52) u116 116),Z1353⟩,⟨Z2084,Z5657,Z2084,Z2084⟩,⟨(R u113 Z2939 113),Z6422,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z617,Z4744,(R Z7167 u58 58),Z617⟩,⟨(R u77 Z1502 77),Z5250,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u48 Z2248 48),Z5773,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3134,(R Z6618 u58 58),Z3134,Z3134⟩⟩,⟨⟨Z997,Z4877,Z7323,Z997⟩,⟨(R u32 Z1638 32),Z5414,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2390 112),Z5996,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3327,(R Z6765 u18 18),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z263,Z3591,Z6925,Z263⟩,⟨(R u32 Z1216 32),Z5012,(R Z7551 u18 18),(R u32 Z1216 32)⟩,⟨(R u118 Z1966 118),Z5567,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 (R Z2782 u114 114) 118),Z6244,(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩⟩,⟨⟨Z478,Z3826,(R (R Z7062 u52 52) u116 116),Z478⟩,⟨Z1390,Z5136,(R (R (R Z7720 u52 52) u58 58) u116 116),Z1390⟩,⟨(R Z2159 u58 58),Z5679,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3005,Z6463,Z3005,Z3005⟩⟩,⟨⟨(R u77 Z702 77),Z4775,(R (R (R Z7209 u18 18) u52 52) u116 116),(R u77 Z702 77)⟩,⟨(R u32 Z1530 32),Z5292,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2286 112),Z5813,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R (R Z3179 u54 54) u58 58),(R (R Z6658 u52 52) u116 116),(R (R Z3179 u54 54) u58 58),(R (R Z3179 u54 54) u58 58)⟩⟩,⟨⟨Z1056,Z4913,(R (R Z7364 u52 52) u116 116),Z1056⟩,⟨(R u96 Z1655 96),Z5437,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2432 112),Z6040,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3385,(R Z6804 u18 18),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3437,(R (R Z6850 u52 52) u116 116),(R u67 (R u65 Z116 65) 67)⟩,⟨Z1126,Z4940,Z7397,Z1126⟩,⟨(R u67 Z1798 67),Z5470,(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R u112 Z2472 112),Z6102,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z310,Z3653,Z6969,Z310⟩,⟨Z1281,Z5045,Z7584,Z1281⟩,⟨Z2024,Z5602,Z2024,Z2024⟩,⟨Z2828,(R Z6350 u18 18),Z2828,Z2828⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3869,(R (R Z7112 u52 52) u116 116),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1424 32),Z5176,(R Z7795 u58 58),(R u32 Z1424 32)⟩,⟨Z2202,Z5711,Z2202,Z2202⟩,⟨Z3046,(R (R Z6510 u52 52) u116 116),Z3046,Z3046⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4817,Z7247,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1576 32),Z5343,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2335,Z5849,Z2335,Z2335⟩,⟨Z3248,Z6718,Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3503,Z6885,(R Z162 u3 3)⟩,⟨Z1159,Z4965,(R Z7508 u18 18),Z1159⟩,⟨(R (R Z1867 u98 98) u116 116),Z5512,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨(R u113 Z2512 113),Z6142,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z353,Z3699,(R Z7006 u58 58),Z353⟩,⟨Z1338,Z5081,Z7639,Z1338⟩,⟨(R u48 Z2050 48),Z5633,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u118 Z2869 118),(R Z6385 u18 18),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z568,Z3885,Z7148,Z568⟩,⟨Z1463,Z5225,(R (R Z7838 u52 52) u116 116),Z1463⟩,⟨Z2230,Z5742,Z2230,Z2230⟩,⟨Z3101,Z6586,Z3101,Z3101⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4852,(R Z7307 u18 18),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1608 96),Z5377,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2362 48),(R Z5942 u58 58),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6740,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3553,Z6906,(R u1 Z200 1)⟩,⟨Z1196,Z4992,(R Z7537 u18 18),Z1196⟩,⟨(R (R Z1922 u69 69) u97 97),Z5543,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u113 Z2720 113),Z6202,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z383,Z3759,Z7037,Z383⟩,⟨Z1359,Z5117,Z7683,Z1359⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5662,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2978,Z6434,Z2978,Z2978⟩⟩,⟨⟨(R u77 Z660 77),Z4751,Z7172,(R u77 Z660 77)⟩,⟨(R u77 Z1506 77),Z5268,(R u77 Z1506 77),(R u77 Z1506 77)⟩,⟨(R u48 Z2255 48),Z5785,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3141,Z6624,Z3141,Z3141⟩⟩,⟨⟨Z1017,Z4888,Z7334,Z1017⟩,⟨(R u96 Z1643 96),Z5421,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2404 48),(R (R Z6006 u52 52) u116 116),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3335,Z6775,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z270,Z3613,Z6931,Z270⟩,⟨(R u96 Z1229 96),Z5016,(R (R (R Z7556 u18 18) u52 52) u116 116),(R u96 Z1229 96)⟩,⟨Z1978,Z5575,Z1978,Z1978⟩,⟨Z2787,Z6258,Z2787,Z2787⟩⟩,⟨⟨(R Z484 u9 9),Z3830,(R Z7083 u18 18),(R Z484 u9 9)⟩,⟨Z1400,Z5142,Z7728,Z1400⟩,⟨Z2169,Z5685,Z2169,Z2169⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z6469 u52 52) u116 116),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u77 Z706 77),Z4780,(R Z7214 u18 18),(R u77 Z706 77)⟩,⟨(R u32 Z1534 32),Z5302,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2300,Z5823,Z2300,Z2300⟩,⟨Z3191,(R (R Z6666 u52 52) u116 116),Z3191,Z3191⟩⟩,⟨⟨(R (R Z1068 u17 17) u53 53),Z4919,(R (R Z7371 u52 52) u116 116),(R (R Z1068 u17 17) u53 53)⟩,⟨(R u34 Z1723 34),Z5442,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u112 Z2436 112),Z6054,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3393,Z6811,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3454,Z6862,(R u67 (R u65 Z126 65) 67)⟩,⟨(R u118 Z1130 118),Z4946,(R Z7493 u18 18),(R u118 Z1130 118)⟩,⟨(R u67 Z1810 67),Z5475,(R u67 Z1810 67),(R u67 Z1810 67)⟩,⟨(R u112 Z2476 112),(R Z6114 u18 18),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R Z323 u3 3),Z3665,(R (R Z6976 u52 52) u116 116),(R Z323 u3 3)⟩,⟨(R Z1302 u81 81),Z5057,(R (R Z7606 u52 52) u116 116),(R Z1302 u81 81)⟩,⟨Z2028,Z5611,Z2028,Z2028⟩,⟨Z2833,(R Z6356 u18 18),Z2833,Z2833⟩⟩,⟨⟨Z544,Z3873,Z7119,Z544⟩,⟨(R u32 Z1431 32),Z5182,(R (R Z7806 u52 52) u116 116),(R u32 Z1431 32)⟩,⟨Z2209,Z5719,Z2209,Z2209⟩,⟨Z3050,(R Z6524 u58 58),Z3050,Z3050⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4822,Z7264,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1580 32),Z5351,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u77 Z2339 77),Z5859,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3255,Z6723,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),Z3512,Z6890,(R u67 Z172 67)⟩,⟨Z1167,Z4972,(R Z7513 u18 18),Z1167⟩,⟨Z1871,Z5524,Z1871,Z1871⟩,⟨(R u113 Z2613 113),Z6154,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z359,Z3706,Z7012,Z359⟩,⟨Z1342,Z5092,(R Z7657 u58 58),Z1342⟩,⟨(R u112 Z2065 112),Z5641,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2924 113),Z6404,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z591,Z4735,Z7154,Z591⟩,⟨Z1481,Z5233,(R (R Z7842 u52 52) u116 116),Z1481⟩,⟨Z2237,Z5754,Z2237,Z2237⟩,⟨Z3108,Z6594,Z3108,Z3108⟩⟩,⟨⟨(R u67 Z970 67),Z4861,(R Z7312 u18 18),(R u67 Z970 67)⟩,⟨(R u32 Z1629 32),Z5384,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2376 112),Z5960,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3318,(R Z6745 u58 58),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3560,(R (R Z6911 u52 52) u116 116),(R u1 Z213 1)⟩,⟨Z1200,Z4997,(R Z7542 u18 18),Z1200⟩,⟨(R u34 Z1931 34),Z5552,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u118 Z2762 118),Z6218,(R u118 Z2762 118),(R u118 Z2762 118)⟩⟩,⟨⟨Z403,Z3763,Z7045,Z403⟩,⟨Z1374,Z5122,(R (R Z7699 u52 52) u116 116),Z1374⟩,⟨(R (R Z2131 u73 73) u97 97),Z5667,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2988,Z6442,Z2988,Z2988⟩⟩,⟨⟨(R u77 (R (R Z669 u69 69) u73 73) 77),Z4761,Z7184,(R u77 (R (R Z669 u69 69) u73 73) 77)⟩,⟨(R u77 Z1511 77),Z5277,(R u77 Z1511 77),(R u77 Z1511 77)⟩,⟨(R u112 Z2269 112),Z5796,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3152,(R (R Z6630 u52 52) u116 116),Z3152,Z3152⟩⟩,⟨⟨Z1036,Z4904,(R Z7340 u58 58),Z1036⟩,⟨(R u96 Z1647 96),Z5425,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2408 48),Z6022,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3351,(R Z6794 u18 18),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z289,Z3617,(R Z6950 u18 18),Z289⟩,⟨(R u96 Z1238 96),Z5022,(R (R Z7564 u18 18) u58 58),(R u96 Z1238 96)⟩,⟨Z1996,Z5582,Z1996,Z1996⟩,⟨Z2807,Z6266,Z2807,Z2807⟩⟩,⟨⟨Z504,Z3854,(R Z7088 u18 18),Z504⟩,⟨Z1406,Z5155,Z7772,Z1406⟩,⟨(R Z2183 u98 98),Z5692,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3029,Z6480,Z3029,Z3029⟩⟩,⟨⟨Z742,Z4789,Z7223,Z742⟩,⟨(R u96 Z1548 96),Z5314,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2312,Z5827,Z2312,Z2312⟩,⟨(R u118 Z3201 118),Z6696,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z4923,Z7379,(R (R Z1091 u69 69) u81 81)⟩,⟨(R u34 Z1727 34),Z5448,(R u34 Z1727 34),(R u34 Z1727 34)⟩,⟨(R u48 Z2458 48),Z6073,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3399,Z6821,Z3399,Z3399⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3427,Z6828,(R u1 Z36 1)⟩,⟨Z1103,Z4930,(R (R (R Z7385 u52 52) u58 58) u116 116),Z1103⟩,⟨(R u34 (R Z1734 u33 33) 34),Z5456,(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u48 Z2463 48),(R (R Z6080 u52 52) u116 116),(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z3641,(R (R Z6956 u18 18) u58 58),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1247 96),Z5029,Z7570,(R u96 Z1247 96)⟩,⟨Z2014,Z5589,Z2014,Z2014⟩,⟨Z2818,Z6278,Z2818,Z2818⟩⟩,⟨⟨(R Z511 u66 66),Z3859,(R Z7094 u18 18),(R Z511 u66 66)⟩,⟨Z1411,Z5160,Z7781,Z1411⟩,⟨(R Z2188 u98 98),Z5699,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z3034,Z6498,Z3034,Z3034⟩⟩,⟨⟨(R u77 Z761 77),Z4803,(R Z7235 u58 58),(R u77 Z761 77)⟩,⟨(R u96 Z1559 96),Z5328,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2327,Z5836,Z2327,Z2327⟩,⟨Z3222,(R Z6707 u58 58),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),Z3462,(R (R Z6872 u52 52) u116 116),(R u67 Z139 67)⟩,⟨Z1138,Z4955,(R Z7499 u18 18),Z1138⟩,⟨(R u34 Z1820 34),Z5488,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u112 Z2481 112),Z6126,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z334,Z3675,Z6984,Z334⟩,⟨Z1310,Z5066,(R (R (R Z7620 u52 52) u58 58) u116 116),Z1310⟩,⟨(R u48 Z2038 48),Z5618,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2838,(R Z6366 u18 18),Z2838,Z2838⟩⟩,⟨⟨(R u67 Z555 67),Z3878,Z7126,(R u67 Z555 67)⟩,⟨(R u96 Z1446 96),Z5196,(R (R (R Z7820 u52 52) u58 58) u116 116),(R u96 Z1446 96)⟩,⟨Z2217,Z5730,Z2217,Z2217⟩,⟨(R Z3077 u52 52),Z6570,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4837,(R (R Z7279 u52 52) u116 116),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1601 96),Z5357,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2349 48),Z5870,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3262,Z6729,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u67 Z177 67),Z3524,Z6897,(R u67 Z177 67)⟩,⟨Z1187,Z4979,(R (R Z7519 u18 18) u58 58),Z1187⟩,⟨(R (R Z1896 u33 33) u53 53),Z5531,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R Z2626 u116 116),Z6164,(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z374,Z3719,(R (R Z7023 u52 52) u116 116),Z374⟩,⟨Z1350,Z5106,Z7665,Z1350⟩,⟨(R u112 Z2074 112),Z5653,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 Z2934 113),Z6416,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z612,Z4741,(R (R (R Z7160 u52 52) u58 58) u116 116),Z612⟩,⟨(R u77 Z1498 77),Z5241,(R u77 Z1498 77),(R u77 Z1498 77)⟩,⟨Z2242,Z5767,Z2242,Z2242⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z6608 u52 52) u116 116),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R Z984 u81 81),Z4869,(R Z7318 u18 18),(R Z984 u81 81)⟩,⟨(R u32 Z1635 32),Z5398,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2387 112),Z5982,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3323,Z6756,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z258,Z3575,Z6921,Z258⟩,⟨(R u32 Z1210 32),Z5006,(R Z7548 u18 18),(R u32 Z1210 32)⟩,⟨(R u118 Z1958 118),Z5563,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 Z2776 118),Z6229,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z471,Z3823,Z7057,Z471⟩,⟨Z1383,Z5129,(R Z7715 u58 58),Z1383⟩,⟨(R u34 Z2141 34),Z5674,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R Z2997 u114 114),Z6458,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R Z694 u13 13),Z4771,(R Z7206 u18 18),(R Z694 u13 13)⟩,⟨(R u32 Z1521 32),Z5286,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2280 112),Z5806,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3157,(R Z6644 u58 58),Z3157,Z3157⟩⟩,⟨⟨(R Z1041 u116 116),Z4909,Z7349,(R Z1041 u116 116)⟩,⟨(R u96 Z1652 96),Z5434,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2429 112),Z6035,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3378,(R (R (R Z6800 u18 18) u52 52) u116 116),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3433,(R (R Z6833 u52 52) u116 116),(R u34 (R u1 Z42 1) 34)⟩,⟨(R (R Z1121 u18 18) u54 54),Z4935,Z7393,(R (R Z1121 u18 18) u54 54)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5466,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2467 48),Z6094,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z303,Z3647,Z6963,Z303⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5040,Z7576,(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2018,Z5598,Z2018,Z2018⟩,⟨Z2822,Z6288,Z2822,Z2822⟩⟩,⟨⟨Z522,Z3863,Z7109,Z522⟩,⟨(R u32 Z1418 32),Z5170,(R (R Z7786 u52 52) u116 116),(R u32 Z1418 32)⟩,⟨Z2193,Z5706,Z2193,Z2193⟩,⟨Z3043,Z6506,Z3043,Z3043⟩⟩,⟨⟨(R u77 Z766 77),Z4807,Z7241,(R u77 Z766 77)⟩,⟨(R u32 Z1573 32),Z5339,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u77 Z2331 77),Z5842,(R u77 Z2331 77),(R u77 Z2331 77)⟩,⟨Z3234,Z6714,Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z159,Z3467,(R Z6881 u58 58),Z159⟩,⟨Z1142,Z4959,(R Z7504 u18 18),Z1142⟩,⟨(R Z1843 u52 52),Z5498,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2485 112),Z6136,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R u67 Z344 67),Z3686,Z6991,(R u67 Z344 67)⟩,⟨Z1335,Z5072,Z7635,Z1335⟩,⟨(R u48 Z2045 48),Z5624,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2864 u54 54),(R (R (R Z6377 u18 18) u52 52) u116 116),(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨(R Z561 u73 73),Z3882,Z7144,(R Z561 u73 73)⟩,⟨(R u96 Z1456 96),Z5212,(R Z7830 u58 58),(R u96 Z1456 96)⟩,⟨Z2226,Z5737,Z2226,Z2226⟩,⟨Z3094,(R (R Z6577 u52 52) u116 116),Z3094,Z3094⟩⟩,⟨⟨Z936,Z4843,(R Z7287 u58 58),Z936⟩,⟨(R u96 Z1605 96),Z5374,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2359 48),Z5918,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6736,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z187,Z3531,Z6901,Z187⟩,⟨Z1193,Z4984,(R (R (R Z7533 u18 18) u52 52) u116 116),Z1193⟩,⟨(R Z1918 u97 97),Z5540,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u118 (R u113 Z2714 113) 118),Z6184,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨Z379,Z3741,(R Z7034 u58 58),Z379⟩,⟨Z1354,Z5113,(R (R (R Z7675 u52 52) u58 58) u116 116),Z1354⟩,⟨(R (R Z2104 u33 33) u57 57),Z5658,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z2942,Z6424,Z2942,Z2942⟩⟩,⟨⟨(R u77 Z647 77),Z4745,Z7169,(R u77 Z647 77)⟩,⟨Z1503,Z5251,Z1503,Z1503⟩,⟨(R u48 Z2249 48),Z5777,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3135,(R Z6619 u58 58),Z3135,Z3135⟩⟩,⟨⟨(R Z1010 u18 18),Z4882,Z7325,(R Z1010 u18 18)⟩,⟨(R u32 Z1639 32),Z5416,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2401,Z5998,Z2401,Z2401⟩,⟨Z3328,Z6767,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z267,Z3594,(R (R Z6926 u52 52) u116 116),Z267⟩,⟨(R u32 Z1218 32),Z5013,(R (R (R Z7553 u18 18) u52 52) u116 116),(R u32 Z1218 32)⟩,⟨(R u118 Z1970 118),Z5571,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u118 (R Z2783 u114 114) 118),Z6246,(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩⟩,⟨⟨(R Z480 u9 9),Z3827,Z7064,(R Z480 u9 9)⟩,⟨Z1397,Z5137,(R (R Z7721 u52 52) u116 116),Z1397⟩,⟨Z2165,Z5681,Z2165,Z2165⟩,⟨Z3006,Z6464,Z3006,Z3006⟩⟩,⟨⟨(R u77 Z703 77),Z4777,(R Z7211 u18 18),(R u77 Z703 77)⟩,⟨(R u32 Z1531 32),Z5296,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2287 112),Z5815,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3182 u54 54),(R (R Z6660 u52 52) u116 116),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z4914,Z7366,(R (R Z1064 u17 17) u53 53)⟩,⟨(R u96 Z1656 96),Z5438,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2433 112),(R Z6046 u18 18),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3388,(R Z6805 u18 18),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3439,(R (R Z6857 u52 52) u116 116),(R u67 (R u65 Z117 65) 67)⟩,⟨Z1127,Z4942,(R Z7489 u18 18),Z1127⟩,⟨(R u67 Z1800 67),Z5472,(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R u112 Z2473 112),Z6106,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z314,Z3654,Z6971,Z314⟩,⟨Z1284,Z5053,Z7598,Z1284⟩,⟨Z2025,Z5608,Z2025,Z2025⟩,⟨Z2830,(R Z6351 u18 18),Z2830,Z2830⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3870,Z7114,(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1425 32),Z5177,(R (R Z7797 u52 52) u116 116),(R u32 Z1425 32)⟩,⟨Z2203,Z5715,Z2203,Z2203⟩,⟨Z3047,(R (R Z6512 u52 52) u116 116),Z3047,Z3047⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4818,Z7257,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1577 32),Z5345,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u77 Z2336 77),Z5852,(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3249,Z6719,Z3249,Z3249⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3505,(R Z6887 u18 18),(R Z163 u3 3)⟩,⟨Z1160,Z4969,(R (R Z7509 u18 18) u58 58),Z1160⟩,⟨(R (R Z1868 u98 98) u116 116),Z5514,(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R u113 Z2515 113),Z6144,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z354,Z3701,Z7007,Z354⟩,⟨Z1339,Z5082,Z7641,Z1339⟩,⟨(R u112 Z2058 112),Z5636,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u118 Z2870 118),(R Z6386 u18 18),(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z581,Z3886,(R Z7149 u58 58),Z581⟩,⟨Z1466,Z5227,(R (R Z7839 u52 52) u116 116),Z1466⟩,⟨Z2231,Z5749,Z2231,Z2231⟩,⟨(R Z3103 u116 116),Z6588,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4853,(R Z7308 u18 18),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1624,Z5381,Z1624,Z1624⟩,⟨(R u48 Z2363 48),Z5954,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6741,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3555,Z6908,(R u1 Z201 1)⟩,⟨Z1197,Z4993,(R Z7538 u18 18),Z1197⟩,⟨(R (R Z1923 u69 69) u97 97),Z5544,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u113 Z2724 113),Z6207,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z385,Z3760,(R Z7039 u18 18),Z385⟩,⟨Z1360,Z5118,(R Z7685 u58 58),Z1360⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5663,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2982,Z6436,Z2982,Z2982⟩⟩,⟨⟨(R u77 (R (R Z665 u69 69) u73 73) 77),Z4754,(R Z7174 u18 18),(R u77 (R (R Z665 u69 69) u73 73) 77)⟩,⟨(R u77 Z1508 77),Z5269,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u48 Z2259 48),Z5787,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3147,Z6626,Z3147,Z3147⟩⟩,⟨⟨Z1018,Z4900,Z7335,Z1018⟩,⟨(R u96 Z1644 96),Z5422,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2405 48),(R (R Z6008 u52 52) u116 116),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3337,(R Z6776 u58 58),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z272,Z3614,(R Z6946 u18 18),Z272⟩,⟨(R u96 Z1232 96),Z5019,(R (R Z7561 u18 18) u58 58),(R u96 Z1232 96)⟩,⟨Z1989,Z5576,Z1989,Z1989⟩,⟨Z2795,Z6260,Z2795,Z2795⟩⟩,⟨⟨Z497,Z3831,(R Z7084 u18 18),Z497⟩,⟨Z1401,Z5148,(R Z7731 u58 58),Z1401⟩,⟨Z2172,Z5686,Z2172,Z2172⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z6470 u52 52) u116 116),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z723,Z4781,Z7215,Z723⟩,⟨(R u32 Z1535 32),Z5309,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2301,Z5824,Z2301,Z2301⟩,⟨(R u118 Z3192 118),(R (R Z6668 u52 52) u116 116),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z1070,Z4920,(R Z7374 u58 58),Z1070⟩,⟨(R u50 (R u34 Z1724 34) 50),Z5444,(R u50 (R u34 Z1724 34) 50),(R u50 (R u34 Z1724 34) 50)⟩,⟨(R u112 Z2437 112),Z6058,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3394,(R (R Z6812 u52 52) u116 116),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3455,(R (R Z6863 u52 52) u116 116),(R u67 (R u65 Z127 65) 67)⟩,⟨(R u118 Z1131 118),Z4951,(R Z7494 u18 18),(R u118 Z1131 118)⟩,⟨(R u67 Z1811 67),Z5476,(R u67 Z1811 67),(R u67 Z1811 67)⟩,⟨(R u112 Z2477 112),Z6118,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R Z326 u3 3),Z3666,Z6978,(R Z326 u3 3)⟩,⟨(R (R Z1304 u73 73) u81 81),Z5058,(R (R Z7612 u52 52) u116 116),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2029,Z5612,Z2029,Z2029⟩,⟨Z2834,(R Z6357 u18 18),Z2834,Z2834⟩⟩,⟨⟨Z545,Z3874,Z7120,Z545⟩,⟨(R u32 Z1432 32),Z5186,(R (R Z7807 u52 52) u116 116),(R u32 Z1432 32)⟩,⟨Z2210,Z5724,Z2210,Z2210⟩,⟨Z3051,Z6526,Z3051,Z3051⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4825,(R (R Z7266 u52 52) u116 116),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1581 32),Z5352,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u77 Z2340 77),Z5861,(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3258,Z6724,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),Z3515,Z6892,(R u67 Z173 67)⟩,⟨Z1173,Z4973,(R Z7514 u18 18),Z1173⟩,⟨Z1873,Z5525,Z1873,Z1873⟩,⟨(R u113 Z2614 113),Z6156,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z360,Z3708,(R Z7013 u58 58),Z360⟩,⟨Z1343,Z5093,Z7659,Z1343⟩,⟨(R u112 Z2067 112),Z5642,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2927 113),Z6406,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z593,Z4736,(R Z7155 u58 58),Z593⟩,⟨Z1484,Z5234,(R Z7850 u58 58),Z1484⟩,⟨Z2238,Z5759,Z2238,Z2238⟩,⟨Z3109,Z6596,Z3109,Z3109⟩⟩,⟨⟨(R u67 Z972 67),Z4862,(R Z7313 u18 18),(R u67 Z972 67)⟩,⟨(R u32 Z1630 32),Z5385,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2377 112),Z5962,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3319,Z6746,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z247,Z3561,(R Z6914 u58 58),Z247⟩,⟨Z1201,Z5001,(R (R Z7543 u18 18) u58 58),Z1201⟩,⟨(R u34 Z1937 34),Z5558,(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R u118 Z2768 118),(R Z6221 u58 58),(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨Z404,Z3764,(R (R Z7047 u52 52) u116 116),Z404⟩,⟨Z1375,Z5125,(R (R Z7706 u52 52) u116 116),Z1375⟩,⟨(R (R Z2133 u73 73) u97 97),Z5670,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2991,Z6444,Z2991,Z2991⟩⟩,⟨⟨(R u77 (R (R Z670 u69 69) u73 73) 77),Z4762,(R Z7185 u58 58),(R u77 (R (R Z670 u69 69) u73 73) 77)⟩,⟨(R u77 Z1512 77),Z5278,(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨(R u112 Z2273 112),Z5797,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3153,(R (R Z6632 u52 52) u116 116),Z3153,Z3153⟩⟩,⟨⟨(R Z1037 u116 116),Z4905,Z7341,(R Z1037 u116 116)⟩,⟨(R u96 Z1648 96),Z5430,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2409 48),Z6024,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3352,(R Z6795 u18 18),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z293,Z3618,(R Z6951 u18 18),Z293⟩,⟨(R u96 Z1241 96),Z5023,(R (R Z7565 u18 18) u58 58),(R u96 Z1241 96)⟩,⟨Z1998,Z5583,Z1998,Z1998⟩,⟨(R (R Z2809 u51 51) u53 53),Z6268,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z3855,(R (R (R Z7089 u18 18) u52 52) u116 116),(R (R Z506 u66 66) u73 73)⟩,⟨Z1407,Z5156,(R Z7773 u58 58),Z1407⟩,⟨(R Z2184 u98 98),Z5693,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z3030,(R Z6484 u58 58),Z3030,Z3030⟩⟩,⟨⟨(R Z746 u13 13),Z4790,(R Z7224 u58 58),(R Z746 u13 13)⟩,⟨(R u96 Z1549 96),Z5317,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2317 u13 13),Z5828,(R Z2317 u13 13),(R Z2317 u13 13)⟩,⟨(R u118 Z3202 118),Z6700,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z4924,(R Z7380 u58 58),(R (R Z1093 u69 69) u81 81)⟩,⟨(R u50 (R u34 Z1728 34) 50),Z5449,(R u50 (R u34 Z1728 34) 50),(R u50 (R u34 Z1728 34) 50)⟩,⟨(R u48 Z2459 48),Z6074,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3412,Z6822,Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z3428,Z6830,(R u1 Z37 1)⟩,⟨(R Z1116 u18 18),Z4931,(R (R Z7386 u52 52) u116 116),(R Z1116 u18 18)⟩,⟨Z1765,Z5457,Z1765,Z1765⟩,⟨(R u48 Z2464 48),Z6086,(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨(R Z299 u66 66),Z3642,(R Z6957 u18 18),(R Z299 u66 66)⟩,⟨Z1254,Z5030,Z7571,Z1254⟩,⟨Z2015,Z5591,Z2015,Z2015⟩,⟨Z2819,Z6280,Z2819,Z2819⟩⟩,⟨⟨Z512,Z3860,Z7095,Z512⟩,⟨Z1412,Z5163,(R (R Z7783 u52 52) u116 116),Z1412⟩,⟨Z2189,Z5700,Z2189,Z2189⟩,⟨Z3035,Z6500,Z3035,Z3035⟩⟩,⟨⟨(R u77 Z763 77),Z4804,Z7237,(R u77 Z763 77)⟩,⟨(R u96 Z1560 96),Z5330,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u77 Z2328 77),Z5837,(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3223,(R Z6708 u58 58),Z3223,Z3223⟩⟩⟩,⟨⟨⟨Z141,Z3463,(R (R Z6873 u52 52) u116 116),Z141⟩,⟨(R u118 Z1139 118),Z4956,(R Z7500 u18 18),(R u118 Z1139 118)⟩,⟨(R u34 Z1822 34),Z5489,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u112 Z2482 112),Z6128,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z335,Z3679,Z6985,Z335⟩,⟨Z1313,Z5067,(R (R Z7621 u52 52) u116 116),Z1313⟩,⟨(R u48 Z2039 48),Z5619,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2839,(R Z6367 u18 18),Z2839,Z2839⟩⟩,⟨⟨(R u67 Z556 67),Z3879,Z7137,(R u67 Z556 67)⟩,⟨(R u96 Z1450 96),Z5199,(R (R Z7821 u52 52) u116 116),(R u96 Z1450 96)⟩,⟨Z2218,Z5731,Z2218,Z2218⟩,⟨(R (R Z3078 u52 52) u58 58),Z6572,(R (R Z3078 u52 52) u58 58),(R (R Z3078 u52 52) u58 58)⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z4839,(R (R (R Z7280 u52 52) u58 58) u116 116),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1602 96),Z5362,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2350 48),Z5871,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3264,Z6730,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z184,Z3525,(R Z6898 u58 58),Z184⟩,⟨Z1189,Z4980,(R Z7520 u18 18),Z1189⟩,⟨(R (R Z1897 u33 33) u53 53),Z5534,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u118 (R u113 Z2708 113) 118),Z6168,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨Z375,Z3733,(R (R (R Z7024 u52 52) u58 58) u116 116),Z375⟩,⟨Z1351,Z5107,(R (R Z7667 u52 52) u116 116),Z1351⟩,⟨(R u112 Z2076 112),Z5654,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2936 113),Z6418,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z614,Z4742,(R (R Z7161 u52 52) u116 116),Z614⟩,⟨Z1499,Z5248,Z1499,Z1499⟩,⟨(R u48 Z2243 48),Z5768,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R (R Z3131 u53 53) u57 57),Z6614,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z989,Z4870,(R Z7319 u18 18),Z989⟩,⟨(R u32 Z1636 32),Z5402,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2388 112),Z5986,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3325,(R (R Z6758 u52 52) u116 116),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z261,Z3578,Z6923,Z261⟩,⟨(R u32 Z1212 32),Z5008,(R (R Z7549 u18 18) u58 58),(R u32 Z1212 32)⟩,⟨Z1959,Z5564,Z1959,Z1959⟩,⟨(R u118 Z2780 118),Z6231,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z472,Z3824,Z7060,Z472⟩,⟨Z1385,Z5131,Z7716,Z1385⟩,⟨(R u34 Z2145 34),Z5675,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R Z2998 u114 114),Z6460,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R Z695 u13 13),Z4773,(R Z7207 u18 18),(R Z695 u13 13)⟩,⟨(R u32 Z1522 32),Z5290,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2281 112),Z5809,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3158,Z6646,Z3158,Z3158⟩⟩,⟨⟨Z1042,Z4911,Z7351,Z1042⟩,⟨(R u96 Z1653 96),Z5435,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2430 112),Z6036,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3380,(R Z6802 u18 18),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3434,Z6838,(R u34 (R u1 Z44 1) 34)⟩,⟨Z1122,Z4936,(R Z7395 u58 58),Z1122⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5467,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2469 48),Z6098,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z308,Z3649,(R (R Z6965 u52 52) u116 116),Z308⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5041,Z7579,(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2019,Z5599,Z2019,Z2019⟩,⟨Z2823,Z6290,Z2823,Z2823⟩⟩,⟨⟨Z531,Z3866,Z7110,Z531⟩,⟨(R u32 Z1419 32),Z5172,Z7793,(R u32 Z1419 32)⟩,⟨Z2199,Z5707,Z2199,Z2199⟩,⟨Z3044,Z6507,Z3044,Z3044⟩⟩,⟨⟨Z775,Z4814,(R (R Z7242 u52 52) u116 116),Z775⟩,⟨(R u32 Z1574 32),Z5340,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2332,Z5845,Z2332,Z2332⟩,⟨Z3235,Z6715,Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z160,Z3500,(R Z6882 u58 58),Z160⟩,⟨Z1148,Z4960,(R Z7505 u18 18),Z1148⟩,⟨(R (R Z1865 u98 98) u116 116),Z5505,(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨(R u112 Z2487 112),Z6138,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z346,Z3688,(R (R Z7003 u52 52) u116 116),Z346⟩,⟨Z1336,Z5075,Z7636,Z1336⟩,⟨(R u48 Z2047 48),Z5625,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2865 u52 52),(R (R (R Z6378 u18 18) u52 52) u116 116),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z565,Z3883,Z7145,Z565⟩,⟨(R u96 Z1457 96),Z5215,Z7832,(R u96 Z1457 96)⟩,⟨Z2228,Z5738,Z2228,Z2228⟩,⟨(R Z3099 u116 116),(R (R Z6578 u52 52) u116 116),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z941,Z4847,(R Z7290 u58 58),Z941⟩,⟨(R u96 Z1606 96),Z5375,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2360 48),(R (R Z5930 u52 52) u116 116),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6737,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3533,(R Z6903 u18 18),(R Z193 u66 66)⟩,⟨Z1194,Z4985,(R Z7535 u18 18),Z1194⟩,⟨(R (R Z1919 u69 69) u97 97),Z5541,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u113 Z2718 113),Z6190,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z380,Z3756,(R Z7035 u58 58),Z380⟩,⟨Z1355,Z5115,(R (R Z7676 u52 52) u116 116),Z1355⟩,⟨(R (R Z2105 u9 9) u33 33),Z5659,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2973,(R (R Z6426 u52 52) u116 116),Z2973,Z2973⟩⟩,⟨⟨(R u77 Z648 77),Z4746,(R Z7170 u58 58),(R u77 Z648 77)⟩,⟨(R u77 Z1504 77),Z5252,(R u77 Z1504 77),(R u77 Z1504 77)⟩,⟨(R u48 Z2253 48),Z5778,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3137,(R Z6620 u58 58),Z3137,Z3137⟩⟩,⟨⟨(R (R Z1015 u18 18) u52 52),Z4883,(R (R Z7326 u52 52) u116 116),(R (R Z1015 u18 18) u52 52)⟩,⟨(R u32 Z1640 32),Z5417,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2402 48),Z6002,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3331,Z6771,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z268,Z3595,Z6928,Z268⟩,⟨(R u32 Z1219 32),Z5014,(R (R (R (R Z7554 u18 18) u52 52) u58 58) u116 116),(R u32 Z1219 32)⟩,⟨(R Z1972 u98 98),Z5573,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u118 (R Z2785 u114 114) 118),Z6250,(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩⟩,⟨⟨(R Z481 u9 9),Z3828,Z7066,(R Z481 u9 9)⟩,⟨Z1398,Z5138,(R (R Z7722 u52 52) u116 116),Z1398⟩,⟨Z2166,Z5683,Z2166,Z2166⟩,⟨Z3009,Z6466,Z3009,Z3009⟩⟩,⟨⟨(R u77 Z704 77),Z4778,(R (R Z7212 u18 18) u58 58),(R u77 Z704 77)⟩,⟨(R u32 Z1532 32),Z5299,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2292,Z5816,Z2292,Z2292⟩,⟨(R (R Z3184 u54 54) u58 58),(R (R (R Z6662 u52 52) u58 58) u116 116),(R (R Z3184 u54 54) u58 58),(R (R Z3184 u54 54) u58 58)⟩⟩,⟨⟨(R (R Z1065 u17 17) u53 53),Z4915,Z7368,(R (R Z1065 u17 17) u53 53)⟩,⟨(R u96 Z1657 96),Z5439,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2434 112),(R Z6048 u18 18),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3390,Z6806,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z3451,(R Z6860 u58 58),(R u67 (R u65 Z118 65) 67)⟩,⟨(R u118 Z1128 118),Z4943,(R Z7490 u18 18),(R u118 Z1128 118)⟩,⟨Z1808,Z5473,Z1808,Z1808⟩,⟨(R u112 Z2474 112),Z6108,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z320,Z3656,Z6973,Z320⟩,⟨Z1287,Z5055,(R (R Z7599 u52 52) u116 116),Z1287⟩,⟨Z2026,Z5609,Z2026,Z2026⟩,⟨Z2831,(R Z6354 u18 18),Z2831,Z2831⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3871,(R Z7115 u58 58),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1426 32),Z5179,(R (R Z7804 u52 52) u116 116),(R u32 Z1426 32)⟩,⟨Z2204,Z5716,Z2204,Z2204⟩,⟨Z3048,Z6518,Z3048,Z3048⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4819,(R (R Z7259 u52 52) u116 116),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1578 32),Z5346,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u77 Z2337 77),Z5855,(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨Z3250,Z6720,Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3506,Z6888,(R Z164 u3 3)⟩,⟨Z1161,Z4970,(R Z7510 u18 18),Z1161⟩,⟨(R Z1869 u116 116),Z5522,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R Z6146 u52 52) u116 116),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩⟩,⟨⟨Z356,Z3703,Z7008,Z356⟩,⟨Z1340,Z5083,Z7652,Z1340⟩,⟨(R u112 Z2061 112),Z5637,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2891 u116 116),(R (R Z6392 u18 18) u58 58),(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨Z588,Z4733,Z7151,Z588⟩,⟨Z1471,Z5229,(R (R (R Z7840 u52 52) u58 58) u116 116),Z1471⟩,⟨Z2235,Z5751,Z2235,Z2235⟩,⟨(R Z3104 u116 116),(R Z6590 u58 58),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z967,Z4859,(R Z7309 u18 18),Z967⟩,⟨(R u32 Z1627 32),Z5382,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2364 48),Z5956,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z6742 u52 52) u116 116),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3557,Z6909,(R u1 Z206 1)⟩,⟨Z1198,Z4995,(R Z7539 u18 18),Z1198⟩,⟨Z1924,Z5547,Z1924,Z1924⟩,⟨(R u113 Z2725 113),(R (R Z6210 u52 52) u116 116),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z391,Z3761,Z7041,Z391⟩,⟨Z1362,Z5120,(R Z7686 u58 58),Z1362⟩,⟨Z2110,Z5665,Z2110,Z2110⟩,⟨Z2984,(R Z6438 u58 58),Z2984,Z2984⟩⟩,⟨⟨(R u77 (R (R Z666 u69 69) u73 73) 77),Z4758,Z7176,(R u77 (R (R Z666 u69 69) u73 73) 77)⟩,⟨(R u77 Z1509 77),Z5271,(R u77 Z1509 77),(R u77 Z1509 77)⟩,⟨(R u48 Z2260 48),Z5788,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3150,Z6627,Z3150,Z3150⟩⟩,⟨⟨Z1027,Z4902,(R (R Z7337 u52 52) u116 116),Z1027⟩,⟨(R u96 Z1645 96),Z5423,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2406 48),Z6014,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3339,Z6777,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z287,Z3615,(R Z6947 u18 18),Z287⟩,⟨(R u96 Z1235 96),Z5020,(R Z7562 u18 18),(R u96 Z1235 96)⟩,⟨Z1990,Z5577,Z1990,Z1990⟩,⟨Z2796,Z6262,Z2796,Z2796⟩⟩,⟨⟨Z498,Z3832,(R Z7086 u18 18),Z498⟩,⟨Z1402,Z5150,Z7769,Z1402⟩,⟨Z2178,Z5687,Z2178,Z2178⟩,⟨Z3026,(R (R Z6472 u52 52) u116 116),Z3026,Z3026⟩⟩,⟨⟨Z724,Z4782,Z7220,Z724⟩,⟨(R u96 Z1546 96),Z5311,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2307,Z5825,Z2307,Z2307⟩,⟨(R u118 Z3193 118),(R (R Z6672 u52 52) u116 116),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z4921,Z7375,(R (R Z1089 u69 69) u81 81)⟩,⟨(R u34 Z1725 34),Z5445,(R u34 Z1725 34),(R u34 Z1725 34)⟩,⟨(R u48 Z2456 48),Z6066,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3395,Z6814,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3456,Z6868,(R u67 (R u65 Z128 65) 67)⟩,⟨Z1133,Z4952,(R (R (R Z7495 u18 18) u52 52) u116 116),Z1133⟩,⟨(R Z1812 u97 97),Z5480,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u112 Z2478 112),Z6120,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R u67 Z331 67),Z3668,(R Z6979 u58 58),(R u67 Z331 67)⟩,⟨(R (R Z1305 u73 73) u81 81),Z5061,(R Z7615 u58 58),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2030,Z5615,Z2030,Z2030⟩,⟨Z2835,(R Z6358 u18 18),Z2835,Z2835⟩⟩,⟨⟨(R u67 Z546 67),Z3875,Z7121,(R u67 Z546 67)⟩,⟨(R u96 Z1440 96),Z5189,(R Z7815 u58 58),(R u96 Z1440 96)⟩,⟨Z2211,Z5726,Z2211,Z2211⟩,⟨Z3052,Z6528,Z3052,Z3052⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4828,(R Z7269 u58 58),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1582 32),Z5353,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u77 Z2341 77),Z5862,(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3259,(R (R Z6725 u52 52) u116 116),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),Z3519,Z6893,(R u67 Z174 67)⟩,⟨Z1178,Z4974,(R Z7515 u18 18),Z1178⟩,⟨(R (R Z1892 u33 33) u53 53),Z5526,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u113 Z2615 113),(R Z6158 u58 58),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z365,Z3710,(R (R Z7016 u52 52) u116 116),Z365⟩,⟨Z1347,Z5095,Z7660,Z1347⟩,⟨(R u112 Z2070 112),Z5646,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2928 113),Z6408,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z595,Z4737,Z7156,Z595⟩,⟨(R Z1487 u13 13),Z5235,(R Z7852 u58 58),(R Z1487 u13 13)⟩,⟨Z2239,Z5760,Z2239,Z2239⟩,⟨Z3115,Z6600,Z3115,Z3115⟩⟩,⟨⟨(R u67 Z979 67),Z4866,(R (R (R Z7314 u18 18) u52 52) u116 116),(R u67 Z979 67)⟩,⟨(R u32 Z1632 32),Z5389,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2378 112),Z5966,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3320,Z6747,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z249,Z3564,Z6916,Z249⟩,⟨(R u32 Z1203 32),Z5002,(R Z7544 u18 18),(R u32 Z1203 32)⟩,⟨(R Z1948 u54 54),Z5559,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 Z2770 118),(R Z6222 u58 58),(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z405,Z3820,(R Z7050 u58 58),Z405⟩,⟨Z1376,Z5126,(R Z7709 u58 58),Z1376⟩,⟨(R (R Z2134 u73 73) u97 97),Z5671,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R Z2993 u114 114),Z6448,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z671,Z4768,(R Z7202 u18 18),Z671⟩,⟨Z1514,Z5279,Z1514,Z1514⟩,⟨(R u112 Z2274 112),Z5800,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3154,Z6640,Z3154,Z3154⟩⟩,⟨⟨(R Z1038 u116 116),Z4906,Z7344,(R Z1038 u116 116)⟩,⟨(R u96 Z1649 96),Z5431,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2410 48),Z6030,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3357,(R Z6797 u18 18),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3619,(R Z6952 u18 18),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1242 96),Z5024,(R Z7566 u18 18),(R u96 Z1242 96)⟩,⟨Z2002,Z5585,Z2002,Z2002⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z6269 u52 52) u116 116),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z3856,(R Z7091 u18 18),(R (R Z507 u66 66) u73 73)⟩,⟨Z1408,Z5157,Z7775,Z1408⟩,⟨Z2185,Z5694,Z2185,Z2185⟩,⟨Z3031,Z6486,Z3031,Z3031⟩⟩,⟨⟨(R Z747 u13 13),Z4792,Z7225,(R Z747 u13 13)⟩,⟨(R u96 Z1556 96),Z5318,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2318 u13 13),Z5830,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨(R u118 Z3204 118),(R Z6701 u58 58),(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z4926,Z7381,(R (R Z1094 u69 69) u81 81)⟩,⟨(R u50 (R u34 Z1729 34) 50),Z5453,(R u50 (R u34 Z1729 34) 50),(R u50 (R u34 Z1729 34) 50)⟩,⟨(R u48 Z2460 48),Z6075,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3417,(R (R Z6823 u52 52) u116 116),Z3417,Z3417⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38865 ok38865)
