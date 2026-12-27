import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s19800 : Store4 := (node (node (node (node (node (node (lf 1122313) (lf 9298239996915272777818) (lf 1122313) (lf 1122313)) (node (lf 12685058213) (lf 1044912086343893004) (lf 12685058213) (lf 12685058213)) (node (lf 8389369947) (lf 909834884787814468) (lf 8389369947) (lf 8389369947)) (lf 3539327)) (node (node (lf 46182978224149) (lf 141302814277652) (lf 46182978224149) (lf 46182978224149)) (node (lf 8523341855) (lf 93461307146260) (lf 8523341855) (lf 8523341855)) (lf 136355549880488) (lf 6862900449926877265948)) (node (node (lf 3489988645) (lf 141298653642794) (lf 3489988645) (lf 3489988645)) (node (lf 128106595131529) (lf 111056177938454) (lf 128106595131529) (lf 128106595131529)) (lf 16711852213) (lf 8043591150937750011934)) (node (node (lf 130303739125901) (lf 1157562559160598638) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027432137) (lf 909817292601770020) (lf 14027432137) (lf 14027432137)) (lf 3490065) (lf 8043618184630142189620))) (node (node (node (lf 1155085) (lf 74775448403976) (lf 1155085) (lf 1155085)) (node (lf 3825639465) (lf 891790796242731022) (lf 3825639465) (lf 3825639465)) (node (lf 6376087631) (lf 1062958370959016006) (lf 6376087631) (lf 6376087631)) (lf 7527055287578597376016)) (node (node (lf 118759605141657) (lf 93469293232154) (lf 118759605141657) (lf 118759605141657)) (node (lf 1564833) (lf 909820588183601172) (lf 1564833) (lf 1564833)) (lf 68727060930605) (lf 7895981168451274506268)) (node (node (lf 1384489) (lf 141300532396102) (lf 1384489) (lf 1384489)) (node (lf 59928820162635) (lf 909817289648668698) (lf 59928820162635) (lf 59928820162635)) (lf 13872528070710259286072) (lf 7600977379558972555294)) (node (node (lf 61026049810471) (lf 738665111182671880) (lf 61026049810471) (lf 61026049810471)) (node (lf 1761367) (lf 765703201621360678) (lf 1761367) (lf 1761367)) (lf 3359035) (lf 8043699252721969889338))) (node (node (node (lf 918828892453732493) (lf 909815644810723340) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 34638576050203) (lf 8781415869095107444750) (lf 34638576050203) (lf 34638576050203)) (node (lf 761937) (lf 8781695125257353756746) (lf 761937) (lf 761937)) (lf 8043483061248158040088)) (node (node (lf 51129237069837) (lf 1157536165915082788) (lf 51129237069837) (lf 51129237069837)) (node (lf 5637734469) (lf 7919517716) (lf 5637734469) (lf 5637734469)) (lf 1957999) (lf 9150422815860589019164)) (node (node (lf 101716168319113) (lf 1157555959674814538) (lf 101716168319113) (lf 101716168319113)) (node (lf 8117504253868195217548) (lf 108857154650138) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 14020102025499227553852) (lf 8043618178033072422952)) (node (node (lf 8781505959783715651726) (lf 891787500929466376) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5973401625) (lf 1062940779444273190) (lf 5973401625) (lf 5973401625)) (lf 3539285) (lf 9150548940839411433544))) (node (node (node (lf 113261375897743) (lf 765700456868823054) (lf 113261375897743) (lf 113261375897743)) (node (lf 8389107757) (lf 1044913185855520782) (lf 8389107757) (lf 8389107757)) (node (lf 2105553) (lf 137447141720146) (lf 2105553) (lf 2105553)) (lf 8855256894083166552088)) (node (node (lf 52231030431767) (lf 1157552658723962918) (lf 52231030431767) (lf 52231030431767)) (node (lf 14362984647) (lf 882798990016725014) (lf 14362984647) (lf 14362984647)) (lf 62129856946281) (lf 9372080982320913285148)) (node (node (lf 1417261) (lf 137447611514962) (lf 1417261) (lf 1417261)) (node (lf 122609439662223) (lf 747687703600218148) (lf 122609439662223) (lf 122609439662223)) (lf 1056895) (lf 9298059827641410191404)) (node (node (lf 16174686381) (lf 639588118403596300) (lf 16174686381) (lf 16174686381)) (node (lf 51133398278171) (lf 1062942977796227114) (lf 51133398278171) (lf 51133398278171)) (lf 3449251) (lf 9298122896727891165262)))) (node (node (node (node (lf 21991843299337) (lf 9372081032898448162936) (lf 21991843299337) (lf 21991843299337)) (node (lf 12685058213) (lf 1125976880844521484) (lf 12685058213) (lf 12685058213)) (node (lf 8389369933) (lf 1071964470836346948) (lf 8389369933) (lf 8389369933)) (lf 7600761199080276983824)) (node (node (lf 47832447049751) (lf 107762944606230) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819292335) (lf 7919058964) (lf 12819292335) (lf 12819292335)) (lf 2056429) (lf 7822131141761518780444)) (node (node (lf 11544101029) (lf 107762944720964) (lf 11544101029) (lf 11544101029)) (node (lf 8560262142083443753096) (lf 129749620506646) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16644735156) (lf 9371765731446508404766)) (node (node (lf 130303739076749) (lf 6051171642093026263048) (lf 130303739076749) (lf 130303739076749)) (node (lf 16174948497) (lf 1071946878650302500) (lf 16174948497) (lf 16174948497)) (lf 3473689) (lf 9371846809433940754486))) (node (node (node (lf 42334217805837) (lf 1071945231127920648) (lf 42334217805837) (lf 42334217805837)) (node (lf 8120639529) (lf 78070828711950) (lf 8120639529) (lf 8120639529)) (node (lf 6375989279) (lf 8707908146763358076998) (lf 6375989279) (lf 6375989279)) (lf 8043618164838932889616)) (node (node (lf 50029859676187) (lf 111061479538714) (lf 50029859676187) (lf 50029859676187)) (node (lf 2105533) (lf 107757643005972) (lf 2105533) (lf 2105533)) (lf 61579966644268) (lf 7527055294175667142684)) (node (node (lf 57727112241161) (lf 1157555959406379078) (lf 57727112241161) (lf 57727112241161)) (node (lf 59929625469003) (lf 765703198936973338) (lf 59929625469003) (lf 59929625469003)) (lf 8523849851) (lf 8043735266125826129950)) (node (node (lf 61026049777679) (lf 747672310437429256) (lf 61026049777679) (lf 61026049777679)) (node (lf 52232641470487) (lf 8781532975879558823974) (lf 52232641470487) (lf 52232641470487)) (lf 3440961) (lf 9371873833230728282170))) (node (node (node (lf 43433863553039) (lf 1157552656979132428) (lf 43433863553039) (lf 43433863553039)) (node (lf 12819325099) (lf 882783597793673230) (lf 12819325099) (lf 12819325099)) (node (lf 1827037) (lf 1071967769908330570) (lf 1827037) (lf 1827037)) (lf 6862900447727854010392)) (node (node (lf 120958896832669) (lf 1157552658589745188) (lf 120958896832669) (lf 120958896832669)) (node (lf 13691846853) (lf 1126030756914511892) (lf 13691846853) (lf 13691846853)) (lf 69826438094895) (lf 9150485866255372320796)) (node (node (lf 8560081976655523119240) (lf 1157562556744679498) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 44535523139655) (lf 127550328815642) (lf 44535523139655) (lf 44535523139655)) (lf 16980598973) (lf 9371864816135868874792)) (node (node (lf 3288719377) (lf 1044909887320637448) (lf 3288719377) (lf 3288719377)) (node (lf 5973286937) (lf 7453367404769078444074) (lf 5973286937) (lf 5973286937)) (lf 3473761) (lf 9372026963314640552008))) (node (node (node (lf 82209907429036952849072140) (lf 88520216166414) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12684992669) (lf 1125977980356149262) (lf 12684992669) (lf 12684992669)) (node (lf 66528037642313) (lf 9224444021117626990696) (lf 66528037642313) (lf 66528037642313)) (lf 9371864807339775852568)) (node (node (lf 999903581619609742) (lf 882798996258062378) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 40136939708425) (lf 1071950177184858134) (lf 40136939708425) (lf 40136939708425)) (lf 111225898279994892218925104) (lf 8043537107742221467678)) (node (node (lf 59926403964965) (lf 1157555961688080488) (lf 59926403964965) (lf 59926403964965)) (node (lf 8781650092566125297806) (lf 765702104525652004) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2105599) (lf 8855364991469339918380)) (node (node (lf 12550856885) (lf 738667310205927436) (lf 12550856885) (lf 12550856885)) (node (lf 67626072694859) (lf 1044928579958013994) (lf 67626072694859) (lf 67626072694859)) (lf 3375485) (lf 9150666037728258162766)))) (node (node (node (node (lf 110511187435657) (lf 141303082745889) (lf 110511187435657) (lf 110511187435657)) (node (lf 34638307581975) (lf 1125976880844816396) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832853197) (lf 8781713136357328388164) (lf 14832853197) (lf 14832853197)) (lf 6862900443329807499280)) (node (node (lf 47282624118807) (lf 17247649814) (lf 47282624118807) (lf 47282624118807)) (node (lf 516145) (lf 1071946878649925652) (lf 516145) (lf 516145)) (lf 1958091) (lf 9150296715071022415900)) (node (node (lf 3087335463) (lf 1071964474259128388) (lf 3087335463) (lf 3087335463)) (node (lf 6040420427) (lf 1071984262045827094) (lf 6040420427) (lf 6040420427)) (lf 8121147479) (lf 7822257243650597011486)) (node (node (lf 8707709976289488486540) (lf 9224011622776840503304) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 46734814781461) (lf 1044925281423130660) (lf 46734814781461) (lf 46734814781461)) (lf 3473693) (lf 8043744286519220420662))) (node (node (node (lf 41784394874893) (lf 1157562552315494408) (lf 41784394874893) (lf 41784394874893)) (node (lf 12416639129) (lf 8560027918612425900046) (lf 12416639129) (lf 12416639129)) (node (lf 14967038159) (lf 1071965570885075014) (lf 14967038159) (lf 14967038159)) (lf 9371909838938003128336)) (node (node (lf 49480036745243) (lf 141302814277658) (lf 49480036745243) (lf 49480036745243)) (node (lf 1450145) (lf 111056177938452) (lf 1450145) (lf 1450145)) (lf 16175177901) (lf 8043591149838238384156)) (node (node (lf 101716168335525) (lf 1157562556476244038) (lf 101716168335525) (lf 101716168335525)) (node (lf 100344827939109294114947084) (lf 1125991174495322138) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 8523833403) (lf 8855419026968287068190)) (node (node (lf 96218744414351) (lf 7231889363602151653384) (lf 96218744414351) (lf 96218744414351)) (node (lf 65427317907479) (lf 909818389697478694) (lf 65427317907479) (lf 65427317907479)) (lf 3547567) (lf 9371909862027747311674))) (node (node (node (lf 42884040736783) (lf 1125988426924900364) (lf 42884040736783) (lf 42884040736783)) (node (lf 4094124085) (lf 7453376396575170412558) (lf 4094124085) (lf 4094124085)) (node (lf 1826977) (lf 1071984262045827154) (lf 1826977) (lf 1826977)) (lf 6715371531134182948888)) (node (node (lf 17044242358287) (lf 1125990077601628196) (lf 17044242358287) (lf 17044242358287)) (node (lf 47834058006599) (lf 882795691481792534) (lf 47834058006599) (lf 47834058006599)) (lf 16175194287) (lf 8043735265026314502172)) (node (node (lf 1400875) (lf 129751030005842) (lf 1400875) (lf 1400875)) (node (lf 61028197556239) (lf 137447141425178) (lf 61028197556239) (lf 61028197556239)) (lf 115457138711704186634747998) (lf 7527055302971760164908)) (node (node (lf 7583703081) (lf 1125974681821265928) (lf 7583703081) (lf 7583703081)) (node (lf 16711885015) (lf 891806190211219498) (lf 16711885015) (lf 16711885015)) (lf 3408241) (lf 9371927886321861476428))) (node (node (node (lf 7674638256168252850312) (lf 141296774594574) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4228341815) (lf 9224434964440348983310) (lf 4228341815) (lf 4228341815)) (node (lf 65978214719560) (lf 1126029657402949740) (lf 65978214719560) (lf 65978214719560)) (lf 8855419023669752184856)) (node (node (lf 270361) (lf 93469293559850) (lf 270361) (lf 270361)) (node (lf 99135754527527676485861384) (lf 107757643005974) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 9445818464106941382832) (lf 9371720695450234617886)) (node (node (lf 59927477723149) (lf 1157562558757945448) (lf 59927477723149) (lf 59927477723149)) (node (lf 5436448785) (lf 882795694837497892) (lf 5436448785) (lf 5436448785)) (lf 3416479) (lf 9372080991117006307372)) (node (node (lf 12483739828) (lf 9224119711366920847372) (lf 12483739828) (lf 12483739828)) (node (lf 1126021967399051466) (lf 9224443987032766529578) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3473789) (lf 9372081013107238862932)))) (node (node (node (node (lf 109961364504713) (lf 738678858701897736) (lf 109961364504713) (lf 109961364504713)) (node (lf 12416639143) (lf 78070828662798) (lf 12416639143) (lf 12416639143)) (node (lf 14832803997) (lf 909835981883523142) (lf 14832803997) (lf 14832803997)) (lf 6420241635954756255760)) (node (node (lf 84628054252200188107210760) (lf 10805493782) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 96718788214909369626001440) (lf 91264968343572) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1663147) (lf 8043537106642709839900)) (node (node (lf 100067236446375) (lf 1157562556342026308) (lf 100067236446375) (lf 100067236446375)) (node (lf 14698537163) (lf 1126029657402867734) (lf 14698537163) (lf 14698537163)) (lf 7986667575) (lf 9150422816960100646942)) (node (node (lf 26941189316623) (lf 74772293828616) (lf 26941189316623) (lf 26941189316623)) (node (lf 12544200349672429617172) (lf 9224443983734231646244) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 3391789) (lf 9371927874227233570870))) (node (node (node (lf 94568470151309) (lf 88520081489932) (lf 94568470151309) (lf 94568470151309)) (node (lf 12416524441) (lf 747675611388231694) (lf 12416524441) (lf 12416524441)) (node (lf 14966972575) (lf 1062960569982271562) (lf 14966972575) (lf 14966972575)) (lf 9372080975723843518480)) (node (node (lf 15944730714125) (lf 137449758998554) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613893) (lf 1126010965704917012) (lf 1613893) (lf 1613893)) (lf 139104396091565) (lf 7527109337371195686940)) (node (node (lf 128104984289447) (lf 1157552661139882058) (lf 128104984289447) (lf 128104984289447)) (node (lf 130306155323533) (lf 909834881834975258) (lf 130306155323533) (lf 130306155323533)) (lf 16846119099) (lf 9150666011339979096094)) (node (node (lf 105015105872015) (lf 9224137723566407106568) (lf 105015105872015) (lf 105015105872015)) (node (lf 14899937495) (lf 1062940778772971558) (lf 14899937495) (lf 14899937495)) (lf 3457357) (lf 9371927876426256826426))) (node (node (node (lf 95668115996815) (lf 88520215707662) (lf 95668115996815) (lf 95668115996815)) (node (lf 4094074925) (lf 8560199055398266290190) (lf 4094074925) (lf 4094074925)) (node (lf 1810593) (lf 129750291808338) (lf 1810593) (lf 1810593)) (lf 9371720692151699734552)) (node (node (lf 52228882915343) (lf 1157532867514368038) (lf 52228882915343) (lf 52228882915343)) (node (lf 5772001351) (lf 1125990074983677974) (lf 5772001351) (lf 5772001351)) (lf 17114718415) (lf 9298140883638609985564)) (node (node (lf 3892690987) (lf 10805493842) (lf 3892690987) (lf 3892690987)) (node (lf 114912858267791) (lf 1126029657402867738) (lf 114912858267791) (lf 114912858267791)) (lf 1153061709118423230) (lf 9371765739143089799212)) (node (node (lf 11879702673) (lf 1071931486024613896) (lf 11879702673) (lf 11879702673)) (node (lf 14564368537) (lf 8781559999676346351658) (lf 14564368537) (lf 14564368537)) (lf 3391859) (lf 9372062994310682837068))) (node (node (node (lf 46732801155093) (lf 141300532297748) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228309039) (lf 111055640641556) (lf 4228309039) (lf 4228309039)) (lf 136905372803241) (lf 6198817663272125448220)) (node (node (lf 1319065) (lf 1157552658992398378) (lf 1319065) (lf 1319065)) (node (lf 110514274869385) (lf 909835981346619414) (lf 110514274869385) (lf 110514274869385)) (lf 1007699) (lf 7895990176750040891422)) (node (node (lf 103915460059301) (lf 1157562559026380908) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027448525) (lf 891802894092255268) (lf 14027448525) (lf 14027448525)) (lf 3547567) (lf 8043618181331607306286)) (node (node (lf 1387141674337476628) (lf 909804096046317580) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 137453719216330) (lf 9224263857341322543172) (lf 137453719216330) (lf 137453719216330)) (lf 3383707) (lf 9372026971011221946454))))) (node (node (node (node (node (lf 22541666230281) (lf 9372026973210245202010) (lf 22541666230281) (lf 22541666230281)) (node (lf 1548469) (lf 1062926485121810444) (lf 1548469) (lf 1548469)) (node (lf 6241869853) (lf 9224281871739832057924) (lf 6241869853) (lf 6241869853)) (lf 5829873768000938803216)) (node (node (lf 30238650343447) (lf 141303082745876) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819325111) (lf 5503139860) (lf 12819325111) (lf 12819325111)) (lf 131957033337000) (lf 7379409283991684235292)) (node (node (lf 3490021413) (lf 1157562554597195818) (lf 3490021413) (lf 3490021413)) (node (lf 8560262142083443769540) (lf 1044946171204288534) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16980287669) (lf 8043600158137004769310)) (node (node (lf 97318390243469) (lf 137449758998646) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027432081) (lf 9224281854147646013476) (lf 14027432081) (lf 14027432081)) (lf 3522833) (lf 8043744285419708792884))) (node (node (node (lf 24740957921293) (lf 1044923633363648520) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825639449) (lf 78070828679182) (lf 3825639449) (lf 3825639449)) (node (lf 8523604059) (lf 1071965570347974726) (lf 8523604059) (lf 8523604059)) (lf 7600842263873569800208)) (node (node (lf 972878685320454280) (lf 141298653020186) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 2105535) (lf 93463991631892) (lf 2105535) (lf 2105535)) (lf 62129722466349) (lf 8043555121041219354652)) (node (node (lf 26940786663461) (lf 1157552660871446598) (lf 26940786663461) (lf 26940786663461)) (node (lf 51132458688581) (lf 90165456699418) (lf 51132458688581) (lf 51132458688581)) (lf 13872528070709319761976) (lf 8043699237328807100446)) (node (node (lf 61026049810447) (lf 8781388844198808289288) (lf 61026049810447) (lf 61026049810447)) (node (lf 48934106587159) (lf 8781415882289246978086) (lf 48934106587159) (lf 48934106587159)) (lf 3391803) (lf 9371864826031473524794))) (node (node (node (lf 1171471) (lf 76971317141516) (lf 1171471) (lf 1171471)) (node (lf 67623924883483) (lf 765690009897746446) (lf 67623924883483) (lf 67623924883483)) (node (lf 1056857) (lf 1044946172144058442) (lf 1056857) (lf 1056857)) (lf 9371648634557661675544)) (node (node (lf 85837127663781805736280076) (lf 90170758676516) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 5637767237) (lf 137447141425172) (lf 5637767237) (lf 5637767237)) (lf 69826572574799) (lf 9297996768450533867548)) (node (node (lf 128105521160357) (lf 111061479899210) (lf 128105521160357) (lf 128105521160357)) (node (lf 8707854109071898132620) (lf 108859570569242) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 14020102025499227422780) (lf 9298059825442386935848)) (node (node (lf 8781505959233624260750) (lf 909801897023062024) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8120901717) (lf 9224434977634488516646) (lf 8120901717) (lf 8120901717)) (lf 3375457) (lf 9371909869724328706120))) (node (node (node (lf 1187857) (lf 882794047180668942) (lf 1187857) (lf 1187857)) (node (lf 8389107741) (lf 1062927584633438222) (lf 8389107741) (lf 8389107741)) (node (lf 1712289) (lf 1062977063327989864) (lf 1712289) (lf 1712289)) (lf 9150404799263056248856)) (node (node (lf 86441664369572614550765582) (lf 1157554857747251238) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1646665) (lf 909820588183601174) (lf 1646665) (lf 1646665)) (lf 62129722499121) (lf 6715371534432717832222)) (node (node (lf 26941055131685) (lf 141304022384722) (lf 26941055131685) (lf 26941055131685)) (node (lf 131405532684431) (lf 747687706016137252) (lf 131405532684431) (lf 131405532684431)) (lf 1056893) (lf 9371846803936382615596)) (node (node (lf 11879653521) (lf 639588120819515404) (lf 11879653521) (lf 11879653521)) (node (lf 51133398212635) (lf 1071950177185185834) (lf 51133398212635) (lf 51133398212635)) (lf 3473785) (lf 9371909873022863589454)))) (node (node (node (node (lf 39584029343753) (lf 88520082333708) (lf 39584029343753) (lf 39584029343753)) (node (lf 1499191) (lf 1062926485793112076) (lf 1499191) (lf 1499191)) (node (lf 6241755165) (lf 107760059039812) (lf 6241755165) (lf 6241755165)) (lf 8043483056850111528976)) (node (node (lf 29688827412503) (lf 141300532297750) (lf 29688827412503) (lf 29688827412503)) (node (lf 12819292319) (lf 137447140966420) (lf 12819292319) (lf 12819292319)) (lf 1941707) (lf 7895918118056491204636)) (node (node (lf 12080971941) (lf 1157552660737228868) (lf 12080971941) (lf 12080971941)) (node (lf 1663051) (lf 130849266352150) (lf 1663051) (lf 1663051)) (lf 16913170612) (lf 7379535385880762466334)) (node (node (lf 6936768500368374268044) (lf 7231763262812585050120) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107619411) (lf 90167872995364) (lf 6107619411) (lf 6107619411)) (lf 3490073) (lf 9371864823832450269238))) (node (node (node (lf 24191134990349) (lf 88519813808136) (lf 24191134990349) (lf 24191134990349)) (node (lf 8120639513) (lf 1125977980355690510) (lf 8120639513) (lf 8120639513)) (node (lf 8523603999) (lf 8781713137456840015942) (lf 8523603999) (lf 8523603999)) (lf 8043681215233716191248)) (node (node (lf 50031738724379) (lf 141300800765978) (lf 50031738724379) (lf 50031738724379)) (node (lf 1515697) (lf 107760058925076) (lf 1515697) (lf 1515697)) (lf 558507933760585772) (lf 7600842270470639566876)) (node (node (lf 57727112224777) (lf 108862456643654) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928551710733) (lf 909818389160312858) (lf 59928551710733) (lf 59928551710733)) (lf 69827377979483) (lf 8043744273325080887326)) (node (node (lf 97318524510351) (lf 8781397851398063046664) (lf 97318524510351) (lf 97318524510351)) (node (lf 65426781003847) (lf 882796794349125670) (lf 65426781003847) (lf 65426781003847)) (lf 3473729) (lf 8043735281518988918842))) (node (node (node (lf 43433863667727) (lf 1062938032141598732) (lf 43433863667727) (lf 43433863667727)) (node (lf 16845889723) (lf 8781532962685419290638) (lf 16845889723) (lf 16845889723)) (node (lf 1827033) (lf 9224444004624952574026) (lf 1827033) (lf 1827033)) (lf 8043492068447412797464)) (node (node (lf 990895282853224588) (lf 1157554857613033508) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 14228717765) (lf 137447141720084) (lf 14228717765) (lf 14228717765)) (lf 69276749652046) (lf 9371846795140289593372)) (node (node (lf 8560118005452542083208) (lf 141302814277714) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 61028197556295) (lf 129749620506650) (lf 61028197556295) (lf 61028197556295)) (lf 9445872513899808129212) (lf 9372026945722454507560)) (node (node (lf 3288702993) (lf 1062924286098554888) (lf 3288702993) (lf 3288702993)) (node (lf 8120901657) (lf 882798990956462122) (lf 8120901657) (lf 8120901657)) (lf 3490145) (lf 9298276015816687157320))) (node (node (node (lf 82209907429036952849072136) (lf 1157552657113350158) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16980091053) (lf 1044913186795225102) (lf 16980091053) (lf 16980091053)) (node (lf 66528037642281) (lf 1126027458379694184) (lf 66528037642281) (lf 66528037642281)) (lf 8043744270026546003992)) (node (node (lf 1318945) (lf 891806195512819754) (lf 1318945) (lf 1318945)) (node (lf 57729259986953) (lf 93466407550998) (lf 57729259986953) (lf 57729259986953)) (lf 132507192107241) (lf 6862963501421172195358)) (node (node (lf 59926403964941) (lf 127554154315880) (lf 59926403964941) (lf 59926403964941)) (node (lf 8781650092566125265038) (lf 9224137738959569895460) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2105597) (lf 9371873825534146887724)) (node (node (lf 1499317) (lf 747674509460684812) (lf 1499317) (lf 1499317)) (node (lf 50033349713947) (lf 9224416965435002257450) (lf 50033349713947) (lf 50033349713947)) (lf 3391869) (lf 9298239990318203011150)))) (node (node (node (node (lf 110512261177481) (lf 17247944737) (lf 110512261177481) (lf 110512261177481)) (node (lf 65425170161687) (lf 78066802130958) (lf 65425170161687) (lf 65425170161687)) (node (lf 16980353243) (lf 1062957272118689860) (lf 16980353243) (lf 16980353243)) (lf 7526983229984559317008)) (node (node (lf 13745439023113) (lf 141302814277654) (lf 13745439023113) (lf 13745439023113)) (node (lf 499761) (lf 90167872618516) (lf 499761) (lf 499761)) (lf 1958059) (lf 9297870667660967264284)) (node (node (lf 3624206375) (lf 107762945015876) (lf 3624206375) (lf 3624206375)) (node (lf 6040436811) (lf 127551268519958) (lf 6040436811) (lf 6040436811)) (lf 69827109511255) (lf 7896044219945569435678)) (node (node (lf 8707709974640019669132) (lf 74768535683080) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933972254741) (lf 8781713118765142343716) (lf 48933972254741) (lf 48933972254741)) (lf 3490077) (lf 8855401025763917086774))) (node (node (node (lf 112710479126669) (lf 725157614727577612) (lf 112710479126669) (lf 112710479126669)) (node (lf 16711622839) (lf 738668412133474318) (lf 16711622839) (lf 16711622839)) (node (lf 17114587351) (lf 9224444002425929318470) (lf 17114587351) (lf 17114587351)) (lf 9150666003643397701648)) (node (node (lf 49481915793435) (lf 129753177489434) (lf 49481915793435) (lf 49481915793435)) (node (lf 2105521) (lf 1044946171204288532) (lf 2105521) (lf 2105521)) (lf 16980484269) (lf 8043600157037493141532)) (node (node (lf 92919941079177) (lf 111061479604298) (lf 92919941079177) (lf 92919941079177)) (node (lf 100344827939109294114897932) (lf 93463991631898) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 69827243499579) (lf 9150566932148176764958)) (node (node (lf 131403384971431) (lf 7453250292487068925960) (lf 131403384971431) (lf 131403384971431)) (node (lf 65426780905495) (lf 909818392113397798) (lf 65426780905495) (lf 65426780905495)) (lf 3457353) (lf 8855419042361449857082))) (node (node (node (lf 96217938927759) (lf 1157562552583929868) (lf 96217938927759) (lf 96217938927759)) (node (lf 4094124077) (lf 891790797048430606) (lf 4094124077) (lf 4094124077)) (node (lf 1810649) (lf 127551268520018) (lf 1810649) (lf 1810649)) (lf 7895963151853741735960)) (node (node (lf 34636696870935) (lf 1157562554194542628) (lf 34636696870935) (lf 34636696870935)) (node (lf 47284235075655) (lf 909817289648668694) (lf 47284235075655) (lf 47284235075655)) (lf 140203907735759) (lf 8043744272225569259548)) (node (node (lf 32438747504683) (lf 141303082745938) (lf 32438747504683) (lf 32438747504683)) (node (lf 61028197523471) (lf 127551268519962) (lf 61028197523471) (lf 61028197523471)) (lf 115457138711704186634616894) (lf 7600842279266732589100)) (node (node (lf 7583703057) (lf 8781713103371979554824) (lf 7583703057) (lf 7583703057)) (node (lf 14564384921) (lf 8560181056392919564330) (lf 14564384921) (lf 14564384921)) (lf 3457393) (lf 9150666036628746534988))) (node (node (node (lf 7674638256168252833928) (lf 1125988427059118094) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228341807) (lf 1071934784559497230) (lf 4228341807) (lf 4228341807)) (node (lf 65978214719528) (lf 1126030756914577518) (lf 65978214719528) (lf 65978214719528)) (lf 9371927857734559154200)) (node (node (lf 270353) (lf 93467146076202) (lf 270353) (lf 270353)) (node (lf 114912455614661) (lf 1062957271447273494) (lf 114912455614661) (lf 114912455614661)) (lf 9445818463007429755056) (lf 6715398556030482104350)) (node (node (lf 90673421238059478307651596) (lf 1157555961956515948) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7583965257) (lf 9224254832549881741348) (lf 7583965257) (lf 7583965257)) (lf 3449251) (lf 7600878309163263246382)) (node (node (lf 1482805) (lf 765688907970199564) (lf 1482805) (lf 1482805)) (node (lf 122060556427466) (lf 1125993373519233066) (lf 122060556427466) (lf 122060556427466)) (lf 3506557) (lf 9298140915524447191126)))) (node (node (node (node (lf 109962438246537) (lf 747686057956655112) (lf 109962438246537) (lf 109962438246537)) (node (lf 12819292327) (lf 1125977980355641358) (lf 12819292327) (lf 12819292327)) (node (lf 14832738461) (lf 8707773038774536716358) (lf 14832738461) (lf 14832738461)) (lf 7600833256674315042832)) (node (node (lf 84628054252200188107194376) (lf 17247944726) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1564861) (lf 1071947978161569812) (lf 1564861) (lf 1564861)) (lf 1126030764565676202) (lf 9371702679952213475356)) (node (node (lf 11678318759) (lf 909835987185123398) (lf 11678318759) (lf 11678318759)) (node (lf 119860593524939) (lf 130849803452438) (lf 119860593524939) (lf 119860593524939)) (lf 69826975031351) (lf 9297996769550045495326)) (node (node (lf 61026184060967) (lf 74774709747720) (lf 61026184060967) (lf 61026184060967)) (node (lf 14564368581) (lf 1125990074984349732) (lf 14564368581) (lf 14564368581)) (lf 3506477) (lf 9372026953419035902006))) (node (node (node (lf 112160656195725) (lf 141296639623180) (lf 112160656195725) (lf 112160656195725)) (node (lf 16711622825) (lf 7231889366900686536718) (lf 16711622825) (lf 16711622825)) (node (lf 778333) (lf 1071967769371230282) (lf 778333) (lf 778333)) (lf 5829873772398985314328)) (node (node (lf 33537051025429) (lf 141304022384666) (lf 33537051025429) (lf 33537051025429)) (node (lf 46734412161093) (lf 127550328815636) (lf 46734412161093) (lf 46734412161093)) (lf 132507057627309) (lf 7822257242551085383708)) (node (node (lf 101716168335497) (lf 1062960573539254346) (lf 101716168335497) (lf 101716168335497)) (node (lf 130305886822541) (lf 107757643005978) (lf 130305886822541) (lf 130305886822541)) (lf 1144052860663316666) (lf 9372026940224896368670)) (node (node (lf 131403384938639) (lf 7453367386077380771848) (lf 131403384938639) (lf 131403384938639)) (node (lf 14497276102) (lf 1071947978161930278) (lf 14497276102) (lf 14497276102)) (lf 3490125) (lf 9150503904843137646664))) (node (node (node (lf 113260302041231) (lf 738678859104550926) (lf 113260302041231) (lf 113260302041231)) (node (lf 4094074909) (lf 8781559984283183562766) (lf 4094074909) (lf 4094074909)) (node (lf 1777873) (lf 1126029657402867794) (lf 1777873) (lf 1777873)) (lf 7600842268271616311320)) (node (node (lf 52231030431771) (lf 909818394999078950) (lf 52231030431771) (lf 52231030431771)) (node (lf 118211393167559) (lf 891803990382395414) (lf 118211393167559) (lf 118211393167559)) (lf 17114718383) (lf 9371927859933582409756)) (node (node (lf 102816082665643) (lf 17247944786) (lf 102816082665643) (lf 102816082665643)) (node (lf 122609439695047) (lf 130849803452442) (lf 122609439695047) (lf 122609439695047)) (lf 9445881521099197104318) (lf 8043618180232095678508)) (node (node (lf 16174686383) (lf 9224443968341068857352) (lf 16174686383) (lf 16174686383)) (node (lf 16711885001) (lf 909820591136653354) (lf 16711885001) (lf 16711885001)) (lf 3539315) (lf 9372081008709192351820))) (node (node (node (lf 46732801187861) (lf 111061479538708) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228309023) (lf 7919026196) (lf 4228309023) (lf 4228309023)) (lf 132506789159081) (lf 6346391615862070296604)) (node (node (lf 1319057) (lf 1062942981353209898) (lf 1319057) (lf 1319057)) (node (lf 119310502125705) (lf 108857154650134) (lf 119310502125705) (lf 119310502125705)) (lf 203417839386706) (lf 8043564129339985739806)) (node (node (lf 95119232770189) (lf 130852689199214) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448521) (lf 9224263839749136498724) (lf 14027448521) (lf 14027448521)) (lf 3408145) (lf 8855364992568851546158)) (node (node (lf 11363464596172608667668) (lf 8781559983183671934988) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 137453853434058) (lf 909834882371895364) (lf 137453853434058) (lf 137453853434058)) (lf 3408255) (lf 9298276023513268551766))))) (node (node (node (node (node (lf 40133852274697) (lf 9372063014101892137072) (lf 40133852274697) (lf 40133852274697)) (node (lf 1482917) (lf 1071933684510769164) (lf 1482917) (lf 1482917)) (node (lf 8389369941) (lf 1044942872669470788) (lf 8389369941) (lf 8389369941)) (lf 6420169578360718196752)) (node (node (lf 47830836387863) (lf 137449758998548) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819325103) (lf 127550328356884) (lf 12819325103) (lf 12819325103)) (lf 136355079848104) (lf 7526983236581629083676)) (node (node (lf 99517413531813) (lf 891820489163980868) (lf 99517413531813) (lf 99517413531813)) (node (lf 7969930299079227113608) (lf 111058593857558) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16913465556) (lf 8855256897381701435422)) (node (node (lf 103915460010125) (lf 141304022384758) (lf 103915460010125) (lf 103915460010125)) (node (lf 16174948553) (lf 1044925280483426340) (lf 16174948553) (lf 16174948553)) (lf 3408153) (lf 9372026952319524274228))) (node (node (node (lf 42333143965709) (lf 1157552656710696968) (lf 42333143965709) (lf 42333143965709)) (node (lf 8120639541) (lf 1071934784021905422) (lf 8120639541) (lf 8120639541)) (node (lf 6376087583) (lf 108859570667590) (lf 6376087583) (lf 6376087583)) (lf 8855220860888101011472)) (node (node (lf 972878685320454280) (lf 107762944606234) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1548465) (lf 93466407550996) (lf 1548465) (lf 1548465)) (lf 68726792233005) (lf 9297933718055750565916)) (node (node (lf 22542605918217) (lf 1157554859894734918) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551710789) (lf 90167872618522) (lf 59928551710789) (lf 59928551710789)) (lf 1153058409375531192) (lf 9371864810638310735902)) (node (node (lf 34637770711055) (lf 738665113598590984) (lf 34637770711055) (lf 34637770711055)) (node (lf 48934106488855) (lf 9224137740059081523238) (lf 48934106488855) (lf 48934106488855)) (lf 3375425) (lf 8043708259921224646714))) (node (node (node (lf 25840603766799) (lf 88520081948684) (lf 25840603766799) (lf 25840603766799)) (node (lf 11585104751533025091626) (lf 7305793436785970806798) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 729121) (lf 8781713139655863271498) (lf 729121) (lf 729121)) (lf 6198817661073102192664)) (node (node (lf 85837127663781805736230924) (lf 141298250694692) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 117111747322053) (lf 129750291808276) (lf 117111747322053) (lf 117111747322053)) (lf 69826572574767) (lf 9371783744745506291740)) (node (node (lf 128104447385737) (lf 141300801126474) (lf 128104447385737) (lf 128104447385737)) (node (lf 8707854109071898083468) (lf 111056177938458) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 114852675792889672121417788) (lf 9371846801737359360040)) (node (node (lf 3288719405) (lf 8781559980984648679432) (lf 3288719405) (lf 3288719405)) (node (lf 5973385241) (lf 9224443984833743274022) (lf 5973385241) (lf 5973385241)) (lf 3408225) (lf 9150666034429723279432))) (node (node (node (lf 26939175854089) (lf 891801246435426318) (lf 26939175854089) (lf 26939175854089)) (node (lf 12685107373) (lf 1071934784022396942) (lf 12685107373) (lf 12685107373)) (node (lf 9445732885817342951584) (lf 9224435013918372233320) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 9371765728147973521432)) (node (node (lf 122608365592719) (lf 1071947981584711718) (lf 122608365592719) (lf 122608365592719)) (node (lf 44535120453701) (lf 93463991631894) (lf 44535120453701) (lf 44535120453701)) (lf 111225898279995991998988336) (lf 6862945487022662680606)) (node (node (lf 33538124898341) (lf 1157554862176436328) (lf 33538124898341) (lf 33538124898341)) (node (lf 8781650092566125297862) (lf 7453250307880231714852) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1056889) (lf 9150503889449974857772)) (node (node (lf 16174686377) (lf 909804095509020684) (lf 16174686377) (lf 16174686377)) (node (lf 67626206978075) (lf 93466407878698) (lf 67626206978075) (lf 67626206978075)) (lf 3506553) (lf 9298140911126400680014)))) (node (node (node (node (lf 39585103085577) (lf 10805583892) (lf 39585103085577) (lf 39585103085577)) (node (lf 31339772698647) (lf 9224434963340837355532) (lf 31339772698647) (lf 31339772698647)) (node (lf 8389369885) (lf 1126007667170099268) (lf 8389369885) (lf 8389369885)) (lf 9371648630159615164432)) (node (node (lf 47281013456919) (lf 111061479538710) (lf 47281013456919) (lf 47281013456919)) (node (lf 17114325175) (lf 909817289648668692) (lf 17114325175) (lf 17114325175)) (lf 1941675) (lf 8043492070646436053020)) (node (node (lf 12081004709) (lf 1062957275004371012) (lf 12081004709) (lf 12081004709)) (node (lf 50033081294923) (lf 7919517718) (lf 50033081294923) (lf 50033081294923)) (lf 138555109834932) (lf 7527109338470707314718)) (node (node (lf 8707709976289488486564) (lf 7305550239107557474312) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 49483795300435) (lf 1125990074984054820) (lf 49483795300435) (lf 49483795300435)) (lf 3522841) (lf 9371873831031705026614))) (node (node (node (lf 41783321034765) (lf 141296371941384) (lf 41783321034765) (lf 41783321034765)) (node (lf 12416639157) (lf 7231862345302922264590) (lf 12416639157) (lf 12416639157)) (node (lf 14967070935) (lf 1062958371630317638) (lf 14967070935) (lf 14967070935)) (lf 7600977371862391160848)) (node (node (lf 50031738740763) (lf 10805198874) (lf 50031738740763) (lf 50031738740763)) (node (lf 1515681) (lf 1071965570347876372) (lf 1515681) (lf 1515681)) (lf 68177036410924) (lf 8043564128240474112028)) (node (node (lf 89464347826477860678582280) (lf 141300532691014) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 59929625468997) (lf 91264968343578) (lf 59929625468997) (lf 59929625468997)) (lf 69827377979451) (lf 8855401012569777553438)) (node (node (lf 97318524477583) (lf 747672312853348360) (lf 97318524477583) (lf 97318524477583)) (node (lf 47834326425623) (lf 891803991187963942) (lf 47834326425623) (lf 47834326425623)) (lf 3506497) (lf 8043744288718243676218))) (node (node (node (lf 25290780835855) (lf 1157554856002420748) (lf 25290780835855) (lf 25290780835855)) (node (lf 16845856939) (lf 882783600209592334) (lf 16845856939) (lf 16845856939)) (node (lf 1827025) (lf 1126010965705277514) (lf 1827025) (lf 1827025)) (lf 8855148807692109463576)) (node (node (lf 990895282853224588) (lf 1157555957124677668) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 14228750533) (lf 5503139862) (lf 14228750533) (lf 14228750533)) (lf 61580100878382) (lf 8043699236229295472668)) (node (node (lf 8560118009301034123400) (lf 129749620506657) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 43435743043599) (lf 130849266352154) (lf 43435743043599) (lf 43435743043599)) (lf 69827243729007) (lf 9372062974519473537064)) (node (node (lf 7583703085) (lf 1071931485487513608) (lf 7583703085) (lf 7583703085)) (node (lf 14564384981) (lf 8781532978078582079530) (lf 14564384981) (lf 14564384981)) (lf 3514795) (lf 9372062992111659581512))) (node (node (node (lf 82209907429036952849055752) (lf 1071945231530573838) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16980091037) (lf 9224416950041839468558) (lf 16980091037) (lf 16980091037)) (node (lf 62129453998121) (lf 1071986461606002796) (lf 62129453998121) (lf 62129453998121)) (lf 8855401009271242670104)) (node (node (lf 270367) (lf 909820594022334506) (lf 270367) (lf 270367)) (node (lf 48933166948361) (lf 1125993373518610454) (lf 48933166948361) (lf 48933166948361)) (lf 9445818464107210014928) (lf 7527046288075924013086)) (node (node (lf 33538124849165) (lf 141302814392424) (lf 33538124849165) (lf 33538124849165)) (node (lf 5436465169) (lf 882795692421578788) (lf 5436465169) (lf 5436465169)) (lf 2105593) (lf 9371927868729675431980)) (node (node (lf 1532085) (lf 8781397853597086302220) (lf 1532085) (lf 1532085)) (node (lf 67626072694811) (lf 1062942978467528746) (lf 67626072694811) (lf 67626072694811)) (lf 3416479) (lf 9372081009808703979598)))) (node (node (node (node (lf 110512261243017) (lf 137449759055994) (lf 110512261243017) (lf 110512261243017)) (node (lf 65424633159703) (lf 78067070566414) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832804045) (lf 1071964471373447236) (lf 14832804045) (lf 14832804045)) (lf 8043492064049366286352)) (node (node (lf 31337759301653) (lf 141303082745878) (lf 31337759301653) (lf 31337759301653)) (node (lf 466993) (lf 1125990074983677972) (lf 466993) (lf 466993)) (lf 2056395) (lf 9371657643955939688476)) (node (node (lf 3624255527) (lf 141300398473284) (lf 3624255527) (lf 3624255527)) (node (lf 120410416455883) (lf 1126027458379579414) (lf 120410416455883) (lf 120410416455883)) (lf 66528440148023) (lf 8043618172535514284062)) (node (node (lf 8707709976289488437388) (lf 909801896485748744) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 51132995510293) (lf 1062939679932645412) (lf 51132995510293) (lf 51132995510293)) (lf 3490079) (lf 9150548930943806783542))) (node (node (node (lf 112711552868493) (lf 88520081457164) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416622761) (lf 7231871352502177021966) (lf 12416622761) (lf 12416622761)) (node (lf 14967038111) (lf 1126008766682021958) (lf 14967038111) (lf 14967038111)) (lf 9372026932528314974224)) (node (node (lf 49481915809819) (lf 141303082745882) (lf 49481915809819) (lf 49481915809819)) (node (lf 2105505) (lf 1071967769371164692) (lf 2105505) (lf 2105505)) (lf 15906480301) (lf 9371765730346996776988)) (node (node (lf 128104447402149) (lf 141300800831562) (lf 128104447402149) (lf 128104447402149)) (node (lf 121509793849541) (lf 93466407551002) (lf 121509793849541) (lf 121509793849541)) (lf 17114833147) (lf 9298140884738121613342)) (node (node (lf 105015105904783) (lf 765686708946944008) (lf 105015105904783) (lf 105015105904783)) (node (lf 122060287959238) (lf 9224281855247157641254) (lf 122060287959238) (lf 122060287959238)) (lf 3539273) (lf 9150566947541339553850))) (node (node (node (lf 113810124972175) (lf 88520215658510) (lf 113810124972175) (lf 113810124972175)) (node (lf 4094124061) (lf 891790799464349710) (lf 4094124061) (lf 4094124061)) (node (lf 1810641) (lf 1126027458379579474) (lf 1810641) (lf 1810641)) (lf 8043537104443686584344)) (node (node (lf 52228882915351) (lf 765703206922960934) (lf 52228882915351) (lf 52228882915351)) (node (lf 5235081287) (lf 90165456699414) (lf 5235081287) (lf 5235081287)) (lf 140203907735727) (lf 8855419025868775440412)) (node (node (lf 3087368235) (lf 130850541650002) (lf 3087368235) (lf 3087368235)) (node (lf 61029271330831) (lf 1126027458379579418) (lf 61029271330831) (lf 61029271330831)) (lf 115457138711704186097745982) (lf 8855220876281263800364)) (node (node (lf 11879702701) (lf 1062924286769856520) (lf 11879702701) (lf 11879702701)) (node (lf 14564368585) (lf 891806192627138602) (lf 14564368585) (lf 14564368585)) (lf 3482023) (lf 9372026965513663807564))) (node (node (node (lf 29139004497941) (lf 93469293232148) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228341791) (lf 9224443971639603740686) (lf 4228341791) (lf 4228341791)) (lf 61579698176040) (lf 9372026936926361485336)) (node (node (lf 1319071) (lf 141298653347882) (lf 1319071) (lf 1319071)) (node (lf 119310502125765) (lf 1071964470836232214) (lf 119310502125765) (lf 119310502125765)) (lf 1007735) (lf 6862972508620426952734)) (node (node (lf 90673421238059478307602444) (lf 141303082827884) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5436416017) (lf 891802891676336164) (lf 5436416017) (lf 5436416017)) (lf 3482023) (lf 7896026214343152943150)) (node (node (lf 31339638464533) (lf 882782498282045452) (lf 31339638464533) (lf 31339638464533)) (node (lf 137453853442267) (lf 7453376426261984362564) (lf 137453853442267) (lf 137453853442267)) (lf 3539325) (lf 9371927891819419615318)))) (node (node (node (node (lf 109962438312073) (lf 74772293885960) (lf 109962438312073) (lf 109962438312073)) (node (lf 104465954168998) (lf 765690004797308942) (lf 104465954168998) (lf 104465954168998)) (node (lf 16980353181) (lf 8781560015069509140550) (lf 16980353181) (lf 16980353181)) (lf 8043555114444149587984)) (node (node (lf 101165808427144) (lf 137449758998550) (lf 101165808427144) (lf 101165808427144)) (node (lf 1564857) (lf 91267384262676) (lf 1564857) (lf 1564857)) (lf 1941613) (lf 6862963500321660567580)) (node (node (lf 12215189671) (lf 1157536168196784198) (lf 12215189671) (lf 12215189671)) (node (lf 1679437) (lf 1126030756914511894) (lf 1679437) (lf 1679437)) (lf 2039929) (lf 9371783745845017919518)) (node (node (lf 34637770743847) (lf 1125974681820807176) (lf 34637770743847) (lf 34637770743847)) (node (lf 14832804037) (lf 7231889380094826070054) (lf 14832804037) (lf 14832804037)) (lf 3424565) (lf 9372062982216054931510))) (node (node (node (lf 112161729937549) (lf 765700456734605324) (lf 112161729937549) (lf 112161729937549)) (node (lf 1531963) (lf 7453250295785603809294) (lf 1531963) (lf 1531963)) (node (lf 778321) (lf 111058593923146) (lf 778321) (lf 778321)) (lf 6862891440528599253016)) (node (node (lf 51129237069845) (lf 747687708901818404) (lf 51129237069845) (lf 51129237069845)) (node (lf 46184589230149) (lf 129749620506644) (lf 46184589230149) (lf 46184589230149)) (lf 139104127393965) (lf 8043618171436002656284)) (node (node (lf 128104447402121) (lf 1157554860163170378) (lf 128104447402121) (lf 128104447402121)) (node (lf 130306960629901) (lf 107760058925082) (lf 130306960629901) (lf 130306960629901)) (lf 2072701) (lf 7896026211044618059816)) (node (node (lf 8781505959783715651750) (lf 882780299258789896) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122060287959238) (lf 91267384623142) (lf 122060287959238) (lf 122060287959238)) (lf 3359055) (lf 9371864833728054919240))) (node (node (node (lf 113261375783055) (lf 747686058359308302) (lf 113261375783055) (lf 113261375783055)) (node (lf 8389107765) (lf 909805197973864462) (lf 8389107765) (lf 8389107765)) (node (lf 2105561) (lf 130849803452498) (lf 2105561) (lf 2105561)) (lf 7895990173451506008088)) (node (node (lf 34636696838159) (lf 91270270304294) (lf 34636696838159) (lf 34636696838159)) (node (lf 13826064583) (lf 91264968343574) (lf 13826064583) (lf 13826064583)) (lf 16040714415) (lf 9372026939125384740892)) (node (node (lf 12550774955) (lf 137447141425185) (lf 12550774955) (lf 12550774955)) (node (lf 131405532717255) (lf 137447141720090) (lf 131405532717255) (lf 131405532717255)) (lf 1153061708313116862) (lf 9371783753541599313964)) (node (node (lf 11879686313) (lf 1125974681821560840) (lf 11879686313) (lf 11879686313)) (node (lf 14564270233) (lf 9224281857446180896810) (lf 14564270233) (lf 14564270233)) (lf 3408249) (lf 8043744299713359953998))) (node (node (node (lf 28589181566997) (lf 10805198868) (lf 28589181566997) (lf 28589181566997)) (node (lf 4228243487) (lf 137447140933652) (lf 4228243487) (lf 4228243487)) (lf 136904835670185) (lf 6420178592157042720796)) (node (node (lf 1351717) (lf 1071950180607967274) (lf 1351717) (lf 1351717)) (node (lf 128106595147913) (lf 1071965570347876374) (lf 128106595147913) (lf 128106595147913)) (lf 16980582613) (lf 8855220868584682405918)) (node (node (lf 130303739125925) (lf 141303217045614) (lf 130303739125925) (lf 130303739125925)) (node (lf 16174948559) (lf 909817290185850916) (lf 16174948559) (lf 16174948559)) (lf 3440913) (lf 9298086850338686091310)) (node (node (lf 12416622757) (lf 909804098462236684) (lf 12416622757) (lf 12416622757)) (node (lf 6241869909) (lf 8707773037675025088580) (lf 6241869909) (lf 6241869909)) (lf 3441023) (lf 9372062999808240975958))))) (node (node (node (node (node (lf 40134926082057) (lf 9372081028500401651824) (lf 40134926082057) (lf 40134926082057)) (node (lf 12416622757) (lf 76973733462028) (lf 12416622757) (lf 12416622757)) (node (lf 6241820701) (lf 1062957271447388228) (lf 6241820701) (lf 6241820701)) (lf 6862891436130552741904)) (node (node (lf 47832447000599) (lf 141298250317846) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819325087) (lf 130849265893396) (lf 12819325087) (lf 12819325087)) (lf 1958125) (lf 7600770212876601507868)) (node (node (lf 98967590600869) (lf 909834887673495620) (lf 98967590600869) (lf 98967590600869)) (node (lf 8560262142083443769480) (lf 127550328815638) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16913465524) (lf 9150404802561591132190)) (node (node (lf 130304812884133) (lf 630578720125583368) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027399313) (lf 1062939679261343780) (lf 14027399313) (lf 14027399313)) (lf 3424537) (lf 9372080995515052818484))) (node (node (node (lf 42334217707533) (lf 1157554855733985288) (lf 42334217707533) (lf 42334217707533)) (node (lf 3825541145) (lf 1125977980355657742) (lf 3825541145) (lf 3825541145)) (node (lf 8523604055) (lf 1126008766681727046) (lf 8523604055) (lf 8523604055)) (lf 9371765723749927010320)) (node (node (lf 32437673631771) (lf 108862456250394) (lf 32437673631771) (lf 32437673631771)) (node (lf 1548449) (lf 1125993373518610452) (lf 1548449) (lf 1548449)) (lf 68177238007852) (lf 9371720694350722990108)) (node (node (lf 57727112241189) (lf 1071965573770756166) (lf 57727112241189) (lf 57727112241189)) (node (lf 42336231399437) (lf 1125990074983677978) (lf 42336231399437) (lf 42336231399437)) (lf 2056315) (lf 8043708244528061857822)) (node (node (lf 61027123585063) (lf 7453232278088559411208) (lf 61027123585063) (lf 61027123585063)) (node (lf 65426915254295) (lf 882796791933206566) (lf 65426915254295) (lf 65426915254295)) (lf 3408193) (lf 9298086856935755857978))) (node (node (node (lf 43432789811215) (lf 76974471659532) (lf 43432789811215) (lf 43432789811215)) (node (lf 11585104751533025091610) (lf 7453367389375915655182) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 106390194915959185433296928) (lf 1062960570653573194) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 6420178589958019465240)) (node (node (lf 120957017759884) (lf 1044925284308811812) (lf 120957017759884) (lf 120957017759884)) (node (lf 116561924391109) (lf 130849803452436) (lf 116561924391109) (lf 116561924391109)) (lf 62129856700463) (lf 8043681221830785957916)) (node (node (lf 6789194545579406164104) (lf 1126010968322555978) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1695823) (lf 111058593857562) (lf 1695823) (lf 1695823)) (lf 14020102025498287898684) (lf 9150503887250951602216)) (node (node (lf 3288719401) (lf 909801899438981128) (lf 3288719401) (lf 3288719401)) (node (lf 8120901705) (lf 1125991174495977510) (lf 8120901705) (lf 8120901705)) (lf 3440993) (lf 9298239987019668127816))) (node (node (node (lf 26939175837705) (lf 909815644944941070) (lf 26939175837705) (lf 26939175837705)) (node (lf 12685058221) (lf 78073245089806) (lf 12685058221) (lf 12685058221)) (node (lf 1908841) (lf 1071984262582747240) (lf 1908841) (lf 1908841)) (lf 8043618169236979400728)) (node (node (lf 122058542678175) (lf 1157562554328760358) (lf 122058542678175) (lf 122058542678175)) (node (lf 57729259987013) (lf 1044928579017981974) (lf 57729259987013) (lf 57729259987013)) (lf 111225898279995991730552880) (lf 7895963155152276619294)) (node (node (lf 24741897609229) (lf 1071984265468428392) (lf 24741897609229) (lf 24741897609229)) (node (lf 8191291231262545068174) (lf 765702102109732900) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1056881) (lf 9371864818334892130348)) (node (node (lf 16174686353) (lf 7305649320498383061004) (lf 16174686353) (lf 16174686353)) (node (lf 52232909840411) (lf 1125993373518938154) (lf 52232909840411) (lf 52232909840411)) (lf 3539321) (lf 9371927887421373104206)))) (node (node (node (node (lf 39585103151113) (lf 93469293944874) (lf 39585103151113) (lf 39585103151113)) (node (lf 65424767508503) (lf 9224443970540092112908) (lf 65424767508503) (lf 65424767508503)) (node (lf 14832853205) (lf 1044942873609175108) (lf 14832853205) (lf 14832853205)) (lf 6346391609265000529936)) (node (node (lf 47282624069655) (lf 10805198870) (lf 47282624069655) (lf 47282624069655)) (node (lf 12819226783) (lf 90165456699412) (lf 12819226783) (lf 12819226783)) (lf 2056431) (lf 8855148809891132719132)) (node (node (lf 1368103) (lf 1157554859760517188) (lf 1368103) (lf 1368103)) (node (lf 5235114059) (lf 137447141425174) (lf 5235114059) (lf 5235114059)) (lf 8523817079) (lf 7600896314765679738910)) (node (node (lf 8707655931444491223180) (lf 639585919380340744) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1744981) (lf 8781695104366632828964) (lf 1744981) (lf 1744981)) (lf 3391773) (lf 9371900852629469298742))) (node (node (node (lf 41784394776589) (lf 1125988426656464904) (lf 41784394776589) (lf 41784394776589)) (node (lf 12416639145) (lf 738668409717555214) (lf 12416639145) (lf 12416639145)) (node (lf 14967070927) (lf 9224434995226674561094) (lf 14967070927) (lf 14967070927)) (lf 9371864802941729341456)) (node (node (lf 31887850700827) (lf 17247649818) (lf 31887850700827) (lf 31887850700827)) (node (lf 2105529) (lf 108859570569236) (lf 2105529) (lf 2105529)) (lf 16175177933) (lf 6862999529118679597084)) (node (node (lf 97318121824421) (lf 1126008769299300422) (lf 97318121824421) (lf 97318121824421)) (node (lf 59928551661581) (lf 91267384262682) (lf 59928551661581) (lf 59928551661581)) (lf 68727731871803) (lf 9371909846634584522782)) (node (node (lf 105015105904807) (lf 9224119709167897591816) (lf 105015105904807) (lf 105015105904807)) (node (lf 65426781003799) (lf 891803993603883046) (lf 65426781003799) (lf 65426781003799)) (lf 3522881) (lf 9298122885732774887482))) (node (node (node (lf 42882966880271) (lf 1071945231396356108) (lf 42882966880271) (lf 42882966880271)) (node (lf 1126004373065261226) (lf 9224254820455253835790) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 2105567) (lf 1062977062656868434) (lf 2105567) (lf 2105567)) (lf 9371657641756916432920)) (node (node (lf 1302559) (lf 141298250989604) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 7919058966) (lf 1630279) (lf 1630279)) (lf 69276682272814) (lf 9371864809538799108124)) (node (node (lf 8560118009301034107016) (lf 129753177489490) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 61029271330891) (lf 7919517722) (lf 61029271330891) (lf 61029271330891)) (lf 69826975227999) (lf 9372080988917983051816)) (node (node (lf 3288670225) (lf 74774710206472) (lf 3288670225) (lf 3288670225)) (node (lf 14564384969) (lf 882798993372381226) (lf 14564384969) (lf 14564384969)) (lf 3539297) (lf 9372081006510169096264))) (node (node (node (lf 79724190736521) (lf 88520216461326) (lf 79724190736521) (lf 79724190736521)) (node (lf 9298010295745849426076) (lf 1062927585304739854) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 66527500509225) (lf 9224444023316650246252) (lf 66527500509225) (lf 66527500509225)) (lf 9371909843336049639448)) (node (node (lf 270365) (lf 93463991631905) (lf 270365) (lf 270365)) (node (lf 57729259970569) (lf 909834881834975254) (lf 57729259970569) (lf 57729259970569)) (lf 9445818464107209818288) (lf 8043555122140730982430)) (node (node (lf 59926403915789) (lf 1126027460996972648) (lf 59926403915789) (lf 59926403915789)) (node (lf 7583965261) (lf 8781532974780047196196) (lf 7583965261) (lf 7583965261)) (lf 2105585) (lf 9372026947921477763116)) (node (node (lf 1532087) (lf 747674511876603916) (lf 1532087) (lf 1532087)) (node (lf 67626072629275) (lf 1071950177722286122) (lf 67626072629275) (lf 67626072629275)) (lf 3441021) (lf 9372026969911710318676)))) (node (node (node (node (lf 92369178460297) (lf 725157614459142152) (lf 92369178460297) (lf 92369178460297)) (node (lf 11437512784544570728470) (lf 891790796242714638) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 16980353237) (lf 1126007667170394180) (lf 16980353237) (lf 16980353237)) (lf 9371657637358869921808)) (node (node (lf 84628054252200188107210772) (lf 130852689133590) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1056825) (lf 909818389160312852) (lf 1056825) (lf 1056825)) (lf 2056363) (lf 6862945485923151052828)) (node (node (lf 100617059377319) (lf 1126007669787672644) (lf 100617059377319) (lf 100617059377319)) (node (lf 14698520779) (lf 129750291808278) (lf 14698520779) (lf 14698520779)) (lf 8523800663) (lf 8855274911780210950174)) (node (node (lf 1433647) (lf 74772293779464) (lf 1433647) (lf 1433647)) (node (lf 12544200349672429731860) (lf 1071946879187402788) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3424553) (lf 9371909859828724056118))) (node (node (node (lf 112711552966797) (lf 141296639590412) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416622745) (lf 747675608972312590) (lf 12416622745) (lf 12416622745)) (node (lf 17114587343) (lf 1044946171204354122) (lf 17114587343) (lf 17114587343)) (lf 9298275985030361579536)) (node (node (lf 1286173) (lf 10805493786) (lf 1286173) (lf 1286173)) (node (lf 9445588753034933305504) (lf 111058593857556) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 139104396091597) (lf 7379535384781250838556)) (node (node (lf 97318121824393) (lf 1044946175029739594) (lf 97318121824393) (lf 97318121824393)) (node (lf 112713566560397) (lf 891820483057057818) (lf 112713566560397) (lf 112713566560397)) (lf 16980598971) (lf 9371927861033094037534)) (node (node (lf 131403384971407) (lf 765686711362863112) (lf 131403384971407) (lf 131403384971407)) (node (lf 122060287959238) (lf 1044926379995054118) (lf 122060287959238) (lf 122060287959238)) (lf 3391821) (lf 9298140900131284402234))) (node (node (node (lf 113811198713999) (lf 88520215674894) (lf 113811198713999) (lf 113811198713999)) (node (lf 8389107771) (lf 909805195557945358) (lf 8389107771) (lf 8389107771)) (node (lf 2105565) (lf 1071986461069115474) (lf 2105565) (lf 2105565)) (lf 8855193843688383250456)) (node (node (lf 34636696870927) (lf 1157518573862993958) (lf 34636696870927) (lf 34636696870927)) (node (lf 5771952199) (lf 90167872618518) (lf 5771952199) (lf 5771952199)) (lf 132507191861423) (lf 9150566931048665137180)) (node (node (lf 3892674603) (lf 141303216980050) (lf 3892674603) (lf 3892674603)) (node (lf 100949364644900102929432590) (lf 129750291808282) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1153061709118554334) (lf 9371729710346070769708)) (node (node (lf 11879702697) (lf 9224434961141814099976) (lf 11879702697) (lf 11879702697)) (node (lf 16711885013) (lf 909820588720734250) (lf 16711885013) (lf 16711885013)) (lf 3506545) (lf 9298276018015710412876))) (node (node (node (lf 46731190542357) (lf 107762944606228) (lf 46731190542357) (lf 46731190542357)) (node (lf 8523341883) (lf 1125977980356444174) (lf 8523341883) (lf 8523341883)) (lf 136905372803273) (lf 9372080980121890029592)) (node (node (lf 1319069) (lf 1044928582843695146) (lf 1319069) (lf 1319069)) (node (lf 128106595147973) (lf 107760058925078) (lf 128106595147973) (lf 128106595147973)) (lf 974931) (lf 7600842271570151194654)) (node (node (lf 97318390292645) (lf 1126029660020228204) (lf 97318390292645) (lf 97318390292645)) (node (lf 7583965201) (lf 8707755005684329529380) (lf 7583965201) (lf 7583965201)) (lf 3514795) (lf 9371765740242601426990)) (node (node (lf 33538661720085) (lf 891789697536802828) (lf 33538661720085) (lf 33538661720085)) (node (lf 1126021967399051466) (lf 891820483862380612) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3359103) (lf 9150666042126304673878)))) (node (node (node (node (lf 900812294652559497) (lf 88519813513224) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 3825655861) (lf 882783596853772302) (lf 3825655861) (lf 3825655861)) (node (lf 6376087639) (lf 909835984299442246) (lf 6376087639) (lf 6376087639)) (lf 9371720687753653223440)) (node (node (lf 118757994471560) (lf 141298250317850) (lf 118757994471560) (lf 118757994471560)) (node (lf 1564849) (lf 1125991174495322132) (lf 1564849) (lf 1564849)) (lf 68727060930637) (lf 7527046286976412385308)) (node (node (lf 12215238823) (lf 108862456348742) (lf 12215238823) (lf 12215238823)) (node (lf 44535388921925) (lf 137447141720086) (lf 44535388921925) (lf 44535388921925)) (lf 13872528070710259417144) (lf 8043681222930297585694)) (node (node (lf 25841409253391) (lf 7453223270889304653832) (lf 25841409253391) (lf 25841409253391)) (node (lf 120960776315076) (lf 7305676356389798494246) (lf 120960776315076) (lf 120960776315076)) (lf 3506487) (lf 9372080996614564446262))) (node (node (node (lf 112161730035853) (lf 882794047046451212) (lf 112161730035853) (lf 112161730035853)) (node (lf 33539064422427) (lf 765690007481827342) (lf 33539064422427) (lf 33539064422427)) (node (lf 761945) (lf 1126010965704982602) (lf 761945) (lf 761945)) (lf 7526974227183351070744)) (node (node (lf 33537051025421) (lf 1157533966891794468) (lf 33537051025421) (lf 33537051025421)) (node (lf 5100863557) (lf 130849266352148) (lf 5100863557) (lf 5100863557)) (lf 1135039063399170220) (lf 8855274910680699322396)) (node (node (lf 128104984289445) (lf 1071967772794011722) (lf 128104984289445) (lf 128104984289445)) (node (lf 8707854109071898132676) (lf 1126007667169984538) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 14020102025499227553884) (lf 9371765736944066543656)) (node (node (lf 8781442908838841073806) (lf 7453376393276635529224) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14899929286) (lf 1125991174495682598) (lf 14899929286) (lf 14899929286)) (lf 3391829) (lf 8855365006862502707272))) (node (node (node (lf 927837191354318991) (lf 1157516373229092878) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 4094009373) (lf 9224281842053018107918) (lf 4094009373) (lf 4094009373)) (node (lf 1777825) (lf 1126030756914511954) (lf 1777825) (lf 1777825)) (lf 7896026202248525037592)) (node (node (lf 52228882882575) (lf 1044926383820439590) (lf 52228882882575) (lf 52228882882575)) (node (lf 14362935495) (lf 91267384262678) (lf 14362935495) (lf 14362935495)) (lf 1144046262788145326) (lf 9372062967922403770396)) (node (node (lf 102266259734699) (lf 137449758998610) (lf 102266259734699) (lf 102266259734699)) (node (lf 113813078204559) (lf 7453232293481722200100) (lf 113813078204559) (lf 113813078204559)) (lf 2105473) (lf 9150485875051465343020)) (node (node (lf 11879686289) (lf 639588114242846732) (lf 11879686289) (lf 11879686289)) (node (lf 1794139) (lf 1044928579018309674) (lf 1794139) (lf 1794139)) (lf 3424633) (lf 9150548944137946316878))) (node (node (node (lf 46181367611413) (lf 17247649812) (lf 46181367611413) (lf 46181367611413)) (node (lf 8523341871) (lf 91262015455252) (lf 8523341871) (lf 8523341871)) (lf 136355549880520) (lf 6641539521041959993372)) (node (node (lf 2953117733) (lf 93466407551009) (lf 2953117733) (lf 2953117733)) (node (lf 128107132035269) (lf 108859570569238) (lf 128107132035269) (lf 128107132035269)) (lf 16980582581) (lf 6862999530218191224862)) (node (node (lf 103915460059277) (lf 1126030759531855982) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027448465) (lf 8781559996377811468324) (lf 14027448465) (lf 14027448465)) (lf 3457297) (lf 9298276001523035996206)) (node (node (lf 1515701) (lf 9224281840953506480140) (lf 1515701) (lf 1515701)) (node (lf 6241869901) (lf 8781560013969997512772) (lf 6241869901) (lf 6241869901)) (lf 3506559) (lf 9372081014206750490710))))))
set_option maxRecDepth 524288 in
private def p19800 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15ac15982a9097e14342468c8d03151436010856b0ade12fc0c0849d0ad2115c15a82a90912122c28680c90d9d15ce2c785ed0b0914362b4856b0fb6157c22b844f05520a8c077840d04c6151c2f985770b26030c12783f70f4602ac3e843c38aea174a1a7c48d03150cc605b81610942008c020884c83a3113c15a82a301cd038629182f10bc617542d9405381c215b42b7805308fd03a622e82b5055e0282070c5690ade1e6c2b5879f0f3215b43ce80530f1211a44b2849f0f1612843ac83c708ba0ad415781d1004200d401b86270d6a038407441d18ad215bc3cd856d0f3a014c3c484691102115c15a82a91092033435a80b91161038611580a10cc9014e2b6856b0a0a1184070800108ba014c1838467069e0ae42b4856f0f3607443c5836f0ad61e7c24f84090abe0f0c01083330b6e16e42b885750ba217c427482930a8d014e1a782b90f3215a42b7879b0ad61e7c0e8878b093e20441b7840901c200042b6879d0abe0acc15782a305ee2594235873f029e053408f83c300420ccc19885b70ae215ec2e285d1088e014c313803d03a601a40bd8cbc80a715a423082b5056601c402b805319a90f0e2b481d10f1603840008461056a0acc0398cd30c4d0d3e22e8457073d074607080010ade15b4230845d03a2339416284810611074607080010f3215a422e82b5055e074444180a50cca024c44a41d181c200043cc85690ade1e6c2b5879f08c2117422b84a119d21d64668862703a20d141848021006e119c35a80e90663038400085690ada1e7422e82b5055e0f2c67340e98ad615a43cf8263081a15bc3cd837703a603cc2b6879d0abe0ad429185dd0bbe15c42b9858f0afa171c0618069088e036402180e90e1107462b4856f0f3615ac3cf84a10eb233a407080010ada1e742af845d08ae0ad415782a905720b143c783c3080a074423385230bba15c42df8399014a199403b8cb083a315ac2b4879f058a15b42b7879b01c20004250875905660abc675814e81c31e642b4856d0f3a15bc3cd856b0f3e118422e82b3055e3384233846b0e7e03844138309029e128424f87590f160414162850c81c315a42b7879b0ada1e74670846b0e7e119c3cc856b0f3e157c0e88ce3002a004c332862701e20f2c1bb80e10f16102424f8cd3004201b42bd857d0afe16042b885730aea15dc2db85870b92175c19983310132111c27282b9069e1e3463a8797076225d2669c5690ade1e6c2b5879f093e1e64426802519dd03862b4856f0f3615b43ce8ce108d61cfc0098627002a199467181d10f32118422b80e1068a0b146698ced0eb2008c677cccb0d6933b62b4856f0f3615b43ce846b0e7e1e642b582b305520654675c1050a19334e2b585690f3e15b43cc856f0f360acc154884d094214343ac8105032903862b4856f0f360ddc2b6879d079603c422b82b505520084036857d0afe15cc2ba85870b56172404c8cd30ad615a43cf855f089e0ad4151840d04c6111c14c80e101ce1c22670c45d08ae3394670839e99d315a42b6879d08ba0ad4157822b19c6339e052866499cb15b42b5850499c708a4115873f002a19920e8c1d103a61cfc009862699c31e642b4856f0f3615ac3cf82c50f16127c413830112c9337e1f7893499bb074c1bb84e8996332c435a4cdb84c61034291854719b3177466bc5ed0bd5334623082b5056600d40394ccf83e6141a65ec4e5008613040e0458d8af216323ccc7990ada15ac2828569093a117422b839f067633443c547998ada15ac2468489191a141424585690f3a15bc3cd846108ae113c15982a90316333c25f8cbd0f120fc4234879912e224e41f4894a99ab1e34214870899a315a42b7879b06de15ac3cf80210ada115c15a82a90a0a3344669c0c90d693346204855f08ba115c13185470be215d42dc833305720e7a667c56d0ad615bc230845705660aa40c584bf091611fc1a08ccd858a1412665c457056a0aa40664cc992620d2c4c04cc792a613dc4ba4cb989f2255a352c1dd020a32e2130c26104ae094c35242618d3a09843614cc5996616a2074c2a3089e03a2661c1170439330607b80c8997f067c08844f38ade0e142794cbd858a10541a04cbb8ade13ca2d3c5a7053132e608f81468bf317e414c4cb7820a053a65ac5790b9d32ce2b985de8b3317b42cc4cb1806e032a2e5c5ed0b7d16ee2bb85cb088d166e1308175881212940ba83330b3617342dd45f98b4a17de2fc85f6862b0c541f94caf971a0fac5c148d78496086c0f848d191a2234c15b40a381f2028c22e82b68b3b17842ce409d81f20272322c0f501f2191246ac8d511ae0ada656c20503e1028e07c80a287530ea41d184468b4317e42d04cab8bda163a654c56709ce329e14c85d30baa16aa3f6c5630ace129a2dec5f90b791fae2b7856b0ad21fb426287ea994b115c22783f49947067c0ac4ca1819e02d264fc3ad113532762b7856d08fe0b8c16a491585c60b9c164891499370cdc1664c99817202ca64bc1a102a932560d48114992725f41a5892c99230b9c16a4c8f80de0172646c56d0ad608142834c878ad615a424a8c83190e14ea645c34b06253226162833e990f115c22783f2990b08540894c838ada15ac640c1ed0a0d31fe0b7832b18fb02e40184c7b864a0b0a63cc34b05b131de0d0815898eb118422e82db0605) (ReplayFast.packedGroup 6 0x157c15a845d055e0ae400887cf04520004070822b06df028433b422980a615ac2b4856d101211a444082b508ba0abc0528825045219da008c5690ad6163c3c386e10ada202402982b508ba0abc00880a50cee032c00a803f0d6a1d3c2358881104a08a60498892802b15b42b58ccc802315ac2b4856d10120044114822b0e9e005433b401185f200042b585690ada2024029855f08ba113c008867707960dbc235874f002618e40e9837706e614841da87ff07521f6c16287f100ee21fc2c98878875303bc205802500da160c2bf85b10baa173c2c48447076202621b9c05306ee074c2b585690ada20241e580ef0bbe17942f085cd0afa162c036809b004a01dc3ed82c50fe10dbe2b585690ada2024008867707960be400080ef00a6157c22e844f1102252c29180770bbe17943f885e10b9a0b142e3858b0fb602641b7840b07520dca008c2f9000203bc2b585690ada2024029855f0022005431c874f03a60ddc235894b1246164c28f85df0a0a1784162857d0fb6009403645938ad615a422e844f07560dce1da87fe81c30dcc23483c701c1163e2b6856b199d15ce440890b0722252a2b8c0cd0f3d0cc60b488c8832b10342f181950a8d073617c82c8819b15ac2b485b7019a1ffa0cac5f302db17342c940cd810e226a065c2a9054615cc0ca824f191a115c15482b50196014c2b7856d0ad615a42af815d0d8a12fc051836f066216cc42688cb0dbe1b8435380cd02da10240e6860d0ae2151a0cac46108ae065424a848906850656293858f191a06522c7c05301460dbc22b82a9056a032c2b7856d0ad615a42af84bf066216cc42686df0dc21a9c06684090a7e073430685718bd615c42e884e908d611a434d858f0d951b162308457091a12641a1434f869e1b6c36280ad0d290d3e1a7871d01521ee22b9c73b092e329422b82a9056a032c2b48461091a12641a180a30ae60cc445a85b312f224f41f786da8ae71cec24682a9056615ca39dc73b08ae113c652849507e51cee22b82a9056a032c2b4844f05461cec646873f0e961ee436280a901ce1c723a5c2a9191a115c15a80cb0ad21d2c36d81d1069d1d2e15482b3031615ac2b482af054602ac37086a70a5e240c429816711a11cfe15482b3031615ac2b4883b114622ec44f81670ee21db4297875c8e7715ac2b4853a8dbb0b141a24675994e13a21a7c0ab014e1cda0cac2b305520d3c0ca46358486055a0bac0cd0c1a00a430f40cd804a009c35340538ade15a422b82b50552014c0ba80cd0db915ce646819482eb15a42b7845d056a0abc0ba80a10ce905d62b4856f0546113c0ba82b501ce1cec22e808507721fe2112c263081a150c66c852082eb15ac2b4856f100e098c206855f02ea15c42f5873f00a620dc11285690ade014c15482b3191a06543b7816f110d08962b4856f02ea15c42f5856b100e098c206855f0a8d05d62b585690ade201c13180ef00a615b4402855f08c2117415a82b30b0a1774112878501d219d41e5822b0132025c000807700e61fbc31a8003000a1d2c3e4857301fa04143b7802302ea1d64184417583960ae416280a306e205d22b9c55f05660abc3ac814e844b15a42b6856f100a161411280e90ce9089611280ef079601d404b40538ad615a42b788070ada201401080e90cea03c41e5822b00a61e143c4878d0ae51e262b7856901d21e2a28ac45d089e0ee2029c5690ade03a433a81eb0f12014c2b4856d0ade201422e844f11360ee428a45878bc2161a2b9c6dd081a01d42f18573012d1e3e2d482988f1b115c15a82a901911e2e33a87890ada15ac28347898ade15a422782b5054607ac02980e701061cea3acc4670a451d262918cc505311d16078809b00da161c2f0857c8e7f12742a347258b9a162a367c92312720d2c4b445e384c60312237c56f0ad2178c234846e8bc715bc2b485e30f911ad615982af196d1a9622380690aea1722334c4470c5f161c2f085c68aeb15d42bf46278266042a252c92512a60eac4ba43318ade15ac2b48331094a201a237c46f0e95178e23587448a2b14543fc45b78ada15ac2b488090a2a1ffa286c4470a4632cc2e344a589461dc21a7c56f0ad60acc154834f097d0cc62b78569093e12943b743058ade15b4230845d060a11fa051c3310ade15b42408c8d0a1a15a42b787d50ad61f6c05184a10ece0cc415482b3031a16dc2b6846108ba115c15a82af0a0e141406481eb073e00ec164830100e2051c0d886a481471434198856d0ad6028c282838f0586243c2e9c301059116fe2b7856d027a1202051c50d104e15a415982af05520a8c44a80a30cd2024c44145b78ad2332c367850d0ade1f542b587db05520acc64681950ece12842d9c84d110602e445a45798af2160a198c56d0ad21f642b787d50b661d242358c8d0a1a0cc415482b3032a115c22782b5054603a444080c91162224c07386690076024c39285b7104916ce646850d06620aa415981950ad215b43ec856f0faa113c15a82af0546053c2d987bd08d222c4074889301ce006439285b780de034443545b38a1a0aa41598c8d032a115c15a8013019200ea198cc8d0a1a15a42b687d90ad61f6c2b787d505660abc3b384a112ca11a423587bd0e92053c009862f06621b3c01e8cca8b1f118415a82b3002601ca2bbc56f0ada04d4240450d8ade)) (q (ReplayFast.packedGroup 6 0x6041a0484d8912213431084f713092136310848912c5212628a82de8e771cec48e483b824e044a41bc1a90221209e66b85c28e0b17440ab46618cc202143824825843a07c2408c1a30342217a2bfc56f0ad215fa3b5c30705911da6099811a8eaf0aa4151824e8aff14142bf87568a0b14142b785690ed213143b54233846614920dfc1bf0382075c08e42f587360bd4165480980c2016c403c1d900e520161a5830e8fcf150c3f2ccd70b4d1f661a881a30fca05520f0c14505fa1f9c08482dd03c21f623a9c75302ad20060ee81908fff099c0ea82b68ffb22bc45682b68ff3116423180f701f60cfc01d47f587b202823f9c1e109dd1fc665985228fdf082c08947eb86fa0b723f4c435077117e609a811a840f17e42aa41438286081c08547e7828a0bf424147e5861e128c26647e386020b2a3f0c19702b11e2e3c582be8fbb045c3b647db869a1b7e36f82d4822b065c08a478b85c61e2a3ecc37d09dd1f5618087a88fa3138423a41398272046a3e7c2f905951f3617982dc8f93049407f47c383460552169c34b05a51ef61a380cf00c11ee617b82de8f630f7c18847af833e05523d4c06f00351e9e105812102391e8e1a6830e8413189c09982090236047414482b68f3f024c047479d840e04c4085479b8bba1e6666b85428f1b0c9415f478782d21e1a3c5c74d05b91e26192839105851e1e09580fe8f0b0e843b8c34705c11dbe0dd811a8edb047c3aec19702a91d66171834705b91d5607f81550242065c08d475382c204323a7c265032112b60b5832b09591d361a3830e8dbf0c3c365c2e30bdb0c7416445db85f200622ecc32b061d17561a682d88b9f0f0c2e3458189921602112c563044908a60788228832b03bc0ca45cd8ac6336a1c4c3c50711148e2b28522818703bc06140c581de03122a9c5610aa515562b085548aa315842a845218aca14822a0c5630a8101b6079806c80d303cc03444e98ace13a204dc0f10135025e0788096813303c404c45438ac6150a2a3c5630a8d14fe2b1853e8a8b158c2a244e58ace13922cac5cd0b2916e62ea85b88b9317b42e445a38bda168a27dc5db09f517262ec84fa888f173c22345c78b92111a2e2c5c7088d170e2e284468b5b170c22342998b5a0a622d5c5ab053101ae079806a81c703b407140e181f20382052c0f3014918be2b38cdc8bc314143f5407381f601ca038c0fb00e1031e07b80c681cf03d407344f18ade13c2277c56f09dd13b62b784ec813f03e404f40a181f202822aec5690ab914962b685248ab715a42ad45598ad215622abc5690aad152e2b5854a83cf03ec0f345a9825a0a642d485978bc2165a2d7c299088e32d42d745a58b4a0a622d8c2990b6216ba2dfc36305c11626037803c838701bc02d41bf837e0a7c0e143058b7e0c121f8c4970c5e117422783b50932118424983650d9616241f8873b06961b7a39dc945075624d236fcc9d0dbd1b2e249873b13011a6e0d880608b131184227836512923324227845707e611741da894912c6162434d88ba8b6b06c408f43f188ae113c29383f10ad21b2c1a589450dfa15343fa458f8b1e17442b585690b691cee2498cb88dbf115c2278499092e0fc4246845d076a124c30986fd1906177c36f873b0e9a1384252473b8e7625f22c4c9310b1226123a6c92312da0eac4a5474b82d2055a39fc21502291cee49483ab12ad1bf637e8cdf115d1bf61f683e911551b8622b844f07ed1b7e2b7856b00a6200429687b28d9715ac2b487e10fc614ac3ee45df8ad615a42ef85d10f6214ac3d7469b87d61f72317c62f126119de1f783128bbf15ac2b485df0f5911be237869b125911be33b846e8d8b240427b88f48d6b15b42b480530ffa11a43e1469b92420ebc445467787560ecc4484639875a0b622f5c347032e137a237cc9f12b511b62b6856900a611bc2f5846d0f9918be27c89208c5b0ecc16c46258c26188627a84f912b5184e4c284f712c516de2db89708bd715b42b4846f0e99178e1a383128bbf1fcc29687f48ba314cc29780108b6f13d44b645b58b1e1f9c29687e48b6725cc1a589248b27090c0ac458f8ad615a43d287a90a561e9a2c5c5290f6d16261d589628b07255c27b897c8b03130c31280470df915fe3aa84c30ea515ce4a284f7126915c609981088a3f13841a587e88a0b1324263805289cf1884316804b0c250f4e02380490df50ea60688050871303bc03b82270135079e1c481e700e10dce2b384e686df077c0c842f181e6009420580c4856b03bc12f8023018908a611583cb088e18bc04b40e187a60282066c56f0ada0bdc23f40cb87960ddc0e980f308d2001403682f10b0616c42da40c98b9a1602052c1d306ee01a2008c0110ad615a422e844f055e0a8c05285bf01920bf40748677077a08742b840a58022029406482f70ad611742b68457073e1412052c56b0ad215b415a82af08ba029433b844f076e141c06681eb0f3d03262b680110ade11fa008c2b508ae0aa406485690ad615b4404805308c2117400880cb06121f3c23480e0819700442b4856b0dc215b4404805308ba115c000822904560f2c1b7846908d61f3c3a78013019618e401081d306ee1d1403b839f0fe10dbe00880e0845315ac2b482b508ba0abc1b740e18ad615a422e8457073e15cc3f840118ad215ac2b6880900a6) (ReplayFast.packedGroup 6 0x1b0a008c011112213dc44d40118ada15ac0088055002a14543fd40158ada004402a856f002a220424f85150fed015644080150a52145c02a83a312b5015631083a1102607441708881002a14a4213857306520cac19080110ada15ac2af8461089e16ec2e385ff0aea15442a984c105220a0413f8369008601a402a849f0efe015c31b40558ade15b439c80550c65005664681d108ba113c382846108ae21340668015067d033600888810c420744426856f0ada0acc15487d30d8a063424b80dd08fe033417182bf1231037631082a90566213444080110ade15b43e986c5031a125c0e880dd039a24644b882eb057d037615482b3109a2204008856f0ada1f4c362818d0c420abc0a78747092e25c4418812b11a5004600880dd0ada15ac2b48457089e0fcc640853a81bb188441640cb8d9a1c8c05387a081471b2434f40538cf61bbc05586ea806f01bc00c4011889e0a8c07480e7109a118422b888101460d0c01080110c4215a4112803700a6032c3214053806e0894426846108ae220405183430042014c00884a10c4215a42af80f104560f2c182833101ba037c1b783f104c61034061816d19560a6427185c287e31a9c01a860c86df15cc4408529008e0c3a198c02101961a52182c037044a213423084571102028c1a1802100a600442508569060a1bc434a803504c6103430b80c3014a15d42c84305879608ac2308457109a220405183430042014c0428305006a0dbc052857d19660cc4290436f8ad21454318430588c2115c426888101460d0c01080530022128431085690d4e032e131840d018605b42f98542806f118422b884d1102028c19f82b9068600840298011094215b42b58569006e00cc32c861f019633343b1422588ae0aa46608457002218842b98569089e0cc41f9830507d61b6c339822b07960892198c4f7060b07442308457109a2204051833f019a014c31089631296123c2708956812b02542d740a38a52028a0e8c46d060a07442b7856d090204841988367832e0442198cc8707e215bc426856906620d1c26f849a86630cc4643856f0ada11fc17182d512610cc62b986fd06250c1664385b683a30cc4230844f060a0d941f8857305660abc15482a303a2235424785eb11cd0746198856d0ade0744240812108c2113c182836505660abc15482a30aee123c1b380ff11a10d9e1f88461089e0c141b2848f0eae1b841b3433183a20c14198857707e211842278365091e1d5c370887906cf145423785de86630744252857283a30c1423688e108da1184227836506ce15cc0dd884d12ca0d1c187831d064a242c08d846108ba0b24183801303a20162182c46d07e215cc18288e111f20cc4282859b0b1e123c4b485b30eba0fc4426846108ba0aa402e857f06de01bc668876a8b6725a4426896511f20acc151886b0382068c39d458f88da0fc44b886e10b1d166e426846d12ca15cc4858583864a0c3a282c46d124615cc2b785690d9e0d3426f81bb10d50cc623683f111f2323419843058ae60c14252cc8d109a238c2b7856d08fe0b8c24082b3055e051c180878d11b10c162b7856d090215a42bb830509be123c08b84a507e21db443c84f50b050c161f882a9056621342bb818d0ade15b42408573094a0c142d985050c2605a43ee857e8a0b0c1442685730b6615bc2b68577094a12040908504860b15bc2b68577094a21342408121060a25cc282c71d11990c162b9856f0ada11fc17184a5109a0c1416a8924860b0c1415c857707e20aa4159884d031a15ac2b4830f06260cac19083df0b3608f42e8853b10f214140aa459b82b2055c0e285e102d2166a371c6e30e7a021432847438242044239dc56f0ad61df4187849f0ef5160e42685828e3b05a407f46ed8f6e029c36c46c981521bb2362c56d0ad61f5c25087648d6b32cc2e2461391820d2c45f4331909a0cc44b2458392ea05a4467452980a6127c008451f8a561c72236c88108da12961f886c488db11b40b48c8d119e13dc462446d87e2119c230845d089e11b418386210c26123c1b2858302aa213415982a9032e14140c681910ed2323c408446d8a3e15b417583f10ad6141c23684a51259147e17583f10ada15ac283846d094a15cc2b78461089e147c36487c70a521ad4260834b06ca1efa364c2eb07e215b42b5850708da213415982a909c211ac364876110be1d0a364c4a50a521ad644189848a3f21342b7856d0ad60acc15487c50ebe1f2c27081910a52127c3dd80370d92103413185430bd217dc2a8842705ad12962b6845d089e145c28783b50f8111b6426856905660aa4236885f0ec50bae312884905d60b8c2b7856d08c2117422783b5091e0d9425287f70d6a1f7c261851f12811296230844f06ca129439d451f889e212422e83b50c4a0bac171856f0ada11842478365094a1ad43ef87f70986160a252c84d094a147c49084f71259147e2b7856d0a3e160a443c17b0211220e247897c91032134663487f8a1e154a43cc84d05660abc15482a312f223440b4890290e31e642e1482d8a1e2612175c46900a61884426846108ae113c287884907e226144a28901125a0bac4168915091e0d0c4be8365192613340cb81a3191e21c2424c2e310911c161dc82de8bd71c142b7856902aa17ac189485f820a0632429c1270221163e3ab858e8303))) (q (q (ReplayFast.packedGroup 6 0x7ee07d8629039e074c3a085990f6503162c580fb01ea03ac2cd81fb014e095430a80c5088610fc1e283c907961ca438f873304e60e8c1df85b1039e074c37486170e610efe07a82230a021c021d1c0f50bea13f4310427381ea03dc13b82bc818b03d40fd80a70b1603dc06286e904e60af62bb834e855f089c0e780030532138c06483a284e7166c11380fb01ea029c30a81cf0006095407584630562158413b84e30b620a6405c8601019201b421e83770aaa1cc426084ee818b03d40fd80a70b36162c15e80c50456088c39987010b321cc4138c0f501ee029c2bb834f01f618541bb825508be0ab407584ff0a4a167c39a853b08ce260c2a185f10be60f0c2dd854f077d03160fd80a701ea03dc062827304e209dc37d8703069e045c26d845105620a842ad8497037905b623182b109aa13ba062c1fb014e03ec07a861501ee118c15880c5039607240e980530df60abc39840c583f6029c07a80c50e02166c07d861501d60af412a878f0b0e0a64064849f02da16c42e085f50c4a140c394840705e1031607581fb014e0af412a878f0b0e166c03a80c501350bc603b82f1057e0e62312c1fb04aa029c2c580f50b3e18862a187348c2f118c158847b1975127e00283750903026c1d1c0b900d90af607a85670aca1cc42cc8732818b03d40fd80a7054e118c22c82b1018a159c2b1873105521cd2062c1fb01ea029c2cd80fb0c2a001438f807504aa162c07580f708c611642d882990b8205b417880cb018a1ca415e82c5122e125419f40c588c6116420380c500420d1415c839883f7166c15680fb01ea03ac07b82b10d1a182c13a849f0db2120427f84fd0d621b44128822300f20f1440684e30d32166436a81d30f1e161c2ce809b03f6000400280fd07461b1a271c003039e138c04d448188b20a9c07b849f0db2152c29a80f701f6182c1588463093e1b642cd86d704560f2c2408cbb0daa074c2b28459054e152c07a868d04ea162c075834f092e123c215853d047e16c4300887e8a7b23f447b84e111f5120607b86d70aca1164153854b01ea1a3413a80fb0c1603ac23182b108ce123c29184ef0bce1b540e985b104a6094435186b1092e217c240449f81ea03dc346827501f6182c2cd84630a7a095c30b86d704560f2c310853b093e119c31281cb0392074c35186ad0daa13543f94625879608ac2b180eb0e91127e29e822b0796188429d856301ee03ec305845101d6118c15882a119761b540e983770b62127c65484c10ab9127e2fa853d0a76162c2a080f70562118c65d86d508d21b1c2fa80f50b16127c065854308a203dc23184590542101436882c50aba124419f46218ac603dc07d860b01ea1a342c5845101d6118c15882a112ee15641a7842b0c42119c65d86d503a61384103462181ee158c07d860b01d6188436a81d30e91188607a80f70d1a10ac23182b109de13042aa87f10bf9185e29e859b08be0ab42bb853b0c2e149230fc5010da1185e2c580f701f6182c2af882f000a000c363847d0d31157e07d80f90abe11f400b4613803e000c417457788a20a842bb460d891e15622c5c4510542149c2ac858a8a4303ac29045eb81f603d430881d30e2d178607a80f70e3202a4360401581ea03dc00a45df81ea03dc07c863d01521922290c5bb0bca14822e8c0a50172025a2dbc5b10bce14822d9c6d7014e1cca2cfc0a7081a1cd22cdc0f501ee03e432580a70c81166623182b108f232ea2c5c0f501ee0d3c22c82a70a4e152c2ca852b0b15165607a80f70a6614b402a452b81ea03dc2958015802a1c6a169c2cb05c60b4a2c8c07b058515ce0b380fe88cb15cc23240f181e203b41d6808c8b1f06c408d457f834613322bbc559091e15720efc1df00e515ce16f837b05c106d617c82de835706d40d580dc8adf0cdc18d448385ee120a2b6c1bd00b115ae07d80f7007515a6102810a8abf03ec07c80188aa303d407c87930e5a020c336452981ea03e43cb872f010619ba28dc0fb01ea016a28bc0fb01ea0d7c02d451590e613d44374505917213d445b44f3928e13d44a144ed840a142a271c5870f1d137e131854289a30b0403c8100899f01dc160423584620472116c235045a0472252c40f085a0fca250c2fd05b9064e46d82151119063e0c782a503250efe0e9837706e50eee1df844b077511be1158520830b0f541e682de8307060c0c280dc851706e402c828b023d0a3617084df091e0a321c2c3850fd613c2236c4f30fd632ea190c2dd05c20f3c18441db83b60c841c282dc86fb0df42764011823a0a24116801088cb0c2416f446182f605f41a243db87b60f5c165445d89c212a20a0c1410215115e17782be889f05ec443823502190e161c284f0888b06ec08f4427882a037a133c10904ce042a1f8c093001d0e8e23e814e86df0d44189426583ba099406e433181f603e40998016865306c402c432186fa135c0ed84f0860b0e1427642eb80de162401d82b784d233020b9c43f0886111429682770fcd030e2068cd7195616642a280c3048605ca146c433051a1562159c20303e10abe25884d109dd0aa627782a3891e152a112c33b0591082601f803b03be01c20e8c0510f0a0242008c0110ffd03a6008820881bf004423240dd80220ada066c51b099d004600884950c49015e2ca859e80ab1bb439a40158152) (ReplayFast.packedGroup 6 0x13fc28186910d12125c11583cb07fa14d42e285bb069e32cc13b85230532119c11f853c814b1164153854b01ae03dc05d80c5015a03ec07a80ab0c0602fc34781d30ace03e431d858b01d6118c15882a10cfe0944111816d069e09dc24a8497053216c406486010aaa131433e81c100860294010834303221a14013805281af02ec07a80f704b902fe05d80c5015602b407a80f708c60ac427780bf084610841a784d30d0d02fe05d80c5015a02ac06d80d701ea03dc23182b109de02fc34982570802158c2c580eb10e1036e07a80f901ee18ec1e483cb0d0607ec34840d7818a03d405d80ad015603dc23182b109de02fc34982570ac6130407d860301f218ec2c580eb087a0db41ba86870d0604b426b81fb069e19f43488277039208ac10340c58176162c07d80f501d603dc153846308b20ac42ef80c50d02184412d80db0bc208ac06b843d06ee0db438b870f09de04b426b82a909820d3c37a801504fe0724131820681af03d406280bb0bbe03dc34080db0bc20f2c12d840301d6035c1a78423054716ec2f282298a1e11ba06bc4510542157412d80bb0bbe036c2f083cb01ea03dc0628681080603ac11485bb0bca08ac23182b101ae32ec233852281af03d406284d90e1e130412d80bb0bbe036c2f083cb01ee1a0420180eb0452111c2c685790b5a16f411580fb0c22117c23185eb01ae127c13e870b00020c1c16783570092136c37a427d8b1a15e424042298176036c2f080f5018a107c1f384210e261c3c0968717045205b413e80f505b60d743858469126d09f622f8451076908a622882a10aba035e23380c501ea02ec2ef80db0bc20f2c11580f70d02100c2c580bf002a098c06b412d88c60ac426984ee81b7096c07a80c5017603dc114812d01b6097621182bc84b703d407b8561057904b607a80c501ee02ec2ef845f055a0f141e083c90e221c4c3858577069e096c29281fb0bd603d438b822901f61844228846305620a84233847d0dca000c113806d0afa03242cb85d7025a0dcc08784c1098a130c37a870f037a0b6c24c836484b703d407d861101ee1a0423184590042009436e870c83f7118c15881fa845303d407d861108c60ac41bb83750e2e1c2c0fdc4771975036e05d80f501ee0314340840301f618442ef80eb08c60ac42dd85c3088e17cc65585cb0af2163406d87171976166423b86e50e16073c113849e81b702ec07a80f7018a1a0420180fb0c22177c2c581d301ea03ec30880f70d02137c38d84fd09fe1c4437f822304b6127c17840c58176177c07d80f501d603dc1538459015210943038577069e15840fd86bf06ee03142a5849501b6178427e84ff0d761abc1fe83c500f2170c43d85cb07d60e5a06dc459054e03142a58577092a03ec07b80bb0152181c0fd86bf06ee03d41a78561084a177c231822b0796097413e84690d6e08a407b80bb015207ec35f80f50aee0d3c28780da84fb03ac49b852307c61ad212ec51d01f603dc30386bf06ee03ac231845908ce11fc29185e50b7608a61ff83fd0d72322435d40c5818a03ec07b80bb0152181c0fd86bf06ee03d42bb834f0ac210942ef858b01d6005429d840112ee25fc270896f0452178411583cb0a1908a607d80f70c0e157c417800500061adc23e8696818b03ec07b80bb0152181c0fd86bf06ee03d42bb834f0ac2031421285df0b1603ac1538459098215542ff848f0a96005420085bb079617842fd8cd70bfe03ac07b84010a8616ec12e83c50d5e140435d41fb81ea03dc2bb834f018a03ec05d80a90c0e10942ef858b08c60ac407c84ef1976130423380bf0aaa14ec2fe8cb303f617842cc84770c261a5a0fdc22b0796148a0b6c4510542157206dc0bb0bbe0f2c11580fb01ee02a430383770ace109429040c581ee03d430b40bb81ea03dc062871501761ecc06d828104fa0d3c0b6877881b703dc06286bd01ea1c5423182b101761ecc27780bf0dda098c20684c101f2199c0fd87b5079608ac22180fb0c52162c07580db069e10ac2aa85ff0c0216ec2d8836d03921e9426b877881b7118c15884ef01f618a407a871501d605b426987790f4a0724214836d0b5d035e3cd8522817f0a9c22c82a2817703e4062866703f61ed41e5822b088603dc35e80fb0c5203d438a80eb054e116415881d306ee035c376854b0c42025c12d825f017602fc3c0875b0e8a000c3a08105092e063204bc0db06ee074c2d78299017a03040648725014a034404b40db83a6036a06bc1d3079608ac13180d701b7036c06c80d50532032439285d081af098c206837703a60f2c11585af088e035c0698579014a02e411441fb8886031407c866701ee03ec31480f50e2a162c2e081fb044e088c3a087810b3215dc3d9834f06ee10ac07c866701ee1af407a871501d6140427f87ab0dda101c1e288708887031407a87150b1603dc2b08563102a0d3c29a86ec83f7031431085c103f603e433380f70d7a03ec31480f50e2a162c07582990b4e1c9466b854f0e82000c1c484430f55153e06286210b8207ec07d86290b1616642a783770f65188607a871501ee185e14082bc8b8303dc06286bd01ea1c5412d82630f0213fc376454f81f2199c07b86bd01ea1c5407582990b4e1c9466b84430f56101c1e280770b5e035404b44e38e4a03241e4849e888713f4376840d0a85)) (q (ReplayFast.packedGroup 6 0x96c07a80f70bc202b4348400782e6117c15680fb01ee001c35e860b00d2073c0e98699003e015410384790a490156052800700d205cc07b86bd01f6182c0e9801f00ca073c34c81c90d5a0a5407a868d01f2190415682a10796015404c808319861aca02ac00700d20bc402a80f701f6182c0e586a3014a05cc35e81d3003e12ec3668409052612742c28cd701361512033c0d101b219a404c406581ee03ec30581cf0d32072435681cb0d4603e432082ad08c60ac4000800500ce0194363847b029e05342788189037620ca034c0f7000e1af40b980f500d2149c0968531069d01a603480f7000e1af4052809704a612cc351409781f203dc003864100d2025c103822b0aca1af407a868d04ea0294075878f1966122407c80f7000e190404b8207079603d40b9812d08de143c1a7409781f203dc0038641014a122427f84fd0d620944368406980d203dc003817301ea03ec3058055012e102420280cb0da2026c2bb853b017a0304053806a818303e407b864101f6182c00286c7057e02fe1628916814f026c07b80070d7a015412b80a5093a029c2bd40bd8aee14ec07a80f702e6026c003868d01a22272053ccd70a81025e02a80970137149c22882a101ea03dc0b98055000e1af42968559069d025e07b80070d7a095c2b1806901ea1a3413a80f90c8205cc052849d01d615142f985f50b6208ac11182070d6215dc1a7842b0b760f1430f406981ee001c35e80f501f6182c0b980a506e20ddc06584af003d001e0b9809700d2026c1398006813703ec07a8173012e029c30a80a501ee159c2b1801f0e6a12dc25c872300820094405406981f603d40b98097014e185405280f70396074c02984b1003d001e07a8173012e029c12a859b01d603dc003843f078a0f2c39482070aee0efc1a785b1074613f42ca400781ea05cc04b80a70b3603dc034822b0446081c3808577069e13fc29d8595000e09c400f406981f603d40b98097014e185412a859b014a127422f80eb01ee118c2d585b10b4e0a642dc83c30bea32ac39284e30e3e030c1578069017e16bc2cf840b017a101c065809b0e5212dc00082c5003e0c242338306817f05cc04b80a701ea1ba438f80fb0c2a0954052849d08c60ac421d80c109ca007c23d84f102da01542a280bf09a613541e9872682db03ec07a8173012e029c30a859b014a127407b84b9096e014c3918023056a133c19940c1808603d40b98097014e0294228846309820d54393848b06d101a6075809704aa169c06185b10bea16ac1e1857501f603d40b980a70c2a029424e845101ee0a8406080690876008c0128053019612f425d8055003e15140b68527017e13042ad40c381f603d40b98097014e185412a80a5093a03dc1b883770196007c25b84bb00aa014c01180c2812f05cc05280fb01ea03ac07b8463056203e438a86670c52097c0ca825d040e15941e58489025a0d3c14080970f660a5c233848709e103062d585af0aea030403442978aca12742e685230f6e179c25c85b103961d6a12ec1730c42065412f80fb0c5203e433380f50e2a029424e80eb01ee1224096834f0ac209743d981d3012e16c421f83c50bea1eac2a384fd0f6d097607a80f702e60294244812d04ba0d3a0cac25f01f618a407c866701ea1c540b980a5093a03ac07b82970456088c10387810aee0d3c21584ff0a0201543d5840d078a01dc2a381950be6008c01285bb0eb6032c1bb84bb0f65097e12f82630f6e1d6c25980a486af151c1b88826860f074c1bb867485e303dc07d860b0d7a05cc05281cb03a61a8c25c801e859f12dc29542a986ee173c317427f81ea05cc052848904fe096c05485df09fa1c4403b82a884b705cc13f85df014a122424e80f501ee04b41a7825b09fa13fc35d86af00f20aa644283ef091621ea12dc0f501ee1a04140842501f6181c2ef845f055a03e400a852b080214fc2f485f10bee0f0c2aa84c10a4a119c31786bf08f211dc12d869684ff02942448173093a117c15680fb01ea03dc07c80ab015a180c31d812d069e14cc211827704fe1a4c12b85410bd217c42fb83c30aaa130429284670c5e1a3c23c847704b619e213fc0f501f203dc31d84fd09fe1a2433f825180f2221200fc0f501ee1b540538730800f03d407b817308a20a842ac834f08be0ab4292859b014a03ec07c84eb08f211dc00f827f04a2000c003862a84ff03d407b8699014e1ba212ec45f055a149407d862901f2199c05284eb08f211dc3a0825b803e000c128c82f10561534414420782e6081c3da405582e603d407b8054840f03d407b85b283f703ec07b861d004a1a8a0b9c0a5091214120b6c1d309c904b622882a10ab1036e07d80f7007102ee07d80f50175035e27b88b6814b029415388b7055a0ac415084f70ff90326102810c818b0d4418740bf817e14bc2968736817f147c38a40bb832e0162052c0f501ee0a9c22c858b0176031405680ab01ae029426080bf069e123c13b854b0aaa1a4c2fd840104ae1e6205fc0a508a20a8430640a581ae03dc05d80c5015a03ec07a80ab0c0602fc347837703a6159c07c863b0b1603ac05286930802095c2a185f30b760f141e586890d2214042bb867f069e088c0b940a581ae03dc05d80c5015a03ec07a80ab0c0602fc347837703a6159c07c863b01d60a9c22c854b014a) (ReplayFast.packedGroup 6 0x30fc27a8c3c88031004201c49507b110060b98b7c87ff16c427d428d86c61282008c5f9026a042c0088108851304d4116426786c606ec1468444845b042c0848267023a046c11681d503220a243fc8182857f0d7c16e82e105c60afc160831d071e0c6c24a842d07ea104c27641ab82f6113c08681ed040206ac0af43fd961a0f8627a8b0e85270a4c248849507c20fee62f84f518b90f861498495093213841e983d907ba0f141f083f9848608143a943e582c2055a1f0cbbf040a15a4313812113a20bbc23a43dd969e13d45a843d997160f5627a8b8c87a72f941e5c4f517cd0f2656184f515810a4e0b98b7d126630f427a8c3f040a123c2b48497021a30ec5eb8161192e2ec4099879d11ae270c0c182ef052627e21e2c1a1192e05843a181088787068439f43c186a20e22074c79d0ae21da40ea80e8877f125c62643b589ee2bfa1d1c4f7159d0e660938836867313dc582432d8952129c196854282fb0ce40be439782d205521c4c1a307510dd617783f086e710d402d4371833e214a1abc3eb040e0e843b8831286ab0d441d4434f80c602dc01d433d89ee2cba199c4f716490c2627b8b3485e30bc4029430782d21f0a181c4f715250a0e1b181bb0ede0c0c141805c86070d8c0dd876f00ba004c16e42fd868e0142178c45308b60cfc17542db82520442168c32b017d0b3e27b8af6858f049c07f42bd869a0c4a15ac4f718010abe2b3856508e50aae1a683a8855310e407342a3824e15ca14cc16b18f90a5e27b8a7a852b0cbc1614293865e0afa148c3d507b200da026c35303520ea200dc04d0242018c00d428f82d21d52142c1690f5d0a0e0f18276850301bc00b427f89ee2c4a13ec4f7151109de08d811f045e053a053c0a7003109461d68207071e02fc16b831d04a1014e037805284eb0fac1894053806e014c00d4273984e09c627a8c2484c305a44e5425f82d218d212ec2e905a9096e60684f51815095e62a84f518a5094e1c8805484a30b8c163422b892e2d9a114c4f716f1089e0378c8f00b6088e14780e6840f0fac1c641f9949213dc52641e7875a0b5a0cac219023d028604e80a107ba006a01ec039007a106c660417d867a037a0b9c3250f1505b625f81e70079052e0b4810282930c9405f412d85060a1408f41198416046200ec13d003903660d088528197090c63b40c3868e1282060c2fd05bd02fe1f58310817b0b4418940ab87ea000a054c0b702c200fa053c2e3057d02962b382a8802b0de400a409b835e046a04cc40d09bd025e0a582ab029101a60b5815480cf0814656823d0ea501960be810c80ab0bbc16040538472028200fc26b082e152a00ac37b0591001e1fd844907f100161d982d6800703d407b8173057a007c0b98007000602ac07a80f901ee02b431d822b079603ec3018565014a12740758533084609dc00286930802095c2a285f30bea16ec2d8837106ee072c342868f0976014a002c00304ee001c2118533003e05cc05580f501f203dc056863b045603ec3018565014a127422f80eb08c600141ff83fd0d0a1a2425b84bd0d1e014c0e98253060e16c423384690c021a0c2aa8553058a130c28983030d0e0b6c3454005814a05cc0038003015602b40028277084614cc00f80f501f203dc31d83cb0aca03ac2d685f710fd001607b80fb01ea180c1b883770d0a12dc3474003803e15940038173014a127407d80f501d603dc2ef83cb0456122403380a908061844096834f0846000c002837500d201542dd8293039617cc2a3805309720052001c00701ea03dc0b980a50912019c054812d069e108c07d86110806007c2ef83cb0aca03ac00183710545000e003817300ce02a407a80f7014a1224096834f0846100c00f85df04560f2c2b2849d0e1a000c257805581ea03ec30880eb0e2e17ac1bb8064800703d4386870b01f618441e5856508be118c00080030dca0afc02a80990612177416285cb0e2201dc1cc4067814a12240b980070bbe03ec07b860700ce001435b809707fe0ff41f286b9057e02fc35d4097800e05cc07a80f70d0203ec30385df014a1224096834f0502109400f822b079615940758097013217942f385bb0b620dc41bb86b90d7e12ec25b826081330f2c114409781ee03ec30380a503a6072c35f84b10d39019e07a80f702e60294244812d069e001c340842501f6181c00f85df04560f2c2b2849d01d6026404d86bf00ce0a4c0e5869d097612e435c83570029019e07b80eb0bbe03ec30380f50d02109404d86bf0502019c1b88097059e1ae204dc1d306ee019a04cc173014a122400383e507c2257a033c067088e15e4035409781f603dc303849d01d611041b886b9097612dc13080150b6217d42a2405581ea03ec30880eb08ce11ec02a4069800a0dd4032c27d088d01561548716803f01940038173003e02a407a80ab0e32100c052849d01ee118c1588489025a09fc1a78015084614ac13185470bd217dc02a82910bd6155423c84c109e1015600f8173000e02ac05480f50e3209fc00a82630806029424e85470be20f0c03280fb0c22117c156852508ce11e402a84e90e2d01960038173003e02a407a80ab0e3203e432480fb0c22100c052849d0dca089c001827f002a098c2a385ef0b0e16741c487110a021bfc03a81f880ab0ddc1ba871708ee1c2a00fc00702e6)))) (q (q (q (ReplayFast.packedGroup 6 0xfa459c43c5878a2c9c59183e916410f1665783ef07da2df219ec33d177e2cb41f78bb0867b0cf41f683e916550cf619e8b30820f0814083439187760ee41e782dc840305e4100810c86af04bc1ab42a980b20aa402e435782ee0422196c12509a2003a040c09301010c3620783cd085a037a173c32706210b9616582c9079a109a161c33705910b065e681a917390a5e1f681e0814b03cc052428980de16fc1b1805b191e10d4111427d83ca11b211fc1dd04d606420a4c35d05c1051609e811c81e30d7c17040bd817a03c41d140bd828a052407884f7047e2c141c883eb017908fe0788296817b0b0405e838c844313dc57541c7869609d20a2c357076a03c60a2814909ee03c413e839105862d1a0a4c4950841051627b80f106ae2d0a078c149084212242478495092e13dc0e3830d01e2079c17382e918862e0414481450789071e1d680bf040e0aec0f340f189ee05242108489092a149c18681e705ce0ba417280f1188e05a40a5815702aa1fb407f823f0482071c11085a90b4e068466b8ca906590c36210849508010526210849506ae13dc1868149183d0c36210848909ee0d5c61642c3875a0b64161830d071910ee085810d0262060a212c48503ca13ba210c4f9080e13e42048381084a0eb427b84f90722081c6268381084a0eb41c882d905860d1c18e8421071910e61a58638884b13dc27c835718690e0627c8380828b05142b4435789ee13e4212848909162d745658c4d07220d5a212c4f709f200445ab8ac518e20e4424a8357084910ce0b38c96878b27141e289a680e3078c038442b8866155a212c489188d0a0e14184eb04cd074606881d0882f059c0ab428985720a2219ec3eb1769094e56f84f715b9004619e8495092212640088423082e094c27a84f9169e032c62e4253884605a42038c9704a613dc639442387a613e427b8bf2882f004420b84f509f20a3c5de441780220cf424a8417051e2efa20bc33d092a004427b828f178d101e5ae84f707b90e0627b8b1e867b0cf4008817307022ec42038169192e0b1c3d78c3b186e295c1b187c90942270a1c0c33d02e6101c1478010867b13dc27c833d0292105c1c0833d029213dc27c801102d2325c626848f18910e0619e814909ee13e41c08417880231321c0c011067a13dc0a4828f17650cf619e817316890cf627b8a890f122d1a190c33d16590bbe09289c8852706841cb425397c6097c62f422d8486328a104c0d10121078606880b482f7092c099c7ef19590046008813303c204d627b84f9092a2e6a008c13302f60784129801101d313dc27c8495178d015620c820880230ae407484f90932124424a8011045a04d41a3805518d22fac58a838914d90156149839109f20bbc270832100aa26e41c489908643289c2bf8aec85df0e4427c805513b50a4e27c8293154e286c1c48ac8802300442fc82a10562145c24881c084a7125412984f91661094e24a80e9083e13e4545899d04a62d52116c35f026b0b74190849508aa11341c083f5063504ce0f0817b082e127415c813305de0c94211842501d208b409a8149150a115c4c94425829229fa211c2ef0266052427c849715150efe27c8a9e85df04cc1778ab5091e0efa177c133093a0ae42118a9701d208b40908135132a2acc17787d0884704cc24b83bf89f22ae2074c33101d104ce3c4839109ee13e424e82b9077e2ecc20f822d0266271c02a8c42882f078419981e102920fe627b8b80852713e453e417b82f60fe40f08293082d10861ef831a882f13e424c8491092a2a9c21081a115910a4e24a849109f21264149840b17e10a4e24c84f909ee12541c8829317e505ee1fc81e102f6105c27c8a8b092e123c54083c5150d10863a18568882f1e24209c4f7168d05ee1fc817b03c1103627c840989ee2b2a0bdc40d09f205ec0b98c4b092615a42048bdc881b13dc0b98401081715a4204c1210226082c033417b82f613dc0a48ab682f7130424e839102e60a4c14a84f909ee100424d89ff040a05ec0864401892e2f6a1fcc1e109ee2a4c20083f903c213e424a8b2688030fe40f0839118f62c821fcc1e107f21254248840109f22e62200c3f903c212541c884f9052612645b543f983c205241fc8b7f091e13e45c143f983c20e440a484f91706125c5b282938342325c16184a305821d6426641e188020fe420481e105262aec2488a990bf2004415082b10a2e12640e0440983c22a0c1fc81e1092a2b0c2488abf0932032c55143f983c205cc55842bf87de0c420f0c3f903c20afc2488b0a87f3078414983f9057e078424a8acd09322b940658b0e87f32b54583841f15b90afe0f08173160107861498401057e0fe420481e1083e12445dd41e185260afc20083f90812127424881e1139a024c24a8b4d18be102c5f182430b26055c651819702c22994084835f0242017403180088817100415f849907f110262488c5087f3102c204848f07ba05cc5eb83f9187d102e249840982e630ea15fc2930802103415f840b16920afe2048495057e12642098417083f04d408e81eb0215105e1fc8bbe88272e844788010857f102424a8c5509322f7c12182bf02b2068c530401f8a12007c283440d852610042048499078a12541e9440b915a00445964409881205cc61b893300222ec2204c173078a101e5eb8497080b) (ReplayFast.packedGroup 6 0xb407b80f50d1a03e4325845f08b221dc1cf80770e5100b6016886303da0344452402d804e000c0f6845f08a203d407c8517120a0edc1d6866b0e56020c0f7879080531be4041865c804f0c5c011c0fb01ee008c013803b107d009e011802710c6229401680b910ed009e011802703da145c28d8905068e0cc2013c09507be008c07d80f70052125c0628041107e241c188832b004d025601180fb01ee00a424b80c5008220fc4748003047a02540ab402d805a07b204ac16b004f122448640238052125401381fb004e008c19388a88047009c01480fb01ea008c24b88a111520c3c24483471166028c02f40238052009c42c8095004502ee0cb823d02b1008e06288a111520c3c24483471166008c051c16b0eb902560148027036e1ec445440278052125c013402d81a202bc22480b0804f009c0148489018a03dc016809510f624ec05c832f02d61a7a04ac0f501ee0c9c17383eb014605ac4a7402d818a07b407a80eb01ee03e440788ed10ea23ec19380b9052a1a7c342802d0c7e0e4c1ca830f039605c406a80d306da0252013c0fb01ee02ec0c580c5004e01044208159032e03ec07b8041005203d40c6883300be0d1c2c18489109506360f681e107d621120c5c497005102ee11e81928053115c0c58029017615ac0c6421790ce0fbc439418d83da03ec07a885110820fbc0f08833031a19da014c18b005207ee0538838804f03ec07b80271079062e05d8029031622a445c832706220fa4456418b817600a40c581fb057e02fc4af41fb817613ca0c5c32709e505d60f681751266056c4af417583da078414b83eb128d056e1f781e081770a9c150845507e900a605d845711d215ac41f8499114a245c22880fb01ea116448383f707de000c10b8313062202cc1a3802900be056c0fd40bb82ea02ec2b5883e8177054405d84428097012c0ac40bb82ea115c05d886302b2065c0d1818b12220d1c1ae890503da0cc6316891282eb116c22b8159032e11a4230845702ea14540c5c3e5004505d6248819708d2118422f845108c60a842ad836b08da068c0d0887310ba047c105886f0a9a05d419885f9087e0e8423241758042054407d80f7054e0ac40c5885b02ea059c3b3446d92fe13d44bd446988ae02ea230c45708c2029c41980bb81760562230c45701f603dc22d846107ca0102230c15903461244427445b82a2110a22bc23d07e902c606880b087eb0fd400140ab849e02aa22ac499049d0d9e0908366889f059c0aa40a78ad6029c06d436585c60b2a126c663010a1e5210bc8a510c6078444441ed913213dc447404988a203ec07a846300b6012402c41b7849a000a0c6c34700b5062649784f51255015e1a88274809306dc1b24045808a115c46f4045824a04a4463402580ae085a011c0fb01ea03dc01284e7008a1d4401186a8808b01140248720808f24cc27b8942804f0314020402581f603d40c48025004e00a4307804b0c31009e07d80f501ee18140258602804b03d407b8027008e009433d4189831a00940c4418d81f603dc30d80290c110316228845907e6117c0628443031a0ab400181ed083e109e2928426888f0eb41d98958887f215c40b879f10a910f6331865f0a2619920c9c45108b20fcc00140c5832603ec07a8059018a137402d4191810e0224323418981ea03dc35580450d0d0316223818d08a20ab407d80f7054e118c15882a106ca06f428d80c50312064447688fd11aa23ac430883d089e06a43558623004a1e8a0c8c18d018a06242288463088e0d9428d82b1054206f40b080fb01ee116c21f8191124e2394436884f069a067c21e4191887e0ac415081bd01f603dc227819110ba20cc0d0843d8d560094311419188aa0552062c2a70562064407d80f700760c742288463088e0d9428d8161018a10fc47640c5818a249c49f87a310d9031622d80c5087a219222dc8db0f5e219a223c0fb01ea0ac41508193088e15b20c9c4430326058424788fd10da1ebc472444781f603d41b1805a832705840c982b1054213040de80fb01ea01644308c9710b9064e23184c1032612c43f9419385421144260855d08aa118c0218369056206f415680fb01ea03dc07c821d0326196c31186ab0dee1dcc041888d088e0c74012856b1069115615682a705620a8422a4193855a0a8410e80fb01ea0d442c0894303261dda22ac1a303522352227c34b06a221920c6c18d05620a9c2b5818a8887114422c83f708a906360538161063a0a9c158818d03160cec483844311d1029e18e846308b20ae4227846102c2029c22d80bd103e230c3e488dc88b702f40b080fb01ea03dc07c8329103e230c43e8869111e22b404980d10206164431d418188c611640c0833e88af04ac09488bc889f0a9c158844f096a06421fac45108b20fd222ac003054e0a84127444f889e0ae40c487f9054e0a8418b8495049e000a227c2a7056212d40c6444987be08f40014447912e031442b444382ae08f43d8800288830c743a6443f887a249c0628864887b1e8c402886c814f03ec07c80a6885b07740a644278a6e141a20dc43107710f6e1ed8524883308142844343823a075c08f407383c601ca15bc419056d00ce1c1803308360d0a210c3eb0161103e47784f711fd10060d0811087db100420783eb07da300a207cc0d07de2fea200cb3f1676)) (q (ReplayFast.packedGroup 6 0x4e211cc07104ce08e43b741ff83fe2c8c04a848916960a3c14c42c185960e6c02942b182ce1f22156c2e906590a7e0b487c883ff0c8404a81ff056213dc14f81ff1692049c156429f83fe0a7c158c48916ae123c24b8b5b05262cd214fc29f03fe13dc14382b1133203042e98b41063a123c4028b4c85630494156c48f092e2d342008b32854f0c943d1429f812a0a7c59e80bd169d0a7e14f84f716590a7e27b829f16450a8617187a8853f12242478299169605a464b8b4c8533125c599429789ee02f459e4295875e08543cf428788262d12002c2e3000909f621b855684f72f6c0d08c4884db26a44e481271341027604f809d08960a74073416f82de280c0b38b8682df05ac0b789e883bb07743a7426998b231742708c5284cb0b8c112424f82423212126c243052d08e623d827c82df05bc0b489f2846b13dc5374131825e04c4022423385ee01c206dc06f01b502062a48506808313d45034023863a040c040802302c20aec05b818300c60102111c197089d078e14f81e280730f9401c418586a618b2041c32b053101561a5862c808f0cdc64d82c301060c6c0e6818505e60d7c1ad8055008d020e18c8082843b13dc56b421789ee28ca101c4f716c507fe1998b2283f70344049808c83db07a404e41e383c60aa20f4c2390469053e14e814e83bf0c141be82dc8317062c60a41db83662db20ecc4f71755075627b8bce83a713e40e5c4f7182d070627b8c12836f04941f841b580de05341438058836713dc5b8414785c20dcc0a341ab884a11fa0c4c1ab031228d20d5c2c1033e068c5d4403d8a0e142c1eb8232802b07540ec803c800706d417c801500060b7200ac0150f9903e614e80f880e30d8c16e4013870e004c038419383b6046a0c1c093001504de030805b026e060c4034137826e20220c8c4f9149d063627c8a94811f024c1f887a7011d062e27b8c088313292c0d08a3a83070e0c16440c5818a060c5d783ad1779060e1d783b317590606208842f062905f60ff8203008905d600182de82e30ba41a582d482bb13dc56f414d80de0aa20a4c2151929028e17b80a2828f016c111805c828b2db409dc4f916e504de1bd838700b504261f582bc81470b7c16e80a3000503be16f841b05b903b607780ed084103ee4d084f7134903e614f821b029903de1a9838881eb294c27b8a5481070b843e68082800710c400140c181821f8c0e684a1079a105421880a3008d03ae16282ea81c70b8c1f8401d860200743f140df821a04240f9812101020fc41c7836481bb09ec21480e280530e0c01440db8b1209a401d406b86ee01aa041cc9b010615ba06bc2150766023a069c37f00e5031656d8adf07562b72035c1d300d502ae09b813b0089029e20e826d1981028e1bc82ff0591025620384f907b9021e27b8a42810b2da427b8b668007000c172408380060c3203ec003087501de001817c80bf000c0d5404b8006060a024c00304c9011e00180de808b000c06e401d828a007411887f4805300d40ef402180960c4a001c02900420624010850508a21164010804507ee000c0f68447047a05d402380450052114422c802107ee000c11e8175042e01242214047854200842288459008a0fdc001844308be00a41de81ed055a03ec07a80f701f219ac39586d301061e4410e81e906521e0c03a8854808b1264228845900420a8415380aa80431254010838f005207b4022892b123e229c48d83af040d01160f6844708a211641f98003047a011c02280fb01ea0b641a385d510d2125c02f87e111e1011610380d6804300a4010892b09ee247a010c1ed088e00841b282d68053011401480c9054e0a840ae824f092a0312022c45108b2000c1f9849507e900a607c802101f6176c22f8451055a0ac41dc8029028e01dc022808503d900a6014845108be0ee407c802101f6176c07a846305620ca417087b904ee06cc24c836880ef114422f83b901f2008407d85db055a0ac4150821d028e021c022c7b9008a208c40c8127103500a6228845f077203e401080fb0bb60ab4158807700fa051c2478028810f07b407a80f90dc502160428089010e1912042c1ed01ea03e432980830dcd00a615682a1043a008422882b10aba06f404a84830146021406980a7098a00a2042c45f055a149415084510aba07b404285290eea1e5439e84c508d6259a042c45f055a149415084510aba03d404286f30e121c1c262851312f5021622f82ad0a4a07b407c8085049a10f4328846b12d5028e0f680f501f2028c3308550812b118c158848909dd00a60f680f501f2025401440a783da029c47240d383da03d407c85290112021c32740a7842a25ea051c1ed01ea03e42a88089010e193204ac1ed01ea03e40c8407d88a2117c1dc80f9004203ec2ed845905620a843dc827700fa000c1f985170292070203ec45108be0ee407c802101f6176c15887b9055a053c08e807703d20084156845108be0ee43dc842680ef0a9c150824f07e9009e1a586768047024c03e40218046118c22c8021068a122c013402d863a02fa013c46308b2009c0114021814e0082013c02d06810086010802308c611644528027120e0cfc1f78489122d009e01083df00060a9c1508499092a093a010c90908b2118c01180770042009c1a04077804620fc013802d81b606040624027804e) (ReplayFast.packedGroup 6 0x1e642188470b4d01d6057804d004a006c03c8001140201d4090826d01430a0403780a1046208dc14e81f101760532057c49505ca009400d8079054630dc55d8c7f0912313a012c04d003601e42938025024e125c2078aa311e60b1c080825903ea044441d8c85038a08441ff4075990a314a026c01b00f22c1c2478b0b092e0364572401b892e1254172801b01ae02bc05e8079000213dc02680b100ea09445e740b189ee02f41288aaa80f70b8c0f3404d817a0944607401b892e035c0578495009a0b9409383eb003604040f9883b041607c411e80b3016a01ec0448206803713dc058801a809b02bc03c849505ca13dc02683eb09ee02f405f8313063a0d1c60782cd071e081c1d082e117a60a4c2448c2881af125c0578079000209fc27b83a307d62bac0938313068e03fc429819702a6328403040af892e035a03ac3ad024e214c16386390202065c0a9834700c2033c05780750119035e24a80d7024e03b419c814b0312049c14a8bdb054610043c3848f07e227ec1328c448313035c093849510a604040cb81f309ee20ec10581f1049606244d98401091e27120c4c001092a05345ed82a313f9052e05e84951792123c2008bfe81db29e46428ab681af01e424a84f71885014e148805280f3125c0d48495000203b40c482e500f2123c0d28be3157e122462b816918fe1f2407f8a05063204843ea407981da062424781a9033201e45e58c090912078203cc48f034e06dc24481e118ae317463d814b00f2035a0f0c055052631620dbcbe300aa2f920d4c1b70146123c0c48bd10352308a0dbc189091e03b400081b718122f2c2448293180d06de0db8c23091205cc62b41b7836e1e2c2448173063a0c9c5f08a030802325c09281610b12272a0dbcbd103530a4c19941a7957e2a8c1498489157906662478198834b0d2c40286cb05a906665728b0b052612245844189892e03b427b819903120694076848f04a20a620d2cacf091e066e0e38b1a8313066427b848f01da062424780bd0c720d2c60a419989ee06640cd80ed01462d0c05180bf063a0b242e982e3155e06dc4e0419b89ee0c5c05e8489064906660cc80a315fd06662478189817a2b8457a81a1072e122457940ed892a03b424b848f17ae30ec61e83c3160103b624b80ed091e12541ae8125031210041a0418995422f6c14a8ae281db03b43f1839b0602123c0008495092e13dc5ed827b089e014c4fe40ed817a125415a40dd864e1e2a066c1210541000624a800105c901362478c66804b125c5ef401b891e2b1a000c4950002006c026802514c2123c53280d9092e28fa012c30d019a049c1f5810101fe214c0898161043e125c01280dd05460c440a9831d016a02cc04480b7040e00fc03d89de81bb123c520402584f20fac50e831302a602d427b802501b9033618680b1824e0fac080831309ee03fc429811301da09640d3819b098e087c23984750aca0f1c2db404d892a000400d804d016203340938497197e123c5f140cd891e3142058c001092a006c026852707d603b406684f70162078412a8189024e214c41d8cbf034a066410682450b420abc2d24189891e000463340cd809a03340938cbf092e123c19640cd891e2c42026c05707320d440d483a9160d006e00d8a59091e049c52d8401092e28f200dc01b091e125c1a2401b8732325458182151885000624a8001009a006c066848f1446299402a8a66819b02f424780cd075a079c63c820705c6292c1c782ca819b0fac2478c8b1449013600d833714ad006e00d8109069a0144247804d092e2f8a026c04d019a2c3200dc48f003613dc624804d1609006e580804d187500062478001092a006c1aa8189024a0ba40518a4b092e100451d42e994a6285c510829514a906260c480a31492262c1f585e309410626529898d148a00b42e94001892a006c1aa848f0312000417482fd0146122424b8c11050a0c5217ec2fd155a2bf414a8c308313123c1aa810f060a028c2448497065206241d48369068e0d4414284a113a50c1624782fd00ae0c121aac0bd06aa294c008848914c50d5605e848f05fa00442448b09092e315c1e08be085fb308c57d81a906a9006e1b6801b148e028c528401b86da006c00082e9091e0dac0518bfe80370db424782fd014626fc57c8c1d060203440d4801b106d0bf64dd8bf515de2ffc25080d103520bf21b6c0bd183200442448c3886d726fc174848f18390ca61948ae0865b0cb4573436995c20d545e64051833e01440ac80ad06250d960b48c5686bb13dc4e3435b89ee311a066c1a9069a17540668c94868b2f641b88c40868313dc624433f89ee2f6a136c10f024a09b219bc4f714b90cce2448c2080a3067c028433189122e1a197c4f7172d0cb61cc8ae886532bcc1428a1e864b304c247829303150c862478c088637065c02e4319936a273414989ca862f02f40ea431593622f341748a3a861b13dc535430589ee30c217fc4f717a90bce6028011189d0ba6092883685cf0d2c189838b05b10b960ff8094852f0ecc2ea41ff892e025414b828703fe123c27b8b43159e0a6621c8b5a83ff07fc2448297000613dc5928b3516ae266c3c380a316a50a5e1438297169e2b34247805516990a5e5a081ff09122c8c5998b4b000626643c380a31691099e0cb839683ff0a5c0ff4139835a))) (q (q (ReplayFast.packedGroup 6 0xbec16f80bb006d008e02180930292060c3c5808d0416083c109808f06460c7c01180d50eda0bb40fb81630b5d063e0038c0d17f62bc455483ed048607944fa80e103da063c4de81970126047c0f7866681e3001406380d309160d7c0788391086a01840cb818f0022316c2c98b4a831f30342c98b3a81a7031c06981bb088a082c0c78bd115ca02445f2418f81a61244222820b037607bc243820c81a7108c06380ab01a60b94139823118be30ec1f7818f042d08c610380270809081e61f8207161d034e06380ab01a6025412f84f50233122c62c40d389160462002c423018e0014069814b0146000c07d82e504ee065c0f4859315862c3c4e88c550f0e04ac2278c5b1412038c11241e980362e22002c1e9000a06ec222820b03de121c211820d8776031c1728119048608343a58c5916120244610420d800e2dd456a83c517160ecc3d64119818e04645c64005818e07a4172800517ce2f445f1802717ad001606380ab03d20b94106827104be08c40028b0b18ba0ecc10b826505ad00161218237082e009c4fc8c3d000a089211bc4f5161908c627a8c58841b309c61f81a518bd07a62118095018e122c24880ab023213d431a816918b104666138b0f18b605a40aa80ff032e048408c820c83970fbc0c7c2bf01530c74054418180362dba063c18109f2031c069814b0146064c00180ed03da001c17281f307d6102403a84f70356277404986730ce2130c189413780362e62069c35f01e204dc16e83cf0fd1031e05e81d309f2034c27c80c703e60b940c4c25100e9031e24c80c7030313e405e81ca81cf059c05c844f0057060401540c789f2031a054c2430c6a02a405940c7839e031c16182e309ee079c58f40c78916063c248818909ee025421183bb03d2284458f8acb02d20eb40f380b90d420b8c06383350591034e27b8c3480e706c415480d300e6039c34d422b97ce0404504422389ee284210fc63900e902ae0a28b74802f02ac00b421d939e024c2c98313099219ca10bc1e51409084627c8c4c841b3184048c3b30c5a1ef4048420798be015463041f389ee31320f4cb5714162fb463881e582ce18d20f1c273039f13dc27c8c34838b274427a89ce836713d462f41ab89ee13e4639401b8036125c1ec801b092e06a204fc011170d006e04f801b16da13040da81e100220cc20c1c79f0293024c1d083b1074e0b8416f834705c60c3c0c1800f06460c9c18f81ce826b0f04172409f8366006e26081b503c2027c09a80c1038a13040f081ab026a027c06081b50406085c00d8b910292087209ac1ab013e04d45b08a2f15aa05245c54135813e06ac09a84c1036a07840f182030146006c17280571461078e5af8a8d15a62e0414a899e8357027c26081b503c206ac5b080a3023906ae26081e1036a027c24481ab09ee2d8c00d8b90813f04d40da8489013e078c5b38a2f16fa1f645c341e383fe13dc51980571701027e04f8a8f098206d40f08ad509122e1c00181ab171626845c284e105ea03bc17184710a22023a04fc4c1036a0784244813503fe08740d584c10326000c27b8b8115262e544d28b9107d613840498275017e0d1c18e82f505c20b3404f84a50ce106ae01682f70f7206ac1e880ee836702f40d9413786be000c023813683c305140edc22916e906260a2818881cf11340734017802e07a40224193832607941c241cf839e1a920e2cb8500362d820a2c1c503c207140a281db017a2b545c580bd00aa12545be41e196de02f45c44145838a051405e83d883af085c51741cd80362e3a0e2c1c517120cbc0e2c1a5035906fe09a83f8836f0cbc5c441b5836a13d427b8b8c836b2e6c27c8b8a835b009409ac135080506a627b84f91735069e1a982d4833313e45bd418996f613d45bc418180c60c6a0b7c4f5177d05960208a0882b70a3c5014153851e2af20a7c48914d105362448b0e82970a0c11c4129976613dc5d8411d803600045c241018ae60484111811a80ef01dc06d40fd8486326207dc1ad00f2046a076c42b04fa0b8206fc16101bd038603780b1028d022e04585190119035e1a1811d029e06fa05dc1e901c102c61a38676815f042c216810c813b0c9c15f409782a205ba03cc1d703c50056152801480eb0e041fe400181fa000202ec3ef06dd0166121815a805b0d643e6401b8002006c24a802587f22df200dc001009a016400d8001092a009402e82e5017a00040168a2d091e015c5b7405d85ca02f41f584f716f20af41288a2c80b3000402c821d00b202f400081b300b2006c24a82e50002094402e802d805a073202ec0bf063a0b341ce82eb13ce12241688b7680b3000456a80258002123c5c58b890e7e0684115401b800201740128001092a006c4d0898905ca015c24789a280370164000849500360a54519848f05ca015c5cb40258002009402eca8f00020c0a012c025000203ea012c001004a017456a80bd15a10176094800100ba02f414a8b7080bb0dd45b64025804a0166000804d843a2b52012c01b012604a4233810f012e125417283eb05b60fc4058819705c6018c02c805d059202740c08654803704a40008c8517150006026801b0002149c01280af00ea049c163883b10a60404642816502c6082c1068211032e07cc0f8824b0552018c56085c900f206d4058881d1042169a058c0930011) (ReplayFast.packedGroup 6 0x5e24b801717ad01de27c8a5e8067121c62c40238922008c0108a670042008c24a80868047008424a8023006631741838118806712645f24023804606cc27a848b00ed008e27a849917cd008605e8009804600240108a491816034c19083530c5a2bc2014c1850766175461d4023804200a4247804100120084014848f0066008c1724033892200a2011c07500461012014c021001200cc06d80ab008200a4055c489015629940d28a56815701e405580d718760a5c62e40d786a6035a06dc021092a01042458009004200cc24a807907f60d4c21180d78c5a0c1c62c40d598b213d462d40ab97c606145f2407981562b92014c02905c900ce0108009093200cc5328a570696288c3168a6680670b9424b802980ea008c61d81851879008e1a680330c5a3182010c02100f2002406a80210046124424784f700523134582824d168d00a61a6821e8047123c211402181aa002401084f7004629cc1738a5c804700a406b802309120842011c02301af0424172402398920c1c623402181aa13dc01184950041008e24584950356008c21140d58012125c24c84f70042125c02d821081a713d4606401d89ee13e44ee40098012007407a4079891e01e200ec009003a02ee03c8040810f13d4534407989ee008627c8a76803b07e4051801d14c2125c51f848914c6000c3c3898e803b122411a828f092e021a004c01d00f202ec00480d50846034c24882e504860fbc01040d589221012069cbe7051e031e2438c5a817713e403c801d0012121c211828f09ee31c203cc493003b007400481e280e713d4613401d8012007402bc1d304b5007600e800900ae01cc02ecc3d18c2317402e82e480e701d427a800313a22b0c172809301a2022a02bc01d001213dc27c8c7300ae313200ec00909160074039807918b20c1c62e407989ea317c03bc30718b501ce24584f70356008e27c830718e1007624c84228013123c24a80090046007202bc35100ad00762448073003a01e4578401d859e00741478c11078207fa039c4971796125c0ea40238912125c05180730046308c60c813515f5008e1da80c7026a0a3c6154009892a0024011405784ea0b92011c0231812125c5e583070912301a011c0230912062c27b83071825008e011818b00ae07fa011c4971791002600480770176122401140bb891202ea063cc1d060e306a05dc4f7183e30c43ec8c2c80ef01dc24b8bd080ef125c17f4009891201dc0018009011e02ae58583071611023e244807980f207fa004c1510012082c244808f09ee0a3c58b408f891207fc10481d1075e068c63689d90f0e319a03cc079051e315a03cc307078230e203bc489092e000c004820b00ee2f7c5f18be115ca2f9455189b509c21e7c095851108e501de004820b03fe088410483a105c20cfc1a3827480e72f5427b8bd080b70d34189838b0ba9010e2438a70808329a427a8a6680670d3433b4021804202d2011cc23060e308200ecbff060e2ff200bc489051e30e2004c0d7023d001600284890012001400e8495092e00cc020804317c225444a68c591872301c080815b1612054c17280fb0046272c037828b002e051c22080da808700cc0048041000a007424b8011051e2f2a020c0430067002401980bd038100ce0048005092e02f40ea828f006500b627b8b94801f006c5cb4009808200740398005092e052c00180a300122f7c5f18be1136a04ac17a87d105c603ba004c01d0082028c0018073005a01dc4e58c4f18b204ac5848abd0126022c0078009019e0b8c031817500b501de002801d000605a407d82770eda06e410c81eb008a152401e40738082010e00e814b03d1010600e814b0146064c0018005092e00cc24a81ed05ca03ec13b8197037201041f58043072e13dc5f78aa517d226dc57584e1012604ac0be86570ce2045c29c81f08087028c27b8c6313aa2c5c562812b04ea0d1c07182dc8083065c19f815502d20d6a019c01d0296006c197401d800a125c0028489000a123c00e804117c62f445f0803317ae0d2c0d282d51796201415d8c7a808300740208c21051e02aa020c01d015600cc0218041051e30e462b8c07189e0d2c6484041851e30e462b8c0702e201044e58a03027a0282021c01d015600cc0218c5d034a30f2021c0330085015603b80528087010c1478c3900aa315a021cb01034a2c2a00ec0050912007417f8073003a13dc0214077873a03aa021c28f18590076002848f003a001424a84f700532fbc5ed843915d500760028489017a01cc00e803305ca010c27b8028808713dc03b816900f20eb41288c4300863122019c49500090076039800509ee125405e801d0053062c57b84391801007624a807702d21db424a807702d204e410c821b03de07ac022854901021d7400e811b055211f41648033005209ba03cc19b160901de6368c4708722c5a039c229000a123c0a2404385ae0b8c2f6845c80830a3c60383271009001600281b10b6a163c0ca81ef03d6086c03c815f008a09ac0bf8073027a00f201bc207184d001606383d301a6031c0a581e901e20b940028037000e03b420283ef0202010407081ed09ea317410e8ac0806f00140638236800b034c0638005029607a407882e5031e00444ae8961187e08ac5618b0f18b600dc4e8802318c100de07d806f0516051c00b836100ee)) (q (ReplayFast.packedGroup 6 0xa8c6024017802e00a600082b1009d005e24880010032261c4e881e505c9003e00b802909ee00640074031803204da014c019091e06d200bc01903d2008400c801716da121c04f40178032005c03882f7023a06d2010c021005200040f140298032076a010c0290042125405e8491012a01d41fd81a10196021a016cc5101963152012ca0f09f22812010c021004a02440108025004700042024021804a0004010840d00020f22010c029004a000400c8021006202f4172802d0046072c0218b0f033e0aaa018c001003202f415682e5005a008c0e589d10062121c62f402380462822016c167064e31f2011c4f50046281a010c001005a008405e8043033e0d341cb8051169500be53184f914e100b600c8021017a00b417281cb016500860008019017a025c044810302ae18d407f8c9703ea07dc1208c5b12ba28240938123004100b600080950396316c15c805b05e20b8c3c64025804a122400c81b4804b0064012802d170d00960178019004900be0148019028a123c00c802f0f120f62017c18d151d00a601480190066005c017805d09160004142804b184101760cf8019002e0004248848b050a056402e8b5918de03dc58c405d89f2090c5a5404f809e0592017c019002e000405d4029803200cc00b8001005e0fb403c8191033e00a400084f9057a300a017c0190066005c017808f0032029400b402f8032005c000802f050e01740cf844f01521ebc0ac8169048607cc03b40a993ca27e412689fe805f1f6c00c8017000200bc02184f914560944513404394d2072c514402f805e285450c8251142500be00c8017034a000405484f709f200bc0218a74805f006400b81690f9200bc4f140a994d227840f28a2880ef30e4243822518760b8c0d3405d80ee295a019c03300ba02a45fb8af1006a302a054c00103a501e61f68c0d17f62aa403c8b3b057e02a44fa405d80ba122c05580b5092213e40008c2f052630ca05ac0ab00ba122c057849109f2000405a8b1d05262c6205ac00103ce18e41718347058602d40b380e7192e2b2205ac001141e0a4c50640af80020252055c05d0156122c24880af0167000462f829318b502be31a80cb06c902ae00083dc80bb017404780a58002073a047c00118322d0461381e5039627da02ec08f00ba024627b800104210176000805c811f006404782e5012202860008c3b019630fa048c0010122069404cc1cb18bd024636f81a5068e2afc0738a04811f023c58080351879023e02d808f0dbe0d1c0508367191d023e00086df068e02240478a0901ce2b0a047c4f50486105c503405b80020224243805b0396274414f8c5a80b7000400c805b012e1f22044c01905c900ce00c81e1006600645b6848f027500ce0198088807300e405b80b2811300640f0808916ea123c0cc408980320b940f08089091e13e45c1825115b1022600c81e1091e00641ec40738002074c000825a80d7000427b84f913ba0ac4508405b930e270c4cb89d100462662025c4f9185d00d610a8115012100ce1858019035900c61a581a1006100be195802e80630b540668110805f05ac3d7808300d2055c0ce84ad095200c4017826300d6091c2d1857a803300cc2448033092a00cc24b80190066043c10285690286026200cc033021e081404780a5011201cc2b4810d00b6012c1258cad007a029c18b83db08321fd402a8013006a0b1400c40138076004c1644089814a023c19f808f014a08140878569015e048411d822f083232b41c7823d06120fac08984f7071a02d40448aea814b023c5f28569049e2b92047c033040a043c04780730ad20266086812100b605ec025408f8ad2081408780af045e019a032c40118ad016e40081dd05362092019c06500b600cc10085690286048402282490265019602d8099040a0194039810d02f2007c04785248133043c102805b00ca043408580af0476007a047c45307ae152c27640878e7e318203ccc0d16760fb407e407383fa0502036c0df02ad01760c4809480b7102c211404f89f2088a019c177027e041a014cbf90b262cda011c24307de3262010c32b0bb200c41a48ca90956158c3f2809880370494006400996c200160028008802f075c00b81e9091e0f6400bc0090406005c11480210352008c24a801b16fe2a440c0878909122e4a011c01b01460732010c48f0351005e0a2802300b606fa004c01700120084011cb8b091e0f52010c0090352123c00bc009036e006c004c0210012299c04385270042002424b8a3f051e053c5314009801200a40108b0c8013008c01080290012005c61e834d18c219dc1724009891e00a400b80210046002461e82e5069a0344155831307c60f9c15387a3009e0c9c18f81c901e6324416c825d074a01b405285750b8e15842658954805300cc01480748067005c1d985d5011e00a6247802900ea00a40108497091201e2014c021002e008c0144017804201cc00b849317ca0a3c019401780460084039801700b901ce010801707c20084055801700e502ae05580170042008c00480d305ca05cc24983cb00b2031a069c0ab002e008401180d305ca01641e08c5e81a700840048173079613d42468c5a8157005c047c0210046101200bc021002e149c24b8ae5051e05345844017891e008c0108497011e008c0108009002e2f44244817317c1) (q (ReplayFast.packedGroup 6 0xc002815d000d0026001804c800f000c0028add00322b52001c0030932003400480050006001c00c848d02522ee4005805f001e27aa005c0050012001c00c800b1776000c094801f092e0cf41b7400f865600ea003c005000e00240018bbd09ea125c5df40078012002c0f48007004600240008273000200340078027001200da007c00d0002002462f83ef057a299401a8c5c800f002400581e90002001c0068003001e008c1fd8257024e214c642848d18c203b413481df07de19dc2648802801f028c0048003091a000406a801100ad00360048005165a00640578b228013003427c8009000a005a006c49700050026005800309f2002424b80308013000400784f909ee313427b800109f2003400483eb04a209d405f8347063a0b341c7838d07420b8461a400f8932000a006c01905ca125404a400989f20022005c4930005002600c80bd0006002424b8b72801302f40394005800600141ab879d04020114124821b035e026c0f8810502bd000e0018005005a04b401740038012003c001800b16522e7c0068129038e2e8c2478020801b002c007800909f2004a005c00f001a000c004800f00360024007800b002a04a424a83be802b003c00481c71536123c1df400b8012003c0ae80150012003c0058025003a0944094401d89f202e41d6848b092212545e28bc301ee0b640b58069003e0d1c015400b8012003c0748009002a003c09481090016007c004800f0252071c00a84f9003a01ec160401d801e00744d540258012003c0128129092a00e2012c009001e13e40e389f1091e27b2001c00f000600360068b2e8007000c004800f09ee13e42448bc6802712545d240038006002400784f709f22f044f78bc705a200fa001c009001e05740098003002b002405e800f03b1004e00480bd001e076400780470252002400680150026002c4d6401d891e0092009c00f001a2a72005c093017e0c7416482cd05c60e3c005834f002500560078b2e801b13dc004c00f003a00cc5968add15322ef401e8bb9008200544d48093005200445d38047014604a45db87870012022c006806d015a0c42014cb2d15ba2a640498bbd175a0314316879f03f602341a3820b003e033c033806104ce002200ac0410066003c01e8bb9177a00745968add00522e9c0088bad09ea18b45df8347091e00545dd80f7003d00a6019800f177a00a4094849502dd00a60208033001e0074014801f00062eb406285d480532cb40148bbf091e2eec160805505f22eb406282d28083003c01989eb003a00cc007803d177205ac54c8b2d0c6a020c5df803f892a04a201ec033001e2ef427a803e8067001420f801d040a15a4313802d01f2019c002402d800a15a40978205021a1e7420f807d005a0114024823f007a0aca00ec00f1742001400e8bcb1546003c5d08005083e2f7c57282050ad2189c09083751369003e019800f00320212019c00f006500560e18227191e039400a81bc807f12245df403b953231f40b080c88027024c03f400d863a0b2417182cd040a15a40868121056e00ec009806300de00344d4403989f227c2019c001084500be10d8cac803f007c51b402d821604340c38130803b1e741028569083e007446b813107b6020200ec205021a107c3ce83db003a12cc2834025935e003c4dc402189f22e9200fc4f71471007600f810c803713dc5d7401789ee2f1a007c017017a003c00b800100420094017801b001e005c000802100320044172801d0066028401c837100a2030c016403994ca032c53440338022121c0198c3918b60164584401d803a072c1168a56806729a412f805a805f006c00780330002059c3d780408037005c05e8021001e005c000801b004b1244245801118ae2d2c0658c5a8037008400d800f002e0094000801905120b94050802918be2c3c0d08086805301bc1f782430071009600c801105ca007427a81cb1879007600089d118b60494243840118bd006e00b80bd001e005c00d8021001e0ae400e849106be1284245801100ca049c179401d8042003c0008019003a0b9420b80dd048630fa00ec033001d006e05e801b0922010a00dc01905ca000400e801b1385007600081250562100414f804b0049006e4e8809d130d005e0078021002e00a40398003014613e400d804f02c205a400e833b02da029c01f401d800200bc1b88c648037006c17c80530f9d006e00084f9009e05a400d81ab0802049400e401b800201c41b1848705c6051c031801b13ad013e00087c9003900a6010800f002e01ac0398029006700040274029818213e427b8001054631aa00bc021001e0174010800f002e000402b8021001e000400c80770052011c051802d05c900a6014803280ef008400780010032010c02382e50142036404c40438052261c21989cc802f010c248800100320b9400b8003181a2fec60280b10941005e00b8289024e000c65f8a48808701e4021808914920a1403b408981120004243829f01a9022605189c8808701e40218001090e0dc414f802e8087263c142804280f30004044805704660bbc03c4089824e01e603882e306c6051c031800d090e098407f4077890e301a00bc01700bb0004001805680b7121c531404b890e280a021c4871395005e00b8033024a0ac465f89e0806700040e2401780e2005c14682f913ea) (ReplayFast.packedGroup 0 0x1c0028001000601d2002c003000a094a003c0090032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19800 : (runProg 6 (evenMask 217) (s19800,get4 s19800 0) p19800).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6635 := (m.poolC false [40, 53] [63] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6651 := (m.poolC false [40, 60] [63] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h5 h9 h50 h57 h73 h89 h117 h122 h123
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u74 := (R u89 (R u73 (R u65 Z440 65) 73) 89)
  have u75 := (R u89 (R u73 (R u65 Z446 65) 73) 89)
  have u77 := (R u89 (R u73 (R u65 Z449 65) 73) 89)
  have u105 := (R u89 (R u73 (R u65 Z452 65) 73) 89)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u114 := (R u117 (R u113 Z2507 113) 117)
  have u115 := (R u117 (R u113 Z2511 113) 117)
  have u121 := (R u117 (R u113 Z2515 113) 117)
  have u58 := (R u122 Z2946 122)
  have u129 := (R (R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17) u33 33)
  have u193 := (R u129 Z3317 129)
  have u194 := (R u193 Z3318 193)
  have u195 := (R u129 Z3319 129)
  have u196 := (R u195 Z3320 195)
  have u197 := (R u129 Z3321 129)
  have u198 := (R u197 Z3322 197)
  have u199 := (R u129 Z3323 129)
  have u200 := (R u199 Z3324 199)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u138 := (R Z3412 u194 194)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s19800 := ⟨⟨⟨⟨⟨⟨Z141,Z5864,Z141,Z141⟩,⟨(R u89 Z1338 89),(R Z7016 u105 105),(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u48 Z2351 48),(R Z7746 u123 123),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3886⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),(R Z6212 u74 74),(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1582 32),(R (R Z7190 u74 74) u77 77),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R (R Z2676 u114 114) u115 115),Z5062⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R Z6488 u123 123),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1860,(R (R Z7370 u75 75) u105 105),Z1860,Z1860⟩,(R u122 Z2988 122),Z5242⟩,⟨⟨Z1131,Z6700,Z1131,Z1131⟩,⟨(R u112 Z2067 112),(R Z7544 u123 123),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3397,Z5603⟩⟩,⟨⟨⟨Z247,(R Z6003 u105 105),Z247,Z247⟩,⟨(R u32 Z1424 32),(R Z7059 u75 75),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2403 48),(R Z7777 u105 105),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z4817⟩,⟨⟨(R (R Z614 u74 74) u75 75),(R Z6302 u77 77),(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u96 Z1646 96),(R Z7230 u74 74),(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2749,Z5096⟩,⟨⟨Z989,(R Z6576 u105 105),Z989,Z989⟩,⟨Z1927,(R Z7403 u77 77),Z1927,Z1927⟩,(R Z3075 u58 58),Z5277⟩,⟨⟨Z1161,(R Z6799 u105 105),Z1161,Z1161⟩,⟨Z2189,(R Z7571 u105 105),Z2189,Z2189⟩,Z3589,Z5720⟩⟩,⟨⟨⟨(R Z299 u66 66),Z6070,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1480,Z7114,Z1480,Z1480⟩,⟨(R u48 Z2462 48),Z7804,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z4916⟩,⟨⟨Z680,Z6372,Z680,Z680⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R Z7276 u74 74) u105 105) u123 123),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,Z2787,Z5145⟩,⟨⟨Z1029,Z6616,Z1029,Z1029⟩,⟨Z1972,(R (R Z7454 u77 77) u105 105),Z1972,Z1972⟩,(R Z3180 u58 58),Z5368⟩,⟨⟨Z1198,(R Z6854 u123 123),Z1198,Z1198⟩,⟨(R u48 Z2249 48),(R Z7625 u123 123),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3715,Z5776⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z6122,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1534 32),(R Z7152 u105 105),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2484 112),(R (R Z7832 u105 105) u123 123),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z4998⟩,⟨⟨Z743,Z6428,Z743,Z743⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z7333 u75 75),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,Z2841,Z5192⟩,⟨⟨Z1095,(R Z6651 u105 105),Z1095,Z1095⟩,⟨Z2021,(R Z7494 u105 105),Z2021,Z2021⟩,(R u48 (R u32 Z3274 32) 48),Z5471⟩,⟨⟨(R u96 Z1242 96),(R Z6894 u105 105),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2302,(R Z7668 u105 105),Z2302,Z2302⟩,Z3861,Z5826⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u132 132),Z5872,(R (R (R Z162 u2 2) u3 3) u132 132),(R (R (R Z162 u2 2) u3 3) u132 132)⟩,⟨(R u122 Z1351 122),(R Z7021 u105 105),(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u48 Z2362 48),(R Z7750 u105 105),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z4760⟩,⟨⟨Z531,(R Z6254 u75 75),Z531,Z531⟩,⟨(R u96 Z1603 96),(R (R (R Z7200 u74 74) u77 77) u123 123),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u117 (R u113 Z2712 113) 117),Z5066⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),(R Z6542 u105 105),(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1870,(R (R Z7378 u75 75) u105 105),Z1870,Z1870⟩,(R u122 (R (R Z2996 u114 114) u121 121) 122),Z5257⟩,⟨⟨Z1140,Z6734,Z1140,Z1140⟩,⟨(R u112 Z2076 112),(R Z7548 u105 105),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3436,Z5671⟩⟩,⟨⟨⟨Z267,Z6014,Z267,Z267⟩,⟨(R u32 Z1431 32),(R (R Z7075 u77 77) u105 105),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2410 48),Z7782,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z4854⟩,⟨⟨Z622,(R Z6318 u77 77),Z622,Z622⟩,⟨(R u96 Z1651 96),(R (R Z7250 u74 74) u105 105),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R (R (R Z2757 u50 50) u53 53) u182 182),Z5106⟩,⟨⟨Z999,Z6588,Z999,Z999⟩,⟨Z1932,(R Z7411 u77 77),Z1932,Z1932⟩,(R u57 Z3106 57),Z5293⟩,⟨⟨Z1167,(R Z6811 u105 105),Z1167,Z1167⟩,⟨Z2202,Z7593,Z2202,Z2202⟩,Z3616,Z5731⟩⟩,⟨⟨⟨Z310,Z6080,Z310,Z310⟩,⟨(R u89 Z1503 89),(R Z7130 u105 105),(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u112 Z2472 112),(R Z7813 u123 123),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z4926⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z6380,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R Z7289 u74 74),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,Z2807,Z5154⟩,⟨⟨Z1038,Z6628,Z1038,Z1038⟩,⟨Z1978,(R (R Z7468 u77 77) u105 105),Z1978,Z1978⟩,(R u122 Z3191 122),Z5389⟩,⟨⟨(R u32 Z1209 32),(R Z6863 u105 105),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2260 48),Z7644,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3761,Z5785⟩⟩,⟨⟨⟨Z377,(R Z6142 u105 105),Z377,Z377⟩,⟨(R u96 Z1559 96),(R Z7157 u105 105),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2645,Z7839,Z2645,Z2645⟩,Z5028⟩,⟨⟨(R Z774 u77 77),Z6454,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1822,(R Z7339 u75 75),Z1822,Z1822⟩,Z2866,Z5203⟩,⟨⟨Z1102,Z6660,Z1102,Z1102⟩,⟨Z2027,(R Z7510 u123 123),Z2027,Z2027⟩,(R u112 (R u96 Z3300 96) 112),Z5484⟩,⟨⟨(R u89 Z1281 89),(R Z6952 u105 105),(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2312,(R Z7676 u123 123),Z2312,Z2312⟩,Z3873,Z5832⟩⟩⟩,⟨⟨⟨⟨Z185,Z5934,Z185,Z185⟩,⟨Z1377,(R Z7036 u123 123),Z1377,Z1377⟩,⟨(R u112 Z2376 112),Z7759,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z4773⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),(R (R Z6268 u75 75) u105 105),(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u32 Z1629 32),(R Z7211 u74 74),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u117 (R u113 Z2719 113) 117),Z5070⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z6554,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z7384 u75 75),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,(R u57 Z3002 57),Z5261⟩,⟨⟨Z1145,Z6747,Z1145,Z1145⟩,⟨Z2145,(R Z7555 u123 123),Z2145,Z2145⟩,Z3455,Z5693⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z6028,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1445 96),Z7089,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2432 112),(R Z7792 u123 123),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z4893⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),(R Z6328 u77 77),(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1655 96),(R (R Z7265 u74 74) u105 105),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u117 Z2764 117),Z5122⟩,⟨⟨Z1017,Z6600,Z1017,Z1017⟩,⟨Z1948,(R Z7422 u77 77),Z1948,Z1948⟩,(R u57 Z3118 57),Z5303⟩,⟨⟨Z1186,Z6819,Z1186,Z1186⟩,⟨Z2208,(R Z7605 u105 105),Z2208,Z2208⟩,Z3620,Z5742⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z6098,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨(R u32 Z1520 32),Z7137,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2476 112),(R Z7819 u105 105),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z4940⟩,⟨⟨Z735,Z6398,Z735,Z735⟩,⟨Z1770,(R Z7310 u75 75),Z1770,Z1770⟩,(R u117 Z2817 117),Z5173⟩,⟨⟨Z1042,(R Z6635 u105 105),Z1042,Z1042⟩,⟨Z1993,(R (R Z7473 u77 77) u105 105),Z1993,Z1993⟩,Z3232,Z5422⟩,⟨⟨(R u32 Z1219 32),(R Z6868 u105 105),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2274 112),(R Z7653 u105 105),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3827,Z5810⟩⟩,⟨⟨⟨Z404,(R Z6164 u123 123),Z404,Z404⟩,⟨(R u32 Z1573 32),Z7166,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R Z7848 u123 123),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,Z5047⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6466 u105 105),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1844,(R (R Z7355 u75 75) u105 105),Z1844,Z1844⟩,Z2891,Z5221⟩,⟨⟨Z1115,Z6672,Z1115,Z1115⟩,⟨(R u48 Z2045 48),(R Z7529 u123 123),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3331,Z5508⟩,⟨⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z6970,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R Z2342 u105 105),Z7684,(R Z2342 u105 105),(R Z2342 u105 105)⟩,Z3877,Z5852⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5974,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u89 Z1388 89),(R (R Z7046 u74 74) u105 105),(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u112 Z2387 112),(R Z7769 u105 105),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z4799⟩,⟨⟨Z590,(R (R Z6286 u75 75) u123 123),Z590,Z590⟩,⟨(R u32 Z1642 32),(R (R Z7220 u74 74) u105 105),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u117 (R u113 Z2726 113) 117),Z5083⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z6568,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u117 Z1911 117),(R Z7391 u75 75),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u57 Z3015 57),Z5265⟩,⟨⟨Z1154,(R (R Z6786 u77 77) u105 105),Z1154,Z1154⟩,⟨(R Z2162 u58 58),Z7563,(R Z2162 u58 58),(R Z2162 u58 58)⟩,Z3528,Z5701⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z6042 u77 77),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1456 96),(R Z7105 u123 123),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2436 112),(R Z7798 u105 105),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z4903⟩,⟨⟨Z676,(R Z6346 u77 77),Z676,Z676⟩,⟨Z1712,(R Z7271 u74 74),Z1712,Z1712⟩,Z2775,Z5139⟩,⟨⟨Z1022,Z6608,Z1022,Z1022⟩,⟨Z1966,(R Z7445 u77 77),Z1966,Z1966⟩,(R u117 Z3151 117),Z5307⟩,⟨⟨Z1191,Z6828,Z1191,Z1191⟩,⟨(R (R (R Z2238 u75 75) u105 105) u123 123),(R Z7613 u105 105),(R (R (R Z2238 u75 75) u105 105) u123 123),(R (R (R Z2238 u75 75) u105 105) u123 123)⟩,Z3675,Z5746⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R Z6110 u77 77),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1530 32),Z7146,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2480 112),(R (R Z7825 u105 105) u123 123),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z4965⟩,⟨⟨Z739,Z6412,Z739,Z739⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R Z7319 u75 75),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,(R u117 Z2827 117),Z5185⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R Z6646 u105 105) u123 123),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z2010,(R Z7482 u77 77),Z2010,Z2010⟩,(R Z3260 u123 123),Z5453⟩,⟨⟨(R u96 Z1235 96),(R Z6879 u123 123),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2281 112),Z7663,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3835,Z5815⟩⟩,⟨⟨⟨Z475,(R Z6200 u74 74),Z475,Z475⟩,⟨(R u32 Z1577 32),(R (R Z7180 u74 74) u75 75),(R u32 Z1577 32),(R u32 Z1577 32)⟩,Z2672,Z5057⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6472,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1848,(R Z7362 u75 75),Z1848,Z1848⟩,(R u57 (R u49 Z2910 49) 57),Z5229⟩,⟨⟨Z1126,Z6688,Z1126,Z1126⟩,⟨(R u112 Z2058 112),(R Z7537 u123 123),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3339,Z5537⟩,⟨⟨(R (R Z1330 u25 25) u58 58),(R Z7009 u105 105),(R (R Z1330 u25 25) u58 58),(R (R Z1330 u25 25) u58 58)⟩,⟨(R (R Z2346 u77 77) u105 105),Z7740,(R (R Z2346 u77 77) u105 105),(R (R Z2346 u77 77) u105 105)⟩,Z3881,Z5859⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z5865,Z158,Z158⟩,⟨(R u122 (R u89 Z1340 89) 122),(R Z7017 u105 105),(R u122 (R u89 Z1340 89) 122),(R u122 (R u89 Z1340 89) 122)⟩,⟨(R u48 Z2352 48),Z7747,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z4751⟩,⟨⟨Z518,(R Z6216 u74 74),Z518,Z518⟩,⟨(R u96 Z1599 96),(R (R (R Z7195 u74 74) u77 77) u105 105),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R (R Z2677 u114 114) u115 115),Z5063⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z6492,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1865,(R Z7371 u75 75),Z1865,Z1865⟩,(R u122 Z2991 122),Z5253⟩,⟨⟨Z1133,(R Z6710 u123 123),Z1133,Z1133⟩,⟨(R u112 Z2071 112),Z7545,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3399,Z5638⟩⟩,⟨⟨⟨Z261,Z6006,Z261,Z261⟩,⟨(R u32 Z1425 32),(R (R Z7061 u75 75) u105 105),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2404 48),(R Z7778 u105 105),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z4818⟩,⟨⟨(R Z616 u75 75),(R Z6304 u77 77),(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1647 96),(R (R Z7231 u74 74) u105 105),(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z2750,Z5097⟩,⟨⟨Z990,Z6580,Z990,Z990⟩,⟨Z1929,(R (R Z7404 u77 77) u105 105),Z1929,Z1929⟩,(R Z3078 u58 58),Z5280⟩,⟨⟨Z1164,Z6802,Z1164,Z1164⟩,⟨Z2193,Z7574,Z2193,Z2193⟩,Z3591,Z5724⟩⟩,⟨⟨⟨Z300,(R Z6073 u105 105),Z300,Z300⟩,⟨Z1486,(R Z7116 u123 123),Z1486,Z1486⟩,⟨(R u48 Z2466 48),(R Z7806 u123 123),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z4920⟩,⟨⟨Z695,(R Z6374 u105 105),Z695,Z695⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R Z7277 u74 74) u105 105),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,Z2795,Z5146⟩,⟨⟨Z1030,(R Z6622 u123 123),Z1030,Z1030⟩,⟨Z1974,(R (R Z7459 u77 77) u123 123),Z1974,Z1974⟩,(R Z3181 u58 58),Z5380⟩,⟨⟨Z1200,(R Z6856 u105 105),Z1200,Z1200⟩,⟨(R u48 Z2254 48),Z7626,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3758,Z5778⟩⟩,⟨⟨⟨Z353,Z6130,Z353,Z353⟩,⟨(R u32 Z1535 32),(R Z7153 u105 105),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2485 112),(R Z7835 u123 123),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z4999⟩,⟨⟨Z749,Z6432,Z749,Z749⟩,⟨Z1818,(R Z7335 u75 75),Z1818,Z1818⟩,Z2856,Z5196⟩,⟨⟨Z1096,(R Z6652 u105 105),Z1096,Z1096⟩,⟨Z2022,(R Z7499 u123 123),Z2022,Z2022⟩,(R u48 (R u32 Z3280 32) 48),Z5472⟩,⟨⟨(R u96 Z1244 96),(R Z6899 u123 123),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2304,(R Z7669 u105 105),Z2304,Z2304⟩,Z3862,Z5827⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),Z5879,(R (R (R Z163 u2 2) u3 3) u132 132),(R (R (R Z163 u2 2) u3 3) u132 132)⟩,⟨Z1360,(R Z7029 u123 123),Z1360,Z1360⟩,⟨(R u48 Z2363 48),(R (R Z7752 u105 105) u123 123),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z4763⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),(R Z6260 u75 75),(R (R (R Z533 u3 3) u9 9) u139 139),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1604 96),(R (R Z7201 u74 74) u77 77),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u117 (R u113 Z2713 113) 117),Z5067⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z6548,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1871,(R (R Z7379 u75 75) u105 105),Z1871,Z1871⟩,(R u122 (R (R Z2997 u114 114) u121 121) 122),Z5258⟩,⟨⟨Z1142,Z6738,Z1142,Z1142⟩,⟨(R u57 Z2095 57),(R (R Z7550 u105 105) u123 123),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3437,Z5679⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),(R Z6022 u123 123),(R (R (R Z268 u2 2) u5 5) u134 134),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨(R u32 Z1432 32),(R Z7081 u77 77),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2411 48),Z7787,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z4863⟩,⟨⟨Z628,(R Z6320 u77 77),Z628,Z628⟩,⟨(R u96 Z1652 96),(R (R Z7255 u74 74) u123 123),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R (R Z2758 u53 53) u182 182),Z5107⟩,⟨⟨Z1005,(R Z6594 u123 123),Z1005,Z1005⟩,⟨Z1934,(R Z7415 u77 77),Z1934,Z1934⟩,Z3108,Z5298⟩,⟨⟨Z1177,Z6814,Z1177,Z1177⟩,⟨Z2203,(R Z7595 u123 123),Z2203,Z2203⟩,Z3617,Z5733⟩⟩,⟨⟨⟨Z320,Z6082,Z320,Z320⟩,⟨(R u89 Z1505 89),Z7133,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2473 112),Z7814,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z4932⟩,⟨⟨(R Z721 u77 77),Z6384,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R Z7292 u74 74) u123 123),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,(R (R (R Z2808 u51 51) u53 53) u183 183),Z5156⟩,⟨⟨Z1039,(R Z6632 u105 105),Z1039,Z1039⟩,⟨Z1989,(R (R Z7469 u77 77) u105 105),Z1989,Z1989⟩,Z3208,Z5414⟩,⟨⟨(R u32 Z1215 32),(R Z6864 u105 105),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2261 48),(R Z7645 u105 105),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3762,Z5786⟩⟩,⟨⟨⟨Z378,Z6148,Z378,Z378⟩,⟨(R u96 Z1560 96),(R Z7161 u123 123),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2646,(R Z7842 u123 123),Z2646,Z2646⟩,Z5042⟩,⟨⟨Z777,Z6458,Z777,Z777⟩,⟨Z1828,(R (R Z7341 u75 75) u123 123),Z1828,Z1828⟩,Z2867,Z5211⟩,⟨⟨Z1105,(R Z6666 u123 123),Z1105,Z1105⟩,⟨Z2028,Z7511,Z2028,Z2028⟩,(R u112 (R u96 Z3306 96) 112),Z5487⟩,⟨⟨(R u89 (R u73 Z1283 73) 89),(R Z6964 u105 105),(R u89 (R u73 Z1283 73) 89),(R u89 (R u73 Z1283 73) 89)⟩,⟨Z2313,Z7677,Z2313,Z2313⟩,Z3874,Z5833⟩⟩⟩,⟨⟨⟨⟨Z186,(R Z5946 u123 123),Z186,Z186⟩,⟨Z1379,(R (R Z7037 u74 74) u75 75),Z1379,Z1379⟩,⟨(R u112 Z2377 112),(R Z7761 u123 123),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z4775⟩,⟨⟨Z567,(R Z6272 u75 75),Z567,Z567⟩,⟨(R u32 Z1633 32),(R (R Z7213 u74 74) u123 123),(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R u117 (R u113 Z2720 113) 117),Z5071⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R Z6562 u123 123),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R Z7386 u75 75) u123 123),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,Z3005,Z5262⟩,⟨⟨Z1146,(R (R Z6749 u74 74) u77 77),Z1146,Z1146⟩,⟨Z2151,Z7557,Z2151,Z2151⟩,Z3456,Z5694⟩⟩,⟨⟨⟨Z288,Z6030,Z288,Z288⟩,⟨(R u96 Z1446 96),(R Z7093 u123 123),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2433 112),Z7793,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z4898⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),(R Z6330 u77 77),(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1656 96),(R Z7266 u74 74),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u117 Z2769 117),Z5133⟩,⟨⟨Z1018,(R Z6602 u105 105),Z1018,Z1018⟩,⟨Z1950,(R (R Z7427 u77 77) u105 105),Z1950,Z1950⟩,Z3121,Z5304⟩,⟨⟨Z1187,Z6821,Z1187,Z1187⟩,⟨Z2209,(R Z7610 u123 123),Z2209,Z2209⟩,Z3656,Z5743⟩⟩,⟨⟨⟨Z334,Z6100,Z334,Z334⟩,⟨(R u32 Z1521 32),(R Z7138 u105 105),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2477 112),(R (R Z7821 u105 105) u123 123),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z4946⟩,⟨⟨Z736,Z6400,Z736,Z736⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),(R Z7312 u75 75),(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,Z2821,Z5178⟩,⟨⟨Z1044,(R Z6636 u105 105),Z1044,Z1044⟩,⟨Z1996,(R (R Z7477 u77 77) u123 123),Z1996,Z1996⟩,Z3234,Z5423⟩,⟨⟨(R u32 Z1221 32),Z6874,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2275 112),Z7654,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3829,Z5811⟩⟩,⟨⟨⟨Z405,Z6166,Z405,Z405⟩,⟨(R u32 Z1574 32),(R Z7168 u123 123),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R Z7851 u123 123),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,Z5050⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6467 u105 105),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1845,(R Z7357 u75 75),Z1845,Z1845⟩,Z2892,Z5223⟩,⟨⟨Z1119,Z6676,Z1119,Z1119⟩,⟨(R u48 Z2047 48),Z7530,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3333,Z5524⟩,⟨⟨Z1307,(R Z6975 u105 105),Z1307,Z1307⟩,⟨(R (R Z2343 u77 77) u105 105),(R Z7687 u123 123),(R (R Z2343 u77 77) u105 105),(R (R Z2343 u77 77) u105 105)⟩,Z3878,Z5855⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5978,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u89 Z1397 89),(R Z7052 u74 74),(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u112 Z2389 112),Z7771,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z4805⟩,⟨⟨Z591,(R (R Z6288 u75 75) u123 123),Z591,Z591⟩,⟨(R u96 Z1643 96),(R Z7223 u74 74),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u117 Z2731 117),Z5087⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z6570,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R Z7393 u75 75) u123 123),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,Z3018,Z5266⟩,⟨⟨Z1155,(R (R Z6791 u77 77) u123 123),Z1155,Z1155⟩,⟨(R u122 Z2176 122),(R Z7566 u123 123),(R u122 Z2176 122),(R u122 Z2176 122)⟩,Z3533,Z5704⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z6044 u77 77),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1457 96),Z7108,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2456 48),(R Z7799 u105 105),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z4904⟩,⟨⟨Z677,(R Z6348 u77 77),Z677,Z677⟩,⟨Z1723,(R (R Z7272 u74 74) u105 105),Z1723,Z1723⟩,Z2776,Z5141⟩,⟨⟨Z1023,Z6610,Z1023,Z1023⟩,⟨Z1969,(R (R Z7446 u77 77) u105 105),Z1969,Z1969⟩,(R Z3154 u121 121),Z5309⟩,⟨⟨Z1193,Z6840,Z1193,Z1193⟩,⟨(R (R (R Z2239 u75 75) u105 105) u123 123),(R Z7614 u105 105),(R (R (R Z2239 u75 75) u105 105) u123 123),(R (R (R Z2239 u75 75) u105 105) u123 123)⟩,Z3677,Z5758⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z6114,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1531 32),Z7148,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2481 112),(R Z7826 u105 105),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z4971⟩,⟨⟨Z740,Z6418,Z740,Z740⟩,⟨Z1796,(R Z7323 u75 75),Z1796,Z1796⟩,(R u117 Z2828 117),Z5186⟩,⟨⟨Z1070,(R (R Z6648 u105 105) u123 123),Z1070,Z1070⟩,⟨Z2014,(R (R Z7484 u77 77) u123 123),Z2014,Z2014⟩,Z3261,Z5459⟩,⟨⟨(R u96 Z1236 96),Z6880,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2285 112),(R Z7665 u123 123),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3841,Z5816⟩⟩,⟨⟨⟨Z478,(R Z6202 u74 74),Z478,Z478⟩,⟨(R u32 Z1578 32),(R (R (R Z7186 u74 74) u75 75) u123 123),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2673,Z5058⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6474,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1853,(R (R Z7363 u75 75) u105 105),Z1853,Z1853⟩,(R (R u57 (R Z2916 u25 25) 57) u58 58),Z5230⟩,⟨⟨Z1127,(R Z6694 u123 123),Z1127,Z1127⟩,⟨(R u112 Z2061 112),Z7538,(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3393,Z5562⟩,⟨⟨(R Z1333 u58 58),Z7012,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R (R Z2347 u77 77) u105 105),(R Z7741 u105 105),(R (R Z2347 u77 77) u105 105),(R (R Z2347 u77 77) u105 105)⟩,Z3882,Z5860⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z5870,Z159,Z159⟩,⟨(R u122 (R u89 Z1342 89) 122),(R Z7018 u105 105),(R u122 (R u89 Z1342 89) 122),(R u122 (R u89 Z1342 89) 122)⟩,⟨(R u48 Z2360 48),(R Z7748 u105 105),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z4754⟩,⟨⟨Z519,(R Z6230 u74 74),Z519,Z519⟩,⟨(R u96 Z1600 96),(R (R Z7196 u74 74) u77 77),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R (R Z2678 u114 114) u115 115),Z5064⟩,⟨⟨Z920,Z6534,Z920,Z920⟩,⟨Z1866,(R (R Z7375 u75 75) u123 123),Z1866,Z1866⟩,(R u122 (R (R Z2993 u114 114) u121 121) 122),Z5254⟩,⟨⟨Z1138,(R Z6712 u123 123),Z1138,Z1138⟩,⟨(R u112 Z2073 112),(R Z7546 u105 105),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3433,Z5649⟩⟩,⟨⟨⟨Z262,Z6008,Z262,Z262⟩,⟨(R u32 Z1426 32),(R Z7064 u75 75),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2405 48),(R (R Z7780 u105 105) u123 123),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z4822⟩,⟨⟨(R Z617 u74 74),(R Z6310 u77 77),(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1649 96),(R (R Z7236 u74 74) u123 123),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2754,Z5100⟩,⟨⟨Z992,Z6584,Z992,Z992⟩,⟨Z1930,(R (R Z7409 u77 77) u123 123),Z1930,Z1930⟩,(R Z3103 u123 123),Z5284⟩,⟨⟨Z1165,(R Z6804 u123 123),Z1165,Z1165⟩,⟨Z2198,Z7577,Z2198,Z2198⟩,Z3614,Z5727⟩⟩,⟨⟨⟨Z308,(R Z6074 u105 105),Z308,Z308⟩,⟨(R Z1488 u25 25),Z7128,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨(R u48 Z2467 48),Z7808,(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z4921⟩,⟨⟨Z697,(R Z6376 u105 105),Z697,Z697⟩,⟨Z1749,(R (R Z7285 u74 74) u123 123),Z1749,Z1749⟩,Z2796,Z5147⟩,⟨⟨Z1031,(R Z6624 u123 123),Z1031,Z1031⟩,⟨Z1976,(R (R Z7461 u77 77) u105 105),Z1976,Z1976⟩,Z3182,Z5381⟩,⟨⟨(R u32 Z1203 32),Z6859,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2255 48),Z7629,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3759,Z5783⟩⟩,⟨⟨⟨Z359,Z6134,Z359,Z359⟩,⟨(R u96 Z1547 96),(R Z7154 u105 105),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2487 112),Z7836,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z5001⟩,⟨⟨Z770,Z6434,Z770,Z770⟩,⟨Z1819,(R (R Z7336 u75 75) u105 105),Z1819,Z1819⟩,Z2864,Z5197⟩,⟨⟨Z1100,Z6656,Z1100,Z1100⟩,⟨Z2024,Z7504,Z2024,Z2024⟩,(R u48 (R u32 Z3283 32) 48),Z5478⟩,⟨⟨(R u96 Z1245 96),(R Z6924 u75 75),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2305,(R (R Z7671 u105 105) u123 123),Z2305,Z2305⟩,Z3863,Z5830⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),(R Z5887 u74 74),(R (R (R Z164 u2 2) u3 3) u132 132),(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨Z1368,Z7030,Z1368,Z1368⟩,⟨(R u48 Z2364 48),(R Z7753 u105 105),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z4767⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),(R Z6262 u75 75),(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1605 96),(R Z7207 u74 74),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u117 (R u113 Z2714 113) 117),Z5068⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z6550,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1873,(R (R (R Z7381 u75 75) u105 105) u123 123),Z1873,Z1873⟩,(R u122 (R Z2998 u114 114) 122),Z5259⟩,⟨⟨Z1143,Z6739,Z1143,Z1143⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R Z7551 u105 105),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,Z3439,Z5686⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),(R Z6024 u123 123),(R (R (R Z269 u2 2) u5 5) u134 134),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1440 96),Z7085,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2428 112),(R Z7789 u123 123),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z4868⟩,⟨⟨Z634,(R (R Z6322 u77 77) u105 105),Z634,Z634⟩,⟨(R u96 Z1653 96),(R Z7261 u74 74),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R (R (R Z2759 u50 50) u53 53) u182 182),Z5110⟩,⟨⟨Z1014,(R Z6596 u123 123),Z1014,Z1014⟩,⟨Z1941,(R (R Z7416 u77 77) u105 105),Z1941,Z1941⟩,Z3109,Z5299⟩,⟨⟨Z1180,(R Z6816 u123 123),Z1180,Z1180⟩,⟨Z2204,(R Z7598 u105 105),Z2204,Z2204⟩,Z3618,Z5738⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z6084,(R (R (R Z321 u3 3) u5 5) u135 135),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨(R u89 Z1510 89),(R Z7135 u123 123),(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u112 Z2474 112),(R Z7817 u123 123),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z4933⟩,⟨⟨(R Z723 u74 74),Z6388,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z7300 u75 75) u77 77) u105 105),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,(R (R (R Z2810 u51 51) u53 53) u183 183),Z5160⟩,⟨⟨Z1040,(R Z6633 u105 105),Z1040,Z1040⟩,⟨Z1990,(R (R Z7470 u77 77) u105 105),Z1990,Z1990⟩,Z3222,Z5416⟩,⟨⟨(R u32 Z1216 32),(R Z6865 u105 105),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2269 112),Z7648,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3763,Z5787⟩⟩,⟨⟨⟨Z379,Z6154,Z379,Z379⟩,⟨(R u96 Z1561 96),Z7162,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2647,(R Z7844 u123 123),Z2647,Z2647⟩,Z5043⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6462,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1833,(R Z7342 u75 75),Z1833,Z1833⟩,Z2887,Z5213⟩,⟨⟨Z1112,(R Z6668 u123 123),Z1112,Z1112⟩,⟨(R u48 Z2039 48),(R Z7524 u105 105),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u112 (R u96 Z3309 96) 112),Z5502⟩,⟨⟨(R u89 (R u73 Z1286 73) 89),Z6967,(R u89 (R u73 Z1286 73) 89),(R u89 (R u73 Z1286 73) 89)⟩,⟨Z2314,(R Z7680 u123 123),Z2314,Z2314⟩,Z3875,Z5837⟩⟩⟩,⟨⟨⟨⟨Z187,Z5951,Z187,Z187⟩,⟨Z1380,(R (R Z7038 u74 74) u77 77),Z1380,Z1380⟩,⟨(R u112 Z2385 112),(R Z7764 u123 123),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z4779⟩,⟨⟨Z568,(R Z6276 u75 75),Z568,Z568⟩,⟨(R u32 Z1636 32),(R Z7214 u74 74),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u117 (R u113 Z2724 113) 117),Z5072⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R Z6564 u123 123),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1899,(R Z7387 u75 75),Z1899,Z1899⟩,Z3009,Z5263⟩,⟨⟨Z1147,(R Z6756 u74 74),Z1147,Z1147⟩,⟨Z2154,(R Z7559 u123 123),Z2154,Z2154⟩,Z3465,Z5695⟩⟩,⟨⟨⟨Z289,(R Z6038 u75 75),Z289,Z289⟩,⟨(R u96 Z1450 96),Z7097,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2434 112),(R Z7796 u123 123),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z4900⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),(R Z6332 u77 77),(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1657 96),(R Z7268 u74 74),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u117 Z2770 117),Z5137⟩,⟨⟨Z1019,(R Z6604 u105 105),Z1019,Z1019⟩,⟨Z1955,(R (R Z7432 u77 77) u123 123),Z1955,Z1955⟩,(R u117 Z3133 117),Z5305⟩,⟨⟨Z1188,(R Z6822 u105 105),Z1188,Z1188⟩,⟨(R (R Z2236 u105 105) u123 123),Z7611,(R (R Z2236 u105 105) u123 123),(R (R Z2236 u105 105) u123 123)⟩,Z3660,Z5744⟩⟩,⟨⟨⟨Z335,(R Z6102 u74 74),Z335,Z335⟩,⟨(R u32 Z1522 32),(R Z7143 u123 123),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2478 112),(R Z7822 u105 105),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z4947⟩,⟨⟨Z737,Z6402,Z737,Z737⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R Z7313 u75 75) u105 105),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,Z2822,Z5183⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R Z6639 u105 105),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1997,(R Z7478 u77 77),Z1997,Z1997⟩,Z3235,Z5427⟩,⟨⟨(R u96 Z1229 96),(R Z6876 u123 123),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2279 112),(R Z7658 u123 123),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3830,Z5813⟩⟩,⟨⟨⟨Z471,(R Z6186 u74 74),Z471,Z471⟩,⟨(R u32 Z1575 32),Z7169,(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R (R (R Z2651 u50 50) u51 51) u180 180),Z5053⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6468 u105 105),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1846,(R Z7358 u75 75),Z1846,Z1846⟩,(R u57 (R u49 Z2904 49) 57),Z5224⟩,⟨⟨Z1121,(R Z6684 u123 123),Z1121,Z1121⟩,⟨(R u48 Z2048 48),(R Z7532 u105 105),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3335,Z5526⟩,⟨⟨Z1321,(R Z6994 u105 105),Z1321,Z1321⟩,⟨(R (R Z2344 u77 77) u105 105),Z7733,(R (R Z2344 u77 77) u105 105),(R (R Z2344 u77 77) u105 105)⟩,Z3879,Z5856⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z6001 u105 105),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R (R Z1411 u75 75) u123 123),(R Z7056 u75 75),(R (R Z1411 u75 75) u123 123),(R (R Z1411 u75 75) u123 123)⟩,⟨(R u112 Z2390 112),Z7772,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z4808⟩,⟨⟨(R (R Z612 u74 74) u75 75),(R Z6290 u75 75),(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨(R u96 Z1644 96),(R (R Z7225 u74 74) u123 123),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2734,Z5091⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z6572,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1924,(R Z7394 u75 75),Z1924,Z1924⟩,Z3052,Z5267⟩,⟨⟨Z1159,(R Z6792 u77 77),Z1159,Z1159⟩,⟨(R u122 Z2179 122),Z7568,(R u122 Z2179 122),(R u122 Z2179 122)⟩,Z3566,Z5706⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z6054,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1466,Z7110,Z1466,Z1466⟩,⟨(R u48 Z2458 48),(R (R Z7801 u105 105) u123 123),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z4910⟩,⟨⟨Z678,Z6350,Z678,Z678⟩,⟨(R (R (R Z1734 u2 2) u33 33) u162 162),(R (R Z7273 u74 74) u105 105),(R (R (R Z1734 u2 2) u33 33) u162 162),(R (R (R Z1734 u2 2) u33 33) u162 162)⟩,Z2780,Z5143⟩,⟨⟨Z1025,Z6612,Z1025,Z1025⟩,⟨Z1970,(R (R Z7451 u77 77) u123 123),Z1970,Z1970⟩,Z3158,Z5357⟩,⟨⟨Z1196,(R Z6841 u105 105),Z1196,Z1196⟩,⟨(R (R Z2240 u75 75) u123 123),(R (R Z7616 u105 105) u123 123),(R (R Z2240 u75 75) u123 123),(R (R Z2240 u75 75) u123 123)⟩,Z3680,Z5760⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z6118,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1532 32),(R Z7150 u123 123),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2482 112),(R (R Z7828 u105 105) u123 123),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z4973⟩,⟨⟨Z741,(R Z6422 u105 105),Z741,Z741⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R Z7325 u75 75) u105 105),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,(R u117 Z2829 117),Z5189⟩,⟨⟨(R u117 Z1077 117),(R Z6649 u105 105),(R u117 Z1077 117),(R u117 Z1077 117)⟩,⟨Z2015,(R (R Z7488 u77 77) u123 123),Z2015,Z2015⟩,(R Z3262 u123 123),Z5463⟩,⟨⟨(R u96 Z1238 96),(R Z6883 u123 123),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2286 112),Z7666,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3859,Z5823⟩⟩,⟨⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),(R (R Z6206 u74 74) u105 105),(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1580 32),(R (R Z7187 u74 74) u75 75),(R u32 Z1580 32),(R u32 Z1580 32)⟩,Z2674,Z5059⟩,⟨⟨Z883,Z6478,Z883,Z883⟩,⟨Z1854,(R Z7366 u75 75),Z1854,Z1854⟩,(R u122 Z2984 122),Z5231⟩,⟨⟨Z1128,(R Z6696 u123 123),Z1128,Z1128⟩,⟨(R u112 Z2064 112),(R Z7539 u105 105),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3394,Z5564⟩,⟨⟨(R u89 Z1335 89),(R Z7014 u123 123),(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u48 Z2349 48),Z7743,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3883,Z5861⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,Z5871,Z161,Z161⟩,⟨(R u122 Z1348 122),(R (R Z7020 u105 105) u123 123),(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R u48 Z2361 48),(R Z7749 u105 105),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z4757⟩,⟨⟨Z522,(R Z6240 u75 75),Z522,Z522⟩,⟨(R u96 Z1601 96),(R (R Z7198 u74 74) u77 77),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u117 (R u113 Z2708 113) 117),Z5065⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z6538,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1869,(R (R Z7377 u75 75) u105 105),Z1869,Z1869⟩,(R u122 (R (R Z2994 u114 114) u121 121) 122),Z5255⟩,⟨⟨Z1139,(R Z6724 u105 105),Z1139,Z1139⟩,⟨(R u112 Z2074 112),(R Z7547 u105 105),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3434,Z5652⟩⟩,⟨⟨⟨Z263,Z6012,Z263,Z263⟩,⟨(R u32 Z1430 32),(R Z7067 u75 75),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2407 48),(R Z7781 u105 105),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z4848⟩,⟨⟨Z621,(R Z6314 u77 77),Z621,Z621⟩,⟨(R u96 Z1650 96),(R Z7237 u74 74),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R (R (R Z2756 u50 50) u53 53) u182 182),Z5101⟩,⟨⟨Z993,Z6586,Z993,Z993⟩,⟨Z1931,(R Z7410 u77 77),Z1931,Z1931⟩,Z3105,Z5287⟩,⟨⟨Z1166,Z6810,Z1166,Z1166⟩,⟨Z2199,(R Z7590 u105 105),Z2199,Z2199⟩,Z3615,Z5730⟩⟩,⟨⟨⟨Z309,(R Z6075 u105 105),Z309,Z309⟩,⟨(R Z1489 u25 25),Z7129,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u48 Z2471 48),(R Z7810 u123 123),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z4923⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z6378,(R (R Z719 u74 74) u77 77),(R (R Z719 u74 74) u77 77)⟩,⟨(R (R Z1760 u66 66) u97 97),(R (R Z7288 u74 74) u123 123),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,Z2797,Z5152⟩,⟨⟨Z1036,Z6626,Z1036,Z1036⟩,⟨Z1977,(R (R Z7466 u77 77) u123 123),Z1977,Z1977⟩,(R Z3184 u58 58),Z5387⟩,⟨⟨(R u32 Z1206 32),(R Z6861 u123 123),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2259 48),(R Z7632 u123 123),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3760,Z5784⟩⟩,⟨⟨⟨Z365,Z6138,Z365,Z365⟩,⟨(R u96 Z1556 96),(R (R Z7156 u105 105) u123 123),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2628,(R Z7838 u123 123),Z2628,Z2628⟩,Z5007⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z6448,(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨Z1821,(R Z7337 u75 75),Z1821,Z1821⟩,Z2865,Z5202⟩,⟨⟨Z1101,Z6658,Z1101,Z1101⟩,⟨Z2025,(R Z7505 u105 105),Z2025,Z2025⟩,(R u48 (R u32 Z3284 32) 48),Z5480⟩,⟨⟨(R u96 Z1247 96),Z6950,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2310,(R Z7672 u105 105),Z2310,Z2310⟩,Z3864,Z5831⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z5907,(R (R (R Z165 u2 2) u3 3) u132 132),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨Z1370,Z7033,Z1370,Z1370⟩,⟨(R u112 Z2375 112),(R Z7757 u123 123),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z4769⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),(R (R Z6266 u75 75) u105 105),(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1606 96),(R (R Z7208 u74 74) u105 105),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u117 (R u113 Z2718 113) 117),Z5069⟩,⟨⟨Z936,Z6552,Z936,Z936⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R Z7382 u75 75) u105 105),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,(R u57 Z3000 57),Z5260⟩,⟨⟨Z1144,(R Z6741 u105 105),Z1144,Z1144⟩,⟨Z2136,Z7553,Z2136,Z2136⟩,Z3452,Z5692⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z6026,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1444 96),(R Z7088 u105 105),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2429 112),Z7790,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z4875⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),(R (R Z6324 u77 77) u105 105),(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨(R u96 Z1654 96),(R (R Z7263 u74 74) u123 123),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u117 Z2763 117),Z5116⟩,⟨⟨Z1016,Z6598,Z1016,Z1016⟩,⟨Z1943,(R (R Z7421 u77 77) u123 123),Z1943,Z1943⟩,Z3115,Z5302⟩,⟨⟨Z1185,Z6817,Z1185,Z1185⟩,⟨Z2205,(R Z7603 u123 123),Z2205,Z2205⟩,Z3619,Z5741⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),Z6086,(R (R (R Z322 u3 3) u5 5) u135 135),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨(R Z1516 u77 77),Z7136,(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨(R u112 Z2475 112),(R Z7818 u105 105),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z4936⟩,⟨⟨Z724,(R Z6396 u123 123),Z724,Z724⟩,⟨Z1765,(R (R (R Z7305 u75 75) u77 77) u123 123),Z1765,Z1765⟩,(R (R (R Z2813 u51 51) u53 53) u183 183),Z5164⟩,⟨⟨Z1041,(R Z6634 u105 105),Z1041,Z1041⟩,⟨Z1991,(R (R (R Z7472 u77 77) u105 105) u123 123),Z1991,Z1991⟩,Z3228,Z5417⟩,⟨⟨(R u32 Z1218 32),(R (R Z6867 u105 105) u123 123),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2273 112),(R Z7650 u123 123),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3764,Z5788⟩⟩,⟨⟨⟨Z380,(R Z6162 u123 123),Z380,Z380⟩,⟨Z1570,(R Z7165 u123 123),Z1570,Z1570⟩,⟨Z2648,Z7845,Z2648,Z2648⟩,Z5046⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6465 u105 105),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1834,(R Z7354 u75 75),Z1834,Z1834⟩,Z2890,Z5217⟩,⟨⟨Z1114,Z6670,Z1114,Z1114⟩,⟨(R u48 Z2044 48),Z7527,(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u112 (R u96 Z3310 96) 112),Z5505⟩,⟨⟨(R u89 (R u73 Z1292 73) 89),(R Z6969 u123 123),(R u89 (R u73 Z1292 73) 89),(R u89 (R u73 Z1292 73) 89)⟩,⟨Z2315,(R Z7683 u123 123),Z2315,Z2315⟩,Z3876,Z5849⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5958,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R Z1383 u25 25),(R Z7044 u74 74),(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨(R u112 Z2386 112),(R Z7768 u123 123),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z4783⟩,⟨⟨Z588,(R Z6278 u75 75),Z588,Z588⟩,⟨(R u32 Z1638 32),(R Z7219 u74 74),(R u32 Z1638 32),(R u32 Z1638 32)⟩,(R u117 (R u113 Z2725 113) 117),Z5077⟩,⟨⟨Z967,Z6566,Z967,Z967⟩,⟨(R u117 Z1905 117),(R (R Z7390 u75 75) u123 123),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u57 Z3011 57),Z5264⟩,⟨⟨Z1148,(R (R Z6757 u74 74) u105 105),Z1148,Z1148⟩,⟨(R Z2159 u58 58),(R Z7562 u123 123),(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3510,Z5697⟩⟩,⟨⟨⟨Z293,(R Z6040 u75 75),Z293,Z293⟩,⟨(R u96 Z1451 96),(R Z7100 u105 105),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2435 112),(R Z7797 u105 105),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z4901⟩,⟨⟨Z671,(R (R Z6342 u77 77) u123 123),Z671,Z671⟩,⟨(R u96 Z1658 96),(R (R Z7270 u74 74) u123 123),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2774,Z5138⟩,⟨⟨Z1021,Z6606,Z1021,Z1021⟩,⟨Z1957,(R Z7444 u77 77),Z1957,Z1957⟩,(R u117 Z3140 117),Z5306⟩,⟨⟨Z1190,(R Z6827 u123 123),Z1190,Z1190⟩,⟨(R (R Z2237 u75 75) u105 105),(R Z7612 u105 105),(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,Z3672,Z5745⟩⟩,⟨⟨⟨Z336,(R Z6106 u75 75),Z336,Z336⟩,⟨(R u32 Z1523 32),(R Z7145 u105 105),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2479 112),(R Z7823 u105 105),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z4948⟩,⟨⟨Z738,Z6404,Z738,Z738⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R Z7318 u75 75) u123 123),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,Z2823,Z5184⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R Z6640 u105 105),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z2002,(R (R Z7481 u77 77) u123 123),Z2002,Z2002⟩,(R Z3258 u123 123),Z5430⟩,⟨⟨(R u96 Z1232 96),Z6877,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2280 112),(R Z7660 u105 105),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3831,Z5814⟩⟩,⟨⟨⟨Z472,(R Z6194 u74 74),Z472,Z472⟩,⟨(R u32 Z1576 32),(R Z7172 u123 123),(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2671,Z5056⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6470,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1847,(R (R Z7360 u75 75) u123 123),Z1847,Z1847⟩,(R u57 (R u49 Z2907 49) 57),Z5227⟩,⟨⟨Z1122,Z6686,Z1122,Z1122⟩,⟨(R u48 Z2050 48),Z7534,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3337,Z5531⟩,⟨⟨Z1324,(R Z7002 u105 105),Z1324,Z1324⟩,⟨(R Z2345 u77 77),(R Z7734 u105 105),(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3880,Z5857⟩⟩⟩,⟨⟨⟨⟨(R Z193 u66 66),(R Z6002 u105 105),(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u32 Z1414 32),(R Z7058 u75 75),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2402 48),(R Z7774 u123 123),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z4812⟩,⟨⟨(R (R Z613 u74 74) u75 75),(R Z6296 u77 77),(R (R Z613 u74 74) u75 75),(R (R Z613 u74 74) u75 75)⟩,⟨(R u96 Z1645 96),(R Z7226 u74 74),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2748,Z5093⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R Z6574 u105 105),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1925,(R (R Z7397 u75 75) u123 123),Z1925,Z1925⟩,(R Z3074 u58 58),Z5272⟩,⟨⟨Z1160,Z6798,Z1160,Z1160⟩,⟨(R (R Z2184 u74 74) u105 105),Z7569,(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,Z3578,Z5707⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z6062,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1474,(R Z7111 u105 105),Z1474,Z1474⟩,⟨(R u48 Z2461 48),(R Z7802 u105 105),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z4912⟩,⟨⟨Z679,Z6368,Z679,Z679⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R Z7274 u74 74) u105 105),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,(R Z2786 u114 114),Z5144⟩,⟨⟨Z1028,Z6614,Z1028,Z1028⟩,⟨Z1971,(R Z7452 u77 77),Z1971,Z1971⟩,(R Z3179 u58 58),Z5362⟩,⟨⟨Z1197,Z6848,Z1197,Z1197⟩,⟨(R (R (R Z2241 u75 75) u105 105) u123 123),(R Z7617 u105 105),(R (R (R Z2241 u75 75) u105 105) u123 123),(R (R (R Z2241 u75 75) u105 105) u123 123)⟩,Z3708,Z5764⟩⟩,⟨⟨⟨(R Z350 u69 69),Z6120,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u32 Z1533 32),Z7151,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2483 112),(R Z7829 u105 105),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z4996⟩,⟨⟨Z742,Z6426,Z742,Z742⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z7330 u75 75) u123 123),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,(R Z2838 u115 115),Z5191⟩,⟨⟨(R (R Z1089 u69 69) u81 81),(R Z6650 u105 105),(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z2016,Z7493,Z2016,Z2016⟩,Z3264,Z5470⟩,⟨⟨(R u96 Z1241 96),(R Z6884 u74 74),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2295,(R Z7667 u105 105),Z2295,Z2295⟩,Z3860,Z5825⟩⟩,⟨⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),(R (R Z6208 u74 74) u105 105),(R (R (R Z481 u2 2) u9 9) u138 138),(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1581 32),(R (R Z7189 u74 74) u77 77),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R (R Z2675 u114 114) u115 115),Z5060⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R Z6485 u123 123),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1856,(R (R Z7368 u75 75) u123 123),Z1856,Z1856⟩,(R u122 Z2985 122),Z5236⟩,⟨⟨Z1129,Z6698,Z1129,Z1129⟩,⟨(R u112 Z2065 112),Z7542,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3395,Z5584⟩,⟨⟨(R u122 (R u89 Z1337 89) 122),Z7015,(R u122 (R u89 Z1337 89) 122),(R u122 (R u89 Z1337 89) 122)⟩,⟨(R u48 Z2350 48),Z7744,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3885,Z5862⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19800 ok19800)
