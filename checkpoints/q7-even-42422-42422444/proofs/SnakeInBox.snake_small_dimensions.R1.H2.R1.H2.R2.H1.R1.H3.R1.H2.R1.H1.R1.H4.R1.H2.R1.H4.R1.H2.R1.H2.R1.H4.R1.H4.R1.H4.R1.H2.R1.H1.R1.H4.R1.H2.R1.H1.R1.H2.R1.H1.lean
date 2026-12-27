import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s41509 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3457357) (lf 8560235087493820203028) (lf 1138821)) (node (lf 97318121824393) (lf 7527109338470707314718) (lf 97318121824393) (lf 97318121824393)) (node (lf 57729259987013) (lf 9150566957436944203852) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 141300398506052) (lf 1908841) (lf 1908841))) (node (node (lf 5301854223) (lf 981891931620196380) (lf 82471560331286) (lf 5301854223)) (node (lf 97318524477583) (lf 9371873823335123632168) (lf 97318524477583) (lf 97318524477583)) (node (lf 61028197523471) (lf 765700456466169864) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507192058063) (lf 7305586267904576503816) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 118209782210711) (lf 8043699229632225706000) (lf 8781713118765142343716) (lf 118209782210711)) (node (lf 8120639543) (lf 7600896323561772761134) (lf 8120639543) (lf 8120639543)) (node (lf 122609976533143) (lf 1044923633766301710) (lf 122609976533143) (lf 122609976533143)) (node (lf 136904835801273) (lf 909809593067159564) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 86441664369572614550798350) (lf 9371720694350722990108) (lf 8707809066472044118084) (lf 86441664369572614550798350)) (node (lf 516153) (lf 9372080996614564446262) (lf 516153) (lf 516153)) (node (lf 16980353181) (lf 141297579900954) (lf 16980353181) (lf 16980353181)) (node (lf 3227925) (lf 8707601871202370748430) (lf 3227925) (lf 3227925)))) (node (node (node (lf 581647) (lf 3473761) (lf 7453223278585886048278) (lf 581647)) (node (lf 163830319906859) (lf 8855364983772758523934) (lf 163830319906859) (lf 163830319906859)) (node (lf 1044953874296258756) (lf 9298140911126400680014) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 136904835670185) (lf 1157554860163170378) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 9346855575561) (lf 7895891089861657165840) (lf 891797396534116378) (lf 9346855575561)) (node (lf 7583703087) (lf 7600842279266732589100) (lf 7583703087) (lf 7583703087)) (node (lf 1071978770998018190) (lf 141296371974152) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 9372022478413690945710) (lf 7748371176069194350600) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1269787) (lf 6198817661073102192664) (lf 8707745999584586399782) (lf 1269787)) (node (lf 34638576050203) (lf 7896134300734210031662) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564384969) (lf 891801246838079508) (lf 14564384969) (lf 14564384969)) (node (lf 14020102025499227422780) (lf 882796790993436684) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1319071) (lf 9150422815860589019164) (lf 909835984567877702) (lf 1319071)) (node (lf 1515697) (lf 8043735281518988918842) (lf 1515697) (lf 1515697)) (node (lf 17114587351) (lf 90170759004196) (lf 17114587351) (lf 17114587351)) (node (lf 3408159) (lf 891790799464349710) (lf 3408159) (lf 3408159)))) (node (node (node (lf 110512261111941) (lf 3408241) (lf 7453250300183650320406) (lf 110512261111941)) (node (lf 59926403964965) (lf 6862972514117985091624) (lf 59926403964965) (lf 59926403964965)) (node (lf 129207314800843) (lf 9371927891819419615318) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727060930605) (lf 127554154348648) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 96767761850504) (lf 8855148803294062952464) (lf 7231871364596804927524) (lf 96767761850504)) (node (lf 12550856885) (lf 8043681230626878980140) (lf 12550856885) (lf 12550856885)) (node (lf 46734814781461) (lf 141300398063628) (lf 46734814781461) (lf 46734814781461)) (node (lf 1007735) (lf 765686711362863112) (lf 1007735) (lf 1007735))) (node (node (lf 837756402579759242) (lf 8043699234030272217112) (lf 1062940779444273190) (lf 837756402579759242)) (node (lf 8389107765) (lf 9372062977818008420398) (lf 8389107765) (lf 8389107765)) (node (lf 104576584825608357357895706) (lf 945844442500841494) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153061708313116862) (lf 945864778902454284) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 125905424130181) (lf 9150566931048665137180) (lf 1071967769908330570) (lf 125905424130181)) (node (lf 178126521434181) (lf 8043699260418551283784) (lf 178126521434181) (lf 178126521434181)) (node (lf 2105567) (lf 1157555957258895398) (lf 2105567) (lf 2105567)) (node (lf 3326251) (lf 78073513820174) (lf 3326251) (lf 3326251)))) (node (node (node (lf 909820593553129611) (lf 3244411) (lf 891795197510860822) (lf 909820593553129611)) (node (lf 1062946280693907620) (lf 9297996775047603634216) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 100344827939109294114897932) (lf 10805583884) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 130307497500845) (lf 74774978068488) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 117110136283269) (lf 7895990169053459496976) (lf 882795694837497892) (lf 117110136283269)) (node (lf 1482901) (lf 9371900847131911159852) (lf 1482901) (lf 1482901)) (node (lf 1761367) (lf 725164211931660302) (lf 1761367) (lf 1761367)) (node (lf 8121147447) (lf 8707809033486695284744) (lf 8121147447) (lf 8121147447))) (node (node (lf 121508719730843) (lf 7822131141761518780444) (lf 909820591136653354) (lf 121508719730843)) (node (lf 4228341791) (lf 9150503894947532996662) (lf 4228341791) (lf 4228341791)) (node (lf 8389369947) (lf 765700457674129434) (lf 8389369947) (lf 8389369947)) (node (lf 3449251) (lf 130850071887884) (lf 3449251) (lf 3449251))) (node (node (lf 127005875364007) (lf 8043555122140730982430) (lf 127005875364007) (lf 127005875364007)) (node (lf 47834058006599) (lf 9150566955237920948296) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908965) (lf 1157555957527330858) (lf 1908965) (lf 1908965)) (node (lf 3195205) (lf 8781397857995132813332) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 11074084997) (lf 3424597) (lf 1062930883839623188) (lf 11074084997)) (node (lf 128104984289445) (lf 8043618172535514284062) (lf 128104984289445) (lf 128104984289445)) (node (lf 99135754527527676485877828) (lf 9298239989218691383372) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66527500509225) (lf 1157540566243360838) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 113810124972175) (lf 981891933633462330) (lf 738675009471676442) (lf 113810124972175)) (node (lf 131403384971431) (lf 9371909852132142661672) (lf 131403384971431) (lf 131403384971431)) (node (lf 131405532717255) (lf 1157533965012746248) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203773485263) (lf 675614719083724808) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 117659959279767) (lf 8043708236831480463376) (lf 1071946879455838244) (lf 117659959279767)) (node (lf 8120639529) (lf 9150422825756193669166) (lf 8120639529) (lf 8120639529)) (node (lf 972895731106496662) (lf 1071945231530573838) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 69827377979451) (lf 82471559544844) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 105014031999119) (lf 8855220867485170778140) (lf 8781695121958818873412) (lf 105014031999119)) (node (lf 466993) (lf 8855337977568157040698) (lf 466993) (lf 466993)) (node (lf 6376087583) (lf 1157516374705487908) (lf 6376087583) (lf 6376087583)) (node (lf 3424537) (lf 747675611656667150) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1122313) (lf 3211625) (lf 8781388851895389683734) (lf 1122313)) (node (lf 96218878664843) (lf 8043744273325080887326) (lf 96218878664843) (lf 96218878664843)) (node (lf 1663051) (lf 9372026966613175435342) (lf 1663051) (lf 1663051)) (node (lf 9150634525732254580904) (lf 111061479931978) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 44531361898505) (lf 6862891436130552741904) (lf 8781596019677272358938) (lf 44531361898505)) (node (lf 7583703081) (lf 9297942734051098345516) (lf 7583703081) (lf 7583703081)) (node (lf 7583965261) (lf 141297176444940) (lf 7583965261) (lf 7583965261)) (node (lf 62129856913457) (lf 738665113867026440) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 50031738740763) (lf 8043492068447412797464) (lf 8560181054193896308774) (lf 50031738740763)) (node (lf 12685107371) (lf 9298086850338686091310) (lf 12685107371) (lf 12685107371)) (node (lf 16711885013) (lf 1157554856539291668) (lf 16711885013) (lf 16711885013)) (node (lf 16980484285) (lf 1071947978161569804) (lf 16980484285) (lf 16980484285))) (node (node (lf 1351717) (lf 9150485866255372320796) (lf 1044943973120802886) (lf 1351717)) (node (lf 2105521) (lf 9298122885732774887482) (lf 2105521) (lf 2105521)) (node (lf 778333) (lf 882796797234806822) (lf 778333) (lf 778333)) (node (lf 3227941) (lf 8560235084195285319694) (lf 3227941) (lf 3227941)))) (node (node (node (lf 110512261243017) (lf 3506545) (lf 765694407944257558) (lf 110512261243017)) (node (lf 90673421238059478307651620) (lf 8855220874082240544808) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8043708269824413548682) (lf 9372062999808240975958) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1639378441600868396) (lf 129753177604204) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 46732801155093) (lf 9150341744470226436112) (lf 8707610890496253411364) (lf 46732801155093)) (node (lf 1523894) (lf 9371846803936382615596) (lf 1523894) (lf 1523894)) (node (lf 119311307530437) (lf 141300800765964) (lf 119311307530437) (lf 119311307530437)) (node (lf 16980582581) (lf 8707745983091911983112) (lf 16980582581) (lf 16980582581))) (node (node (lf 981886983952621706) (lf 9371909843336049639448) (lf 91267653353510) (lf 981886983952621706)) (node (lf 12685107381) (lf 8855355988668131672116) (lf 12685107381) (lf 12685107381)) (node (lf 121510733373595) (lf 1062938032812687382) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056889) (lf 108859839004684) (lf 1056889) (lf 1056889))) (node (node (lf 810742502202318980) (lf 9372062967922403770396) (lf 1044950570190569554) (lf 810742502202318980)) (node (lf 112713432342661) (lf 9371864833728054919240) (lf 112713432342661) (lf 112713432342661)) (node (lf 1810593) (lf 91268123148326) (lf 1810593) (lf 1810593)) (node (lf 3359023) (lf 675621315885056020) (lf 3359023) (lf 3359023)))) (node (node (node (lf 42334217805837) (lf 3441021) (lf 909809596020375574) (lf 42334217805837)) (node (lf 1433647) (lf 7896107275837910876200) (lf 1433647) (lf 1433647)) (node (lf 1062970472097464516) (lf 10805583994) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8855504637150434525356) (lf 6272532570977943535624) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 954862087519248516) (lf 7379517363785671557136) (lf 8707755005684329529380) (lf 954862087519248516)) (node (lf 12148056213) (lf 9298140892434703007788) (lf 12148056213) (lf 12148056213)) (node (lf 65426781003847) (lf 747686058359308302) (lf 65426781003847) (lf 65426781003847)) (node (lf 8523800663) (lf 8707908112678497615880) (lf 8523800663) (lf 8523800663))) (node (node (lf 990895282853224602) (lf 9150296715071022415900) (lf 8707908131370195288106) (lf 990895282853224602)) (node (lf 4228243487) (lf 9371900852629469298742) (lf 4228243487) (lf 4228243487)) (node (lf 8389369933) (lf 891801247240732698) (lf 8389369933) (lf 8389369933)) (node (lf 3383707) (lf 6051207674188580175886) (lf 3383707) (lf 3383707))) (node (node (lf 126456052433063) (lf 7379481342685233922078) (lf 126456052433063) (lf 126456052433063)) (node (lf 118211393167559) (lf 9298239987019668127816) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906676933) (lf 141298653675562) (lf 15906676933) (lf 15906676933)) (node (lf 3211591) (lf 7305676346494193844244) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 13221798021) (lf 3391835) (lf 7231817313704694988822) (lf 13221798021)) (node (lf 8560118009301034123428) (lf 9371783745845017919518) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 119310502125765) (lf 9372081008709192351820) (lf 119310502125765) (lf 119310502125765)) (node (lf 136904835915977) (lf 1071965573770756166) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 113811198697611) (lf 981897981551394894) (lf 8560054946807259938842) (lf 113811198697611)) (node (lf 131404458746023) (lf 9371927866530652176424) (lf 131404458746023) (lf 131404458746023)) (node (lf 131405532717199) (lf 1044923633363648520) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203773452463) (lf 7305604282303086018568) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 84628054252200188107210760) (lf 9372026932528314974224) (lf 8560054953404329705510) (lf 84628054252200188107210760)) (node (lf 12416639129) (lf 7896107279136445759534) (lf 12416639129) (lf 12416639129)) (node (lf 5973401625) (lf 88520216494094) (lf 5973401625) (lf 5973401625)) (node (lf 8523833435) (lf 747687700647411724) (lf 8523833435) (lf 8523833435))) (node (node (lf 8191210140627843104918) (lf 7379517370382741323804) (lf 1071964471373447236) (lf 8191210140627843104918)) (node (lf 1564857) (lf 8855355991966666555450) (lf 1564857) (lf 1564857)) (node (lf 6375989279) (lf 1157536165915082788) (lf 6375989279) (lf 6375989279)) (node (lf 3162395) (lf 765690009897746446) (lf 3162395) (lf 3162395)))) (node (node (node (lf 40133852274697) (lf 3309933) (lf 7231871356900223533078) (lf 40133852274697)) (node (lf 102816082649227) (lf 9371927861033094037534) (lf 102816082649227) (lf 102816082649227)) (node (lf 181425459003467) (lf 9298239993616737894484) (lf 181425459003467) (lf 181425459003467)) (node (lf 15906726091) (lf 1157555960211685458) (lf 15906726091) (lf 15906726091))) (node (node (lf 82209907356971112272592904) (lf 6198817656675055681552) (lf 1044919783864991770) (lf 82209907356971112272592904)) (node (lf 11879702673) (lf 7527109346167288709164) (lf 11879702673) (lf 11879702673)) (node (lf 7583965201) (lf 141297579147276) (lf 7583965201) (lf 7583965201)) (node (lf 132507192107241) (lf 7453232278088559411208) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1270064576834289691) (lf 6862963498122637312024) (lf 891803993872318502) (lf 1270064576834289691)) (node (lf 12550758555) (lf 9150548926545760272430) (lf 12550758555) (lf 12550758555)) (node (lf 9150562459341049888920) (lf 747686058896179222) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 69827243728991) (lf 909820588183601164) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 160531650773029) (lf 8855355975473992138780) (lf 1071965570885075014) (lf 160531650773029)) (node (lf 1630403) (lf 9298140900131284402234) (lf 1630403) (lf 1630403)) (node (lf 761937) (lf 909818394999078950) (lf 761937) (lf 761937)) (node (lf 3424553) (lf 945833995261329422) (lf 3424553) (lf 3424553)))) (node (node (node (lf 900812294652502148) (lf 3408249) (lf 8560172038198548529174) (lf 900812294652502148)) (node (lf 130304007577771) (lf 7896026211044618059816) (lf 130304007577771) (lf 130304007577771)) (node (lf 1679437) (lf 9372026973210245202010) (lf 1679437) (lf 1679437)) (node (lf 139104127639757) (lf 141303217078382) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 99516339658901) (lf 7527046280379342618640) (lf 7305676355290286866468) (lf 99516339658901)) (node (lf 12416622757) (lf 9150503889449974857772) (lf 12416622757) (lf 12416622757)) (node (lf 14295916741) (lf 141303082745868) (lf 14295916741) (lf 14295916741)) (node (lf 138555109966036) (lf 7748524298456525225992) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 51129237069845) (lf 6198817663272125448220) (lf 882798993372381226) (lf 51129237069845)) (node (lf 12685058221) (lf 9372026952319524274228) (lf 12685058221) (lf 12685058221)) (node (lf 999920078253867210) (lf 88520753332246) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 2105593) (lf 1062964968028782604) (lf 2105593) (lf 2105593))) (node (node (lf 1026919682631049348) (lf 7895963155152276619294) (lf 1071972167954841682) (lf 1026919682631049348)) (node (lf 125907840311429) (lf 9298086864632337252424) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892581) (lf 891806195512819754) (lf 1892581) (lf 1892581)) (node (lf 3375425) (lf 7305649324896429572116) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1171471) (lf 3359103) (lf 945838393307840534) (lf 1171471)) (node (lf 25841409253391) (lf 9298059825442386935848) (lf 25841409253391) (lf 25841409253391)) (node (lf 129757137707204) (lf 725162012505718792) (lf 129757137707204) (lf 129757137707204)) (node (lf 1957999) (lf 639585922064695304) (lf 1957999) (lf 1957999))) (node (node (lf 47830836387863) (lf 7600896307069098344464) (lf 7748542328248197529636) (lf 47830836387863)) (node (lf 12416639127) (lf 9372026947921477763116) (lf 12416639127) (lf 12416639127)) (node (lf 65427317907479) (lf 882794047180668942) (lf 65427317907479) (lf 65427317907479)) (node (lf 13872528070710259417176) (lf 945833992576417804) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 34636696870935) (lf 7527028272577902870556) (lf 1062942978467528746) (lf 34636696870935)) (node (lf 12819325103) (lf 9298122883533751631926) (lf 12819325103) (lf 12819325103)) (node (lf 14832853197) (lf 1157540563290570778) (lf 14832853197) (lf 14832853197)) (node (lf 3293453) (lf 675618017618608142) (lf 3293453) (lf 3293453))) (node (node (lf 57727112241161) (lf 8855220868584682405918) (lf 57727112241161) (lf 57727112241161)) (node (lf 8486466157489772093634) (lf 9372081006510169096264) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15369543845) (lf 1157536168062566468) (lf 15369543845) (lf 15369543845)) (node (lf 3457353) (lf 8560172037099036901396) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 319497) (lf 3342687) (lf 6125057705276382412822) (lf 319497)) (node (lf 8560118009301034107016) (lf 7600977379558972555294) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 119310502125705) (lf 9298122896727891165262) (lf 119310502125705) (lf 119310502125705)) (node (lf 128108474212521) (lf 108862456676422) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 927837190414786698) (lf 1135039060579942512) (lf 7748515301152875118618) (lf 927837190414786698)) (node (lf 8781505959783715651726) (lf 9372062974519473537064) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 131406606491791) (lf 1157555955245629448) (lf 131406606491791) (lf 131406606491791)) (node (lf 9372026984762366017710) (lf 6272631650169745866760) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 6789122479188201341064) (lf 5829873772398985314328) (lf 765703204305715238) (lf 6789122479188201341064)) (node (lf 16711622837) (lf 7600977388355065577518) (lf 16711622837) (lf 16711622837)) (node (lf 8120901705) (lf 738678859507204116) (lf 8120901705) (lf 8120901705)) (node (lf 13946306041455445753914) (lf 1062939679260966924) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 270367) (lf 7527109337371195686940) (lf 8560199086184591867974) (lf 270367)) (node (lf 1548473) (lf 8043708259921224646714) (lf 1548473) (lf 1548473)) (node (lf 14967070927) (lf 1157554857613033508) (lf 14967070927) (lf 14967070927)) (node (lf 3391773) (lf 882783600209592334) (lf 3391773) (lf 3391773)))) (node (node (node (lf 92918464454789) (lf 3285391) (lf 747680009434742806) (lf 92918464454789)) (node (lf 1053944578930204810) (lf 9372062969021915398174) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 113813212455051) (lf 9372081013107238862932) (lf 113813212455051) (lf 113813212455051)) (node (lf 15772246187) (lf 141301338030162) (lf 15772246187) (lf 15772246187))) (node (node (lf 97316511015049) (lf 7526983229984559317008) (lf 1071941381629263898) (lf 97316511015049)) (node (lf 16174686381) (lf 8855274919476792344620) (lf 16174686381) (lf 16174686381)) (node (lf 117661972979906) (lf 141298384551948) (lf 117661972979906) (lf 117661972979906)) (node (lf 1153054011731837160) (lf 747672312853348360) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 120409073885339) (lf 7379517368183718068248) (lf 945847189400862758) (lf 120409073885339)) (node (lf 4094124061) (lf 9150666020136072118318) (lf 4094124061) (lf 4094124061)) (node (lf 50033349713947) (lf 882794047717539862) (lf 50033349713947) (lf 50033349713947)) (node (lf 115457138711704186097745982) (lf 945863679390810124) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 95119098552453) (lf 8043735265026314502172) (lf 945866980341727306) (lf 95119098552453)) (node (lf 46734412161093) (lf 9372026955618059157562) (lf 46734412161093) (lf 46734412161093)) (node (lf 1056849) (lf 1044926383820439590) (lf 1056849) (lf 1056849)) (node (lf 3195179) (lf 1062927585304739854) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13624270987) (lf 3506553) (lf 7453376400973216923670) (lf 13624270987)) (node (lf 130304007577765) (lf 7379535391378320605224) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928551710733) (lf 9298276037806919712880) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104396091597) (lf 747672307484426248) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 117110136316053) (lf 9371720687753653223440) (lf 765702104525652004) (lf 117110136316053)) (node (lf 12685058197) (lf 8043708252224643252268) (lf 12685058197) (lf 12685058197)) (node (lf 119311307415701) (lf 10805526540) (lf 119311307415701) (lf 119311307415701)) (node (lf 138553767657652) (lf 7748542312855034740744) (lf 138553767657652) (lf 138553767657652))) (node (node (lf 85837127663781805736280084) (lf 6862900449926877265948) (lf 891806192627138602) (lf 85837127663781805736280084)) (node (lf 16980091053) (lf 8855337975369133785142) (lf 16980091053) (lf 16980091053)) (node (lf 990912328639266970) (lf 738678859909857306) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3252619) (lf 1062977062656868364) (lf 3252619) (lf 3252619))) (node (node (lf 1324087980348211239) (lf 6420241643651337650206) (lf 127551537070184) (lf 1324087980348211239)) (node (lf 8412634141899923931268) (lf 9150548940839411433544) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892547) (lf 1157540564364312618) (lf 1892547) (lf 1892547)) (node (lf 3506497) (lf 6272640663966070390804) (lf 3506497) (lf 3506497)))) (node (node (node (lf 25840603766799) (lf 3473791) (lf 1062931983351250966) (lf 25840603766799)) (node (lf 61026049777679) (lf 9371864816135868874792) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028197556295) (lf 738678858701897736) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826438094895) (lf 666607519828967432) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 47832447049751) (lf 8043681215233716191248) (lf 8781596025174830497828) (lf 47832447049751)) (node (lf 105015642742935) (lf 7600878309163263246382) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441649815) (lf 909815644944941070) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872528070709319761976) (lf 747680004065902604) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 52231030431771) (lf 7527046286976412385308) (lf 8707755023276515573828) (lf 52231030431771)) (node (lf 12819292319) (lf 9298239977124063477814) (lf 12819292319) (lf 12819292319)) (node (lf 16980353237) (lf 1157554856941944858) (lf 16980353237) (lf 16980353237)) (node (lf 3440913) (lf 7231862345302922264590) (lf 3440913) (lf 3440913))) (node (node (lf 97318121824421) (lf 8043591150937750011934) (lf 97318121824421) (lf 97318121824421)) (node (lf 1035945575865442498) (lf 8855392030659290234956) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040911047) (lf 1157554859760517188) (lf 16040911047) (lf 16040911047)) (node (lf 3244363) (lf 7748524305053594992660) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 1597579) (lf 3490125) (lf 945837293527777300) (lf 1597579)) (node (lf 128104984289447) (lf 7600896314765679738910) (lf 128104984289447) (lf 128104984289447)) (node (lf 40136939708425) (lf 9298140910026889052236) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642313) (lf 909835987185123398) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 43433863667727) (lf 878304192522305566) (lf 7453223280784909303834) (lf 43433863667727)) (node (lf 131403519221927) (lf 8855401018067335692328) (lf 131403519221927) (lf 131403519221927)) (node (lf 61029271330831) (lf 882794046778015752) (lf 61029271330831) (lf 61029271330831)) (node (lf 140203907735759) (lf 7748308125674411048968) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 100066162573463) (lf 9298077826646756917264) (lf 1062939679932645412) (lf 100066162573463)) (node (lf 3825639449) (lf 7896044228741662457902) (lf 3825639449) (lf 3825639449)) (node (lf 999917878962176198) (lf 1157552657113350158) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1153058409375531192) (lf 945838390622994444) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 86441664369572614550765582) (lf 7527055294175667142684) (lf 945863681806843972) (lf 86441664369572614550765582)) (node (lf 516145) (lf 7527172404258653405242) (lf 516145) (lf 516145)) (node (lf 6376087639) (lf 88521021800474) (lf 6376087639) (lf 6376087639)) (node (lf 3277077) (lf 738668412133474318) (lf 3277077) (lf 3277077)))) (node (node (node (lf 319511) (lf 3490145) (lf 7748371183765775745046) (lf 319511)) (node (lf 163831125213227) (lf 9298086841542593069086) (lf 163831125213227) (lf 163831125213227)) (node (lf 972888033719779464) (lf 9371927887421373104206) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 9150666052579048063176) (lf 1157555959674814538) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 26939175854093) (lf 9371630615761105649680) (lf 891797396802551834) (lf 26939175854093)) (node (lf 3288702993) (lf 8043564137036567134252) (lf 3288702993) (lf 3288702993)) (node (lf 5436465225) (lf 88520215609356) (lf 5436465225) (lf 5436465225)) (node (lf 1974385) (lf 8560027915313891016712) (lf 1974385) (lf 1974385))) (node (node (lf 32437673631771) (lf 6862900447727854010392) (lf 8781532975879558823974) (lf 32437673631771)) (node (lf 67624193450011) (lf 8043708253324154880046) (lf 67624193450011) (lf 67624193450011)) (node (lf 16711885015) (lf 1157533965818052628) (lf 16711885015) (lf 16711885015)) (node (lf 114852675792889672121417788) (lf 891803990382395404) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1319069) (lf 9297996768450533867548) (lf 945864781318471750) (lf 1319069)) (node (lf 1515681) (lf 8043744288718243676218) (lf 1515681) (lf 1515681)) (node (lf 14967038111) (lf 141298251022372) (lf 14967038111) (lf 14967038111)) (node (lf 3473695) (lf 891790799732785166) (lf 3473695) (lf 3473695)))) (node (node (node (lf 92919001391241) (lf 3441009) (lf 7748398205363540017174) (lf 92919001391241)) (node (lf 59926403964941) (lf 7379481348182792060968) (lf 59926403964941) (lf 59926403964941)) (node (lf 120410416439435) (lf 9150666042126304673878) (lf 120410416439435) (lf 120410416439435)) (node (lf 62129722466349) (lf 141302814425192) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1220629) (lf 9297870661063897497616) (lf 7305658340891777351716) (lf 1220629)) (node (lf 12483739828) (lf 8855337969871575646252) (lf 12483739828) (lf 12483739828)) (node (lf 48933972254741) (lf 108862456250380) (lf 48933972254741) (lf 48933972254741)) (node (lf 974931) (lf 765686711631298568) (lf 974931) (lf 974931))) (node (node (lf 981871590655615114) (lf 9371864807339775852568) (lf 1062940779712708646) (lf 981871590655615114)) (node (lf 4094009373) (lf 9372080992216517935150) (lf 4094009373) (lf 4094009373)) (node (lf 104576584816600607743361050) (lf 1157540563022135318) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2105473) (lf 1062958370958917644) (lf 2105473) (lf 2105473))) (node (node (lf 99517413499013) (lf 9298140883638609985564) (lf 1071967770176766026) (lf 99517413499013)) (node (lf 178126521466949) (lf 8855355999663247949896) (lf 178126521466949) (lf 178126521466949)) (node (lf 1826977) (lf 91270270599206) (lf 1826977) (lf 1826977)) (node (lf 3391789) (lf 6051207677487115059220) (lf 3391789) (lf 3391789)))) (node (node (node (lf 24740957921293) (lf 3375485) (lf 891795197779296278) (lf 24740957921293)) (node (lf 1062952877965025450) (lf 9371783751342576058408) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 121509793849541) (lf 141300800765985) (lf 121509793849541) (lf 121509793849541)) (node (lf 139104127393965) (lf 5534662808028219293704) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 810733705035423876) (lf 8043564121643404345360) (lf 882795695105933348) (lf 810733705035423876)) (node (lf 12416622757) (lf 8043744281021662281772) (lf 12416622757) (lf 12416622757)) (node (lf 48934106587159) (lf 1157509776159227918) (lf 48934106587159) (lf 48934106587159)) (node (lf 69827109511255) (lf 8781596009781667708936) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 846764701413228692) (lf 7895918118056491204636) (lf 909820591405088810) (lf 846764701413228692)) (node (lf 8523341883) (lf 9371864823832450269238) (lf 8523341883) (lf 8523341883)) (node (lf 6241869853) (lf 1157518573057687578) (lf 6241869853) (lf 6241869853)) (node (lf 3482023) (lf 8188248076) (lf 3482023) (lf 3482023))) (node (node (lf 100067236446375) (lf 8855211861385427648542) (lf 100067236446375) (lf 100067236446375)) (node (lf 5302198343) (lf 9298140907827865796680) (lf 5302198343) (lf 5302198343)) (node (lf 15638241477) (lf 93469293854762) (lf 15638241477) (lf 15638241477)) (node (lf 3227973) (lf 747678909923115028) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 13221568645) (lf 3473749) (lf 1062930884108058644) (lf 13221568645)) (node (lf 128105521160357) (lf 8855274911780210950174) (lf 128105521160357) (lf 128105521160357)) (node (lf 99135164195684672269221896) (lf 9372026965513663807564) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1621361844068098088) (lf 1044943976006484038) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 113811198713999) (lf 981894683016511560) (lf 7305658335394219212826) (lf 113811198713999)) (node (lf 105015105904783) (lf 8855419032465845207080) (lf 105015105904783) (lf 105015105904783)) (node (lf 113813078204559) (lf 909815644542287880) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203773485231) (lf 6125012661583527231496) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1253401) (lf 9371873810140984098832) (lf 90168141725732) (lf 1253401)) (node (lf 8120639513) (lf 9297996778346138517550) (lf 8120639513) (lf 8120639513)) (node (lf 999917878962077846) (lf 1157555955648282638) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 8389615707) (lf 891797393312530444) (lf 8389615707) (lf 8389615707))) (node (node (lf 122606218043535) (lf 9371729701549977747484) (lf 1044942873877610564) (lf 122606218043535)) (node (lf 1056825) (lf 9150485882748046737466) (lf 1056825) (lf 1056825)) (node (lf 8523604055) (lf 1157518573728776228) (lf 8523604055) (lf 8523604055)) (node (lf 3473689) (lf 7305676343195658960910) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1677860873) (lf 3178861) (lf 738672810179985430) (lf 1677860873)) (node (lf 102815948431499) (lf 8855419026968287068190) (lf 102815948431499) (lf 102815948431499)) (node (lf 50033081294923) (lf 9298276019115222040654) (lf 50033081294923) (lf 50033081294923)) (node (lf 9150666052579047833768) (lf 141300801159242) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 26939175837705) (lf 7600761199080276983824) (lf 945840592062660634) (lf 26939175837705)) (node (lf 7583703057) (lf 9371729710346070769708) (lf 7583703057) (lf 7583703057)) (node (lf 5436448785) (lf 88520752545804) (lf 5436448785) (lf 5436448785)) (node (lf 111225898279995991998988336) (lf 6272640657369000624136) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1270046982769180699) (lf 6715371531134182948888) (lf 8707755006783841157158) (lf 1270046982769180699)) (node (lf 12685107355) (lf 9371873826633658515502) (lf 12685107355) (lf 12685107355)) (node (lf 14564368537) (lf 88520619147284) (lf 14564368537) (lf 14564368537)) (node (lf 16980353213) (lf 91267384262668) (lf 16980353213) (lf 16980353213))) (node (node (lf 29140078370853) (lf 9371846795140289593372) (lf 1044943973389238342) (lf 29140078370853)) (node (lf 2105505) (lf 9371909862027747311674) (lf 2105505) (lf 2105505)) (node (lf 778329) (lf 1157532867514368038) (lf 778329) (lf 778329)) (node (lf 3309861) (lf 8707809036785230168078) (lf 3309861) (lf 3309861)))) (node (node (node (lf 756688309946753156) (lf 3539313) (lf 765694408212693014) (lf 756688309946753156)) (node (lf 90673421238059478307651596) (lf 9150368779262130241576) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8634004080183119200394) (lf 9372081014206750490710) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1639371844329504812) (lf 141303082860652) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 46732801187861) (lf 9371702673355143708688) (lf 8781397866791225835556) (lf 46732801187861)) (node (lf 1482805) (lf 7600977387255553949740) (lf 1482805) (lf 1482805)) (node (lf 14564368595) (lf 141301337702412) (lf 14564368595) (lf 14564368595)) (node (lf 16711852213) (lf 882780301674709000) (lf 16711852213) (lf 16711852213))) (node (node (lf 1286173) (lf 9372026936926361485336) (lf 7305793452179133595690) (lf 1286173)) (node (lf 12685107373) (lf 9371864822732938641460) (lf 12685107373) (lf 12685107373)) (node (lf 122610245066955) (lf 1157554856673509398) (lf 122610245066955) (lf 122610245066955)) (node (lf 1056881) (lf 111058593857548) (lf 1056881) (lf 1056881))) (node (node (lf 1026919682631073957) (lf 9372080982320913285148) (lf 1044950570459005010) (lf 1026919682631073957)) (node (lf 117111478853765) (lf 7896134315027861192776) (lf 117111478853765) (lf 117111478853765)) (node (lf 2105561) (lf 141298385240102) (lf 2105561) (lf 2105561)) (node (lf 3424565) (lf 675621316153491476) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1206988891270283277) (lf 3473789) (lf 909809596288811030) (lf 1206988891270283277)) (node (lf 26941189349415) (lf 8043681228427855724584) (lf 26941189349415) (lf 26941189349415)) (node (lf 120960038027460) (lf 141296371073032) (lf 120960038027460) (lf 120960038027460)) (node (lf 9298240007368015970476) (lf 7305550239107557474312) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1237015) (lf 9150404794865009737744) (lf 8781541981979301953572) (lf 1237015)) (node (lf 1499191) (lf 9371927868729675431980) (lf 1499191) (lf 1499191)) (node (lf 47834326425623) (lf 1157516373229092878) (lf 47834326425623) (lf 47834326425623)) (node (lf 8523800631) (lf 1044909888260341768) (lf 8523800631) (lf 8523800631))) (node (node (lf 990895282853224596) (lf 9297870667660967264284) (lf 1044928579958013994) (lf 990895282853224596)) (node (lf 8523341871) (lf 8043744286519220420662) (lf 8523341871) (lf 8523341871)) (node (lf 6241755165) (lf 1157533966220705818) (lf 6241755165) (lf 6241755165)) (node (lf 3178765) (lf 6124994650483552600078) (lf 3178765) (lf 3178765))) (node (node (lf 1384489) (lf 7600842271570151194654) (lf 1384489) (lf 1384489)) (node (lf 127007486189767) (lf 9372026963314640552008) (lf 127007486189767) (lf 127007486189767)) (node (lf 15906676901) (lf 891820489163980868) (lf 15906676901) (lf 15906676901)) (node (lf 3375433) (lf 7453250299084138692628) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 882795696851320965) (lf 3162463) (lf 7305604289999667413014) (lf 882795696851320965)) (node (lf 8560081976655523119240) (lf 7600959365160463040542) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128106595147973) (lf 8043744299713359953998) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835915945) (lf 1157555959406379078) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 113811198828687) (lf 981902379597906006) (lf 8781415875692177211418) (lf 113811198828687)) (node (lf 131403384938639) (lf 9298239969427482083368) (lf 131403384938639) (lf 131403384938639)) (node (lf 131406606491847) (lf 1157552656710696968) (lf 131406606491847) (lf 131406606491847)) (node (lf 131407143362735) (lf 693629117324804104) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 84628054252200188107194376) (lf 9298275985030361579536) (lf 8707628905994274553894) (lf 84628054252200188107194376)) (node (lf 16711622839) (lf 8855337970971087274030) (lf 16711622839) (lf 16711622839)) (node (lf 5973385289) (lf 141296774627342) (lf 5973385289) (lf 5973385289)) (node (lf 8523833403) (lf 882795691481792524) (lf 8523833403) (lf 8523833403))) (node (node (lf 8191210140627843104910) (lf 8043600157037493141532) (lf 1071964471641882692) (lf 8191210140627843104910)) (node (lf 1564849) (lf 9298077849736501100602) (lf 1564849) (lf 1564849)) (node (lf 8523603999) (lf 1157540563961659428) (lf 8523603999) (lf 8523603999)) (node (lf 3277083) (lf 765690010166181902) (lf 3277083) (lf 3277083)))) (node (node (node (lf 40134926016521) (lf 3342701) (lf 7305658333195195957270) (lf 40134926016521)) (node (lf 129205167055019) (lf 9150666011339979096094) (lf 129205167055019) (lf 129205167055019)) (node (lf 181425459019851) (lf 9372026969911710318676) (lf 181425459019851) (lf 181425459019851)) (node (lf 15906726059) (lf 115459526410322) (lf 15906726059) (lf 15906726059))) (node (node (lf 82209907429036952849072140) (lf 6346391609265000529936) (lf 1044919784133427226) (lf 82209907429036952849072140)) (node (lf 16174686383) (lf 7600896322462261133356) (lf 16174686383) (lf 16174686383)) (node (lf 1728595) (lf 90170758299660) (lf 1728595) (lf 1728595)) (node (lf 132507192107185) (lf 7748380183268449107976) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 102815008792731) (lf 7527046284777389129752) (lf 909818392113397798) (lf 102815008792731)) (node (lf 855787295844155546) (lf 9371909855430677545006) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1794139) (lf 1157516373765963798) (lf 1794139) (lf 1794139)) (node (lf 69827243663455) (lf 93466407550988) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 160532187643941) (lf 9371864809538799108124) (lf 1071965571153510470) (lf 160532187643941)) (node (lf 1663171) (lf 9371927876426256826426) (lf 1663171) (lf 1663171)) (node (lf 729169) (lf 1157536166049300518) (lf 729169) (lf 729169)) (node (lf 3457321) (lf 8707908115977032499214) (lf 3457321) (lf 3457321)))) (node (node (node (lf 900812294652559497) (lf 3424633) (lf 8707745990788493377558) (lf 900812294652559497)) (node (lf 103915460059301) (lf 8855256902879259574312) (lf 103915460059301) (lf 103915460059301)) (node (lf 59928820162635) (lf 9298276025712291807322) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104127639725) (lf 10805526646) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 117108525703317) (lf 7600833256674315042832) (lf 7453250307880231714852) (lf 117108525703317)) (node (lf 12416622741) (lf 9298077842039919706156) (lf 12416622741) (lf 12416622741)) (node (lf 117112149942421) (lf 130852689133580) (lf 117112149942421) (lf 117112149942421)) (node (lf 138555109966004) (lf 8707754990291166740488) (lf 138555109966004) (lf 138555109966004))) (node (node (lf 33537051025421) (lf 6346391615862070296604) (lf 882798993640816682) (lf 33537051025421)) (node (lf 12685058205) (lf 9372080995515052818484) (lf 12685058205) (lf 12685058205)) (node (lf 8191345281055680184474) (lf 141297311465494) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105585) (lf 1071972167417741324) (lf 2105585) (lf 2105585))) (node (node (lf 1368103) (lf 8043537107742221467678) (lf 1071972168223277138) (lf 1368103)) (node (lf 125908377182341) (lf 9371873840927309676616) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925349) (lf 1157533967294447658) (lf 1925349) (lf 1925349)) (node (lf 3408193) (lf 7748371182666264117268) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2080514063) (lf 3383707) (lf 8707908120375079010326) (lf 2080514063)) (node (lf 61026049810471) (lf 9371846801737359360040) (lf 61026049810471) (lf 61026049810471)) (node (lf 1695823) (lf 1157507576733286408) (lf 1695823) (lf 1695823)) (node (lf 69826572574799) (lf 6124985639985762959368) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 3691192343) (lf 8043618164838932889616) (lf 909817292601770020) (lf 3691192343)) (node (lf 12819292327) (lf 9298276000423524368428) (lf 12819292327) (lf 12819292327)) (node (lf 65426780905495) (lf 1157532865903755278) (lf 65426780905495) (lf 65426780905495)) (node (lf 13872528070710259417144) (lf 78073244532748) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 52228882915351) (lf 8043537106642709839900) (lf 1062942978735964202) (lf 52228882915351)) (node (lf 12819325087) (lf 9371909859828724056118) (lf 12819325087) (lf 12819325087)) (node (lf 16980353243) (lf 1044923634571608090) (lf 16980353243) (lf 16980353243)) (node (lf 3326221) (lf 693632415859687438) (lf 3326221) (lf 3326221))) (node (node (lf 57727112224777) (lf 9297942726354516951070) (lf 57727112224777) (lf 57727112224777)) (node (lf 963883583378350274) (lf 8043708269816829296716) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 16040927463) (lf 1044942876494856260) (lf 16040927463) (lf 16040927463)) (node (lf 3490121) (lf 8707745989688981749780) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 581641) (lf 3375457) (lf 6272631657866327261206) (lf 581641)) (node (lf 1400875) (lf 8043699237328807100446) (lf 1400875) (lf 1400875)) (node (lf 128106595147913) (lf 9371909873022863589454) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803273) (lf 141300532723782) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 927837191354318991) (lf 1144046259834699888) (lf 882790197279359002) (lf 927837191354318991)) (node (lf 8781505959783715618958) (lf 9372080988917983051816) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1071978770998051014) (lf 88519813808136) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8855513644349823500462) (lf 7231862342004387381256) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7969822190145161576596) (lf 6862891440528599253016) (lf 7305793449980110340134) (lf 7969822190145161576596)) (node (lf 12416524441) (lf 8855355985369596788782) (lf 12416524441) (lf 12416524441)) (node (lf 5973286937) (lf 1157515274120101908) (lf 5973286937) (lf 5973286937)) (node (lf 2072701) (lf 90167872618508) (lf 2072701) (lf 2072701))) (node (node (lf 270365) (lf 7822257242551085383708) (lf 8707773038774536716358) (lf 270365)) (node (lf 1548465) (lf 8855364999165921312826) (lf 1548465) (lf 1548465)) (node (lf 17114587355) (lf 1071946882073083940) (lf 17114587355) (lf 17114587355)) (node (lf 3440925) (lf 882783600478027790) (lf 3440925) (lf 3440925)))) (node (node (node (lf 110510650499205) (lf 3309935) (lf 747680009703178262) (lf 110510650499205)) (node (lf 1053944579064422538) (lf 9372080983420424912926) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 129207314784459) (lf 8855419057754612645974) (lf 129207314784459) (lf 129207314784459)) (node (lf 1071986469458493610) (lf 1157554862176436328) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 87970662170760) (lf 7600770206279531741200) (lf 1071941381897699354) (lf 87970662170760)) (node (lf 11879653521) (lf 9297996777246626889772) (lf 11879653521) (lf 11879653521)) (node (lf 119860996235458) (lf 93469293232140) (lf 119860996235458) (lf 119860996235458)) (node (lf 1153054011731837104) (lf 747672313121783816) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 120407194820747) (lf 9371765728147973521432) (lf 8707908129171172032550) (lf 120407194820747)) (node (lf 8389107771) (lf 9298239972726016966702) (lf 8389107771) (lf 8389107771)) (node (lf 67626072694811) (lf 891801246972297238) (lf 67626072694811) (lf 67626072694811)) (node (lf 140754603065566) (lf 107760058925068) (lf 140754603065566) (lf 140754603065566))) (node (node (lf 125905692598437) (lf 9371900838335818137628) (lf 945866980610162762) (lf 125905692598437)) (node (lf 1459212463857270853) (lf 9298276008120105762874) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 106390194915959185433296928) (lf 1157552658723962918) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3244331) (lf 1062927585573175310) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11476885643) (lf 3539321) (lf 8560181045397803286550) (lf 11476885643)) (node (lf 130304812884133) (lf 8043618178033072422952) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928820162629) (lf 9372063014101892137072) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104396091565) (lf 891787497707765768) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 99516339626117) (lf 7379481334988652527632) (lf 765702104794087460) (lf 99516339626117)) (node (lf 1548469) (lf 8855364991469339918380) (lf 1548469) (lf 1548469)) (node (lf 14832804037) (lf 17247977484) (lf 14832804037) (lf 14832804037)) (node (lf 1135043460841767092) (lf 909801899438981128) (lf 1135043460841767092) (lf 1135043460841767092))) (node (node (lf 85837127663781805736280076) (lf 7379409283991684235292) (lf 891806192895574058) (lf 85837127663781805736280076)) (node (lf 16980091037) (lf 9150485880549023481910) (lf 16980091037) (lf 16980091037)) (node (lf 999919527894007962) (lf 1157515274522755098) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3318163) (lf 129750291808268) (lf 3318163) (lf 3318163))) (node (node (lf 100617059377319) (lf 6862963501421172195358) (lf 1071986461874438252) (lf 100617059377319)) (node (lf 8412670170696942895236) (lf 9298122893429356281928) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925315) (lf 1157552658992398378) (lf 1925315) (lf 1925315)) (node (lf 3522881) (lf 7231871355800711905300) (lf 3522881) (lf 3522881)))) (node (node (node (lf 43432789811215) (lf 3506559) (lf 1062931983619686422) (lf 43432789811215)) (node (lf 91277957943850287122137102) (lf 7896134297435675148328) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 43435743043599) (lf 1157515273314795528) (lf 43435743043599) (lf 43435743043599)) (node (lf 1648386740367253582) (lf 6051207670890045292552) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 100615985504407) (lf 9150485859658302554128) (lf 945846089620799524) (lf 100615985504407)) (node (lf 855785096552431766) (lf 7896026214343152943150) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 122609976631495) (lf 1157536164438687758) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712016089) (lf 765694402843820044) (lf 16712016089) (lf 16712016089))) (node (node (lf 86440483642843358226989070) (lf 8043555121041219354652) (lf 891820486278299716) (lf 86440483642843358226989070)) (node (lf 17114325175) (lf 9372026953419035902006) (lf 17114325175) (lf 17114325175)) (node (lf 14832803997) (lf 1071945232335880218) (lf 14832803997) (lf 14832803997)) (node (lf 3457297) (lf 7305649321597894688782) (lf 3457297) (lf 3457297))) (node (node (lf 101716168335525) (lf 7896026205547059920926) (lf 101716168335525) (lf 101716168335525)) (node (lf 1646665) (lf 8855401037858544992332) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 1157555959272161348) (lf 16040911015) (lf 16040911015)) (node (lf 3260747) (lf 891794097999233044) (lf 3260747) (lf 3260747)))))) (node (node (node (node (node (lf 13020250244) (lf 3359055) (lf 945837293796212756) (lf 13020250244)) (node (lf 101716168335497) (lf 7822257243650597011486) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259986953) (lf 9371927886321861476428) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642281) (lf 1157536168196784198) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 96216999387275) (lf 981891931754414110) (lf 7748371185964799000602) (lf 96216999387275)) (node (lf 105015105904807) (lf 9150548923247225389096) (lf 105015105904807) (lf 105015105904807)) (node (lf 100949364644900102929432590) (lf 1157532865501102088) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203907735727) (lf 8781325793804024987656) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117658348617879) (lf 9371864802941729341456) (lf 1062939680201080868) (lf 117658348617879)) (node (lf 8120639541) (lf 8043618181331607306286) (lf 8120639541) (lf 8120639541)) (node (lf 8191327264458147414166) (lf 1062938032275816462) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8523849851) (lf 1062931982679457804) (lf 8523849851) (lf 8523849851))) (node (node (lf 87421577519247) (lf 7600842270470639566876) (lf 945863682075279428) (lf 87421577519247)) (node (lf 499769) (lf 7896107285733515526202) (lf 499769) (lf 499769)) (node (lf 6376087631) (lf 141297579933722) (lf 6376087631) (lf 6376087631)) (node (lf 3375385) (lf 738668412401909774) (lf 3375385) (lf 3375385)))) (node (node (node (lf 581655) (lf 3514795) (lf 8560027923010472411158) (lf 581655)) (node (lf 163831125229611) (lf 9371873817837565493278) (lf 163831125229611) (lf 163831125229611)) (node (lf 1044953874296258696) (lf 9150666037728258162766) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 9150666052579048063144) (lf 111061479899210) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 44531361898509) (lf 5829873768000938803216) (lf 909811795043631130) (lf 44531361898509)) (node (lf 7583703085) (lf 8855220876281263800364) (lf 7583703085) (lf 7583703085)) (node (lf 7583965263) (lf 141296773742604) (lf 7583965263) (lf 7583965263)) (node (lf 62129856946281) (lf 8781388844198808289288) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 50029859676187) (lf 7526983234382605828120) (lf 882796794349125670) (lf 50029859676187)) (node (lf 67623924883483) (lf 8855364992568851546158) (lf 67623924883483) (lf 67623924883483)) (node (lf 14564384921) (lf 1157540562887917588) (lf 14564384921) (lf 14564384921)) (node (lf 14020102025498287898684) (lf 1044926379994693644) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 1319065) (lf 9371783744745506291740) (lf 945864781586907206) (lf 1319065)) (node (lf 2105529) (lf 8855401027962940342330) (lf 2105529) (lf 2105529)) (node (lf 17114587343) (lf 765703206922960934) (lf 17114587343) (lf 17114587343)) (node (lf 3178789) (lf 909805197973864462) (lf 3178789) (lf 3178789)))) (node (node (node (lf 110511187435657) (lf 3457393) (lf 8707628897198181531670) (lf 110511187435657)) (node (lf 33538124849165) (lf 7600842277067709333544) (lf 33538124849165) (lf 33538124849165)) (node (lf 129206509461643) (lf 9298239994716249522262) (lf 129206509461643) (lf 129206509461643)) (node (lf 68726792233005) (lf 1157555961956515948) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 29139004497941) (lf 6346436645261274316816) (lf 7748380198661611896868) (lf 29139004497941)) (node (lf 1491124) (lf 9150485875051465343020) (lf 1491124) (lf 1491124)) (node (lf 12544200349672429731860) (lf 141300532297740) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1007699) (lf 7305793433487435923464) (lf 1007699) (lf 1007699))) (node (node (lf 981886983952629915) (lf 7896134288639582126104) (lf 1071947978699030566) (lf 981886983952629915)) (node (lf 8389107757) (lf 9371765743541136310324) (lf 8389107757) (lf 8389107757)) (node (lf 121510733439179) (lf 1044923634303172630) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056895) (lf 1071965570347876364) (lf 1056895) (lf 1056895))) (node (node (lf 125906229502117) (lf 9371927859933582409756) (lf 111058862653514) (lf 125906229502117)) (node (lf 117111747322053) (lf 9150503904843137646664) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810649) (lf 141298385207334) (lf 1810649) (lf 1810649)) (node (lf 3457325) (lf 6124994653782087483412) (lf 3457325) (lf 3457325)))) (node (node (node (lf 42333143965709) (lf 3391869) (lf 8560199059796312801302) (lf 42333143965709)) (node (lf 1062952877763674276) (lf 7527172394363048755240) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130305886871749) (lf 141302814277665) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298240007368016167116) (lf 6051171642093026263048) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 954848893111279748) (lf 8855220860888101011472) (lf 7453376408669798318116) (lf 954848893111279748)) (node (lf 103915996881045) (lf 9150548925446248644652) (lf 103915996881045) (lf 103915996881045)) (node (lf 65427317907539) (lf 738678859104550926) (lf 65427317907539) (lf 65427317907539)) (node (lf 69827109511223) (lf 945830696458010632) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 990879889489084564) (lf 8043492070646436053020) (lf 945849388155682858) (lf 990879889489084564)) (node (lf 4228309039) (lf 7896134305132256542774) (lf 4228309039) (lf 4228309039)) (node (lf 8389369941) (lf 882794047985975322) (lf 8389369941) (lf 8389369941)) (node (lf 3514795) (lf 666610818095415310) (lf 3514795) (lf 3514795))) (node (node (lf 126455515512999) (lf 9371720695450234617886) (lf 126455515512999) (lf 126455515512999)) (node (lf 5839069255) (lf 9371927884122838220872) (lf 5839069255) (lf 5839069255)) (node (lf 15638241445) (lf 141298653642794) (lf 15638241445) (lf 15638241445)) (node (lf 3293509) (lf 747678910191550484) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 11074183301) (lf 3539285) (lf 81372048703508) (lf 11074183301)) (node (lf 128104447385737) (lf 9150422816960100646942) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135754527527676485877768) (lf 9298276018015710412876) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1621357445551554600) (lf 1157552660871446598) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 96217938911371) (lf 1144026468625399884) (lf 747682208457998362) (lf 96217938911371)) (node (lf 131403384971407) (lf 9150566937645734903848) (lf 131403384971407) (lf 131403384971407)) (node (lf 131406606491851) (lf 1157536164036034568) (lf 131406606491851) (lf 131406606491851)) (node (lf 131407411798191) (lf 6272586614173472079880) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 13745439023113) (lf 9371927853336512643088) (lf 7231889380094826070054) (lf 13745439023113)) (node (lf 12416639157) (lf 9371783754641110941742) (lf 12416639157) (lf 12416639157)) (node (lf 999917328870719638) (lf 88520216461326) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8389615675) (lf 84670314397708) (lf 8389615675) (lf 8389615675))) (node (node (lf 7010483411371519295630) (lf 6862999529118679597084) (lf 1062957272118689860) (lf 7010483411371519295630)) (node (lf 96718788214909369626001440) (lf 7600977394952135344186) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376054815) (lf 891802896977936420) (lf 6376054815) (lf 6376054815)) (node (lf 3490073) (lf 7748398200965493506062) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4899086345) (lf 3195245) (lf 738672810448420886) (lf 4899086345)) (node (lf 129205167038635) (lf 9150566932148176764958) (lf 129205167038635) (lf 129205167038635)) (node (lf 1486237360290627659) (lf 9372062995410194464846) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 9150666052578913616040) (lf 1157552661676752978) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 44531361882121) (lf 8043483056850111528976) (lf 945840592331096090) (lf 44531361882121)) (node (lf 11879702701) (lf 9371765739143089799212) (lf 11879702701) (lf 11879702701)) (node (lf 7583965257) (lf 141297310679052) (lf 7583965257) (lf 7583965257)) (node (lf 111225898279995991730552880) (lf 7231871349203642138632) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1270064574955225115) (lf 7895963151853741735960) (lf 8781541983078813581350) (lf 1270064574955225115)) (node (lf 12819325099) (lf 8043744282121173909550) (lf 12819325099) (lf 12819325099)) (node (lf 16711885001) (lf 725164212468531222) (lf 16711885001) (lf 16711885001)) (node (lf 1153060608667254972) (lf 91267652698124) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 1315079681447624741) (lf 7600977378459460927516) (lf 1062958371630317638) (lf 1315079681447624741)) (node (lf 9445588753034933305504) (lf 8855419042361449857082) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 778321) (lf 891803996489564198) (lf 778321) (lf 778321)) (node (lf 3326245) (lf 8781596013080202592270) (lf 3326245) (lf 3326245)))) (node (node (node (lf 900803498022609028) (lf 3252619) (lf 7453367393773962166294) (lf 900803498022609028)) (node (lf 90673421238059478307602444) (lf 9371729708147047514152) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8634058123378647646346) (lf 9150666044325327929434) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1639378441399271468) (lf 141303217045614) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 1243022086335823893) (lf 6420241635954756255760) (lf 747687706016137252) (lf 1243022086335823893)) (node (lf 1387141674337476628) (lf 8043699245025388494892) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 121510330785989) (lf 127554154201100) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980287669) (lf 882780301943144456) (lf 16980287669) (lf 16980287669))) (node (node (lf 15944730714125) (lf 9372062965723380514840) (lf 7748515309948968140842) (lf 15944730714125)) (node (lf 12685107357) (lf 9371873829932193398836) (lf 12685107357) (lf 12685107357)) (node (lf 122610245066907) (lf 1071945232067444758) (lf 122610245066907) (lf 122610245066907)) (node (lf 2105599) (lf 111058862293004) (lf 2105599) (lf 2105599))) (node (node (lf 1026915284316102788) (lf 6715371534432717832222) (lf 1062964968700084306) (lf 1026915284316102788)) (node (lf 125908377247941) (lf 8855365006862502707272) (lf 125908377247941) (lf 125908377247941)) (node (lf 1777825) (lf 882798996258062378) (lf 1777825) (lf 1777825)) (node (lf 3359035) (lf 6125057704176870785044) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1207006484530069517) (lf 3506557) (lf 8707809041183276679190) (lf 1207006484530069517)) (node (lf 61026184060971) (lf 8855337967672552390696) (lf 61026184060971) (lf 61026184060971)) (node (lf 129756131049668) (lf 725157614459142152) (lf 129756131049668) (lf 129756131049668)) (node (lf 9298226494919463764140) (lf 8781289765007005958152) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 2080579607) (lf 9371765723749927010320) (lf 891802894092255268) (lf 2080579607)) (node (lf 65424633159703) (lf 9150666019036560490540) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426781003799) (lf 765700456868823054) (lf 65426781003799) (lf 65426781003799)) (node (lf 69826975031351) (lf 1044909888528777224) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1302559) (lf 9371657643955939688476) (lf 1044928580226449450) (lf 1302559)) (node (lf 8523341855) (lf 8855401025763917086774) (lf 8523341855) (lf 8523341855)) (node (lf 8389369885) (lf 909815645750247450) (lf 8389369885) (lf 8389369885)) (node (lf 3244301) (lf 7305586271203111387150) (lf 3244301) (lf 3244301))) (node (node (lf 22542605918217) (lf 7895990176750040891422) (lf 22542605918217) (lf 22542605918217)) (node (lf 127008023060679) (lf 9298276015816687157320) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876165) (lf 1157533969039278148) (lf 1876165) (lf 1876165)) (node (lf 3408201) (lf 765693308701065236) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 122889) (lf 3293535) (lf 693636813906198550) (lf 122889)) (node (lf 8560118005452542083208) (lf 8043681222930297585694) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 110514274869385) (lf 8855401038958056620110) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108608430249) (lf 108862456643654) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 783713206245908618) (lf 1144031966183538774) (lf 765696606967513114) (lf 783713206245908618)) (node (lf 7010555477762724118670) (lf 9372026945722454507560) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122609439662223) (lf 1157554855733985288) (lf 122609439662223) (lf 122609439662223)) (node (lf 140203773255855) (lf 693629117593239560) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 84122774184073) (lf 9372062961325334003728) (lf 8781415882289246978086) (lf 84122774184073)) (node (lf 12416622761) (lf 9150485876150976970798) (lf 12416622761) (lf 12416622761)) (node (lf 8120901717) (lf 725162013311025172) (lf 8120901717) (lf 8120901717)) (node (lf 69827243499579) (lf 891802890870751244) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 8191210140627843072142) (lf 9371765730346996776988) (lf 107760327770180) (lf 8191210140627843072142)) (node (lf 1564833) (lf 9371864826031473524794) (lf 1564833) (lf 1564833)) (node (lf 105785658223678075989245982) (lf 1044925284308811812) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3293467) (lf 7748515294555805351950) (lf 3293467) (lf 3293467)))) (node (node (node (lf 40134926082057) (lf 3162479) (lf 8560036930209727168534) (lf 40134926082057)) (node (lf 837765199746654346) (lf 9298239963929923944478) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 120410416455883) (lf 9298276022413756923988) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943819) (lf 141301337997394) (lf 16040943819) (lf 16040943819))) (node (node (lf 82209907429036952849072136) (lf 6862900443329807499280) (lf 1062934182374506522) (lf 82209907429036952849072136)) (node (lf 11879686313) (lf 7896044227642150830124) (lf 11879686313) (lf 11879686313)) (node (lf 6107603027) (lf 141298250317836) (lf 6107603027) (lf 6107603027)) (node (lf 132507192074417) (lf 8560036922513145774088) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 102814874558603) (lf 8043555118842196099096) (lf 909818392381833254) (lf 102814874558603)) (node (lf 4094124085) (lf 8855419035764380090414) (lf 4094124085) (lf 4094124085)) (node (lf 52232909840411) (lf 765700457405693974) (lf 52232909840411) (lf 52232909840411)) (node (lf 69826975227999) (lf 93466675986444) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 160532187676709) (lf 8043708243428550230044) (lf 108859839397958) (lf 160532187676709)) (node (lf 1728707) (lf 9150666026733141884986) (lf 1728707) (lf 1728707)) (node (lf 1056857) (lf 945847192018108454) (lf 1056857) (lf 1056857)) (node (lf 3506473) (lf 1044913186795225102) (lf 3506473) (lf 3506473)))) (node (node (node (lf 10403045515) (lf 3449251) (lf 882787998256103446) (lf 10403045515)) (node (lf 130303739125925) (lf 9150404808059149271080) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928551710789) (lf 9372063002007264231514) (lf 59928551710789) (lf 59928551710789)) (node (lf 130307900154029) (lf 17247977590) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 99516071190661) (lf 8043555114444149587984) (lf 7748398213060121411620) (lf 99516071190661)) (node (lf 1515701) (lf 9371864818334892130348) (lf 1515701) (lf 1515701)) (node (lf 14295916693) (lf 141303216979980) (lf 14295916693) (lf 14295916693)) (node (lf 138555109834932) (lf 891787500929466376) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 51129237069837) (lf 6420178592157042720796) (lf 7453376411968333201450) (lf 51129237069837)) (node (lf 16980091061) (lf 8043618185729653817398) (lf 16980091061) (lf 16980091061)) (node (lf 999920078253867162) (lf 88520753365014) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3187075) (lf 115456640434188) (lf 3187075) (lf 3187075))) (node (node (lf 30239724216359) (lf 8855193846986918133790) (lf 1062977063327989864) (lf 30239724216359)) (node (lf 8412670172896167502018) (lf 8043744296414825070664) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876163) (lf 909820594022334506) (lf 1876163) (lf 1876163)) (node (lf 3440961) (lf 738671710668357652) (lf 3440961) (lf 3440961)))) (node (node (node (lf 3154255887) (lf 3408255) (lf 1044917584841736214) (lf 3154255887)) (node (lf 61027123585067) (lf 8855355982071061905448) (lf 61027123585067) (lf 61027123585067)) (node (lf 44535523139655) (lf 725164211529007112) (lf 44535523139655) (lf 44535523139655)) (node (lf 69826572574767) (lf 7305577260705321746440) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 47832447000599) (lf 7600959357463881646096) (lf 909817292870205476) (lf 47832447000599)) (node (lf 12819292311) (lf 9372062976718496792620) (lf 12819292311) (lf 12819292311)) (node (lf 119311441748167) (lf 891801246435426318) (lf 119311441748167) (lf 119311441748167)) (node (lf 13872528070710259286072) (lf 78073512968204) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 34636696870927) (lf 9371702679952213475356) (lf 93466676609066) (lf 34636696870927)) (node (lf 17114325179) (lf 9371927874227233570870) (lf 17114325179) (lf 17114325179)) (node (lf 14832853149) (lf 1157552657918656538) (lf 14832853149) (lf 14832853149)) (node (lf 3375377) (lf 693632416128122894) (lf 3375377) (lf 3375377))) (node (node (lf 89464347826477860678582280) (lf 9371729702649489375262) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1035941177416278210) (lf 8855365009061525962828) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 15638257863) (lf 1157552660737228868) (lf 15638257863) (lf 15638257863)) (node (lf 3162443) (lf 8781532965983954173972) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 188431) (lf 3408225) (lf 7231862349700968775702) (lf 188431)) (node (lf 32438747504683) (lf 7896134291938117009438) (lf 32438747504683) (lf 32438747504683)) (node (lf 128107668906181) (lf 8855419053356566134862) (lf 128107668906181) (lf 128107668906181)) (node (lf 136905372803241) (lf 1157540566511796298) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 927837191354310794) (lf 1135043458626453624) (lf 882790197547794458) (lf 927837191354310794)) (node (lf 3288719405) (lf 6862972516317008347180) (lf 3288719405) (lf 3288719405)) (node (lf 999912930287337614) (lf 141296371941384) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 9372026984762365821102) (lf 7305649318299359805448) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 7969822190145161576584) (lf 8043483061248158040088) (lf 7453367402570055188518) (lf 7969822190145161576584)) (node (lf 1531963) (lf 9298077843139431333934) (lf 1531963) (lf 1531963)) (node (lf 8120901657) (lf 1157516373631746068) (lf 8120901657) (lf 8120901657)) (node (lf 14020102025499227553884) (lf 90168141053964) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 270361) (lf 8043618171436002656284) (lf 8781560015069509140550) (lf 270361)) (node (lf 1548449) (lf 9298086856935755857978) (lf 1548449) (lf 1548449)) (node (lf 14967070879) (lf 1157555957124677668) (lf 14967070879) (lf 14967070879)) (node (lf 3490077) (lf 7748524301755060109326) (lf 3490077) (lf 3490077)))) (node (node (node (lf 92919001325701) (lf 3342703) (lf 7231889371298733047830) (lf 92919001325701)) (node (lf 1417261) (lf 7379472340983537303592) (lf 1417261) (lf 1417261)) (node (lf 120410282221707) (lf 9150566962934502342742) (lf 120410282221707) (lf 120410282221707)) (node (lf 1941613) (lf 1157555961688080488) (lf 1941613) (lf 1941613))) (node (node (lf 96767761850510) (lf 7895918111459421437968) (lf 84670583586842) (lf 96767761850510)) (node (lf 16174686377) (lf 9371783753541599313964) (lf 16174686377) (lf 16174686377)) (node (lf 119861130453186) (lf 141298653020172) (lf 119861130453186) (lf 119861130453186)) (node (lf 1153054011731804336) (lf 7305676339897124077576) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 120409073901723) (lf 8043618169236979400728) (lf 1044926380934758438) (lf 120409073901723)) (node (lf 4094074925) (lf 9372026949020989390894) (lf 4094074925) (lf 4094074925)) (node (lf 67626072629275) (lf 1157533965952270358) (lf 67626072629275) (lf 67626072629275)) (node (lf 140754602934462) (lf 107760327360524) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 99517145063557) (lf 8043744272225569259548) (lf 8707908148962381332554) (lf 99517145063557)) (node (lf 1459212463857270853) (lf 9372062984415078187066) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1827037) (lf 1157554857747251238) (lf 1827037) (lf 1827037)) (node (lf 3260715) (lf 1071934784559497230) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13624369291) (lf 3187075) (lf 8707754997987748134934) (lf 13624369291)) (node (lf 846773498580123812) (lf 8855274917277769089064) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 59929625468997) (lf 9372081028500401651824) (lf 59929625468997) (lf 59929625468997)) (node (lf 132507057627309) (lf 945830694041518088) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 117108525670533) (lf 7527055287578597376016) (lf 7305793448880598712356) (lf 117108525670533)) (node (lf 12148056213) (lf 9298086849239174463532) (lf 12148056213) (lf 12148056213)) (node (lf 14295802005) (lf 725162012908371982) (lf 14295802005) (lf 14295802005)) (node (lf 8523817079) (lf 909801899707416584) (lf 8523817079) (lf 8523817079))) (node (node (lf 85837127663781805736230924) (lf 7526983236581629083676) (lf 8560199070791429079082) (lf 85837127663781805736230924)) (node (lf 4228341815) (lf 9371846809433940754486) (lf 4228341815) (lf 4228341815)) (node (lf 6241869909) (lf 747686059164614682) (lf 6241869909) (lf 6241869909)) (node (lf 3350935) (lf 129750560243724) (lf 3350935) (lf 3350935))) (node (node (lf 127005338443943) (lf 7527046288075924013086) (lf 129750560325740) (lf 127005338443943)) (node (lf 8412670172895966150788) (lf 9371909869724328706120) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128658297356482) (lf 1157554858015686698) (lf 128658297356482) (lf 128658297356482)) (node (lf 3547567) (lf 7305658332095684329492) (lf 3547567) (lf 3547567)))) (node (node (node (lf 43433863553039) (lf 3539327) (lf 1071939182606008342) (lf 43433863553039)) (node (lf 97318524510375) (lf 8855364989270316662824) (lf 97318524510375) (lf 97318524510375)) (node (lf 61028197556239) (lf 747686057956655112) (lf 61028197556239) (lf 61028197556239)) (node (lf 1648379043718479918) (lf 6124994647185017716744) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 118208171548823) (lf 9371846788543219826704) (lf 945846089889234980) (lf 118208171548823)) (node (lf 3825655861) (lf 8855256906177794457646) (lf 3825655861) (lf 3825655861)) (node (lf 122609976631447) (lf 945844441963970574) (lf 122609976631447) (lf 122609976631447)) (node (lf 16712016057) (lf 882787994900283404) (lf 16712016057) (lf 16712016057))) (node (node (lf 86441664234464075638292494) (lf 8855211860285916020764) (lf 891820486546735172) (lf 86441664234464075638292494)) (node (lf 12819226783) (lf 9298276005921082507318) (lf 12819226783) (lf 12819226783)) (node (lf 16980353229) (lf 1157555956453589018) (lf 16980353229) (lf 16980353229)) (node (lf 3490065) (lf 7748371179367729233934) (lf 3490065) (lf 3490065))) (node (node (lf 92919941079177) (lf 9150404802561591132190) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535120453701) (lf 9298122895628379537484) (lf 44535120453701) (lf 44535120453701)) (node (lf 15503777959) (lf 141300398473284) (lf 15503777959) (lf 15503777959)) (node (lf 3293515) (lf 891794098267668500) (lf 3293515) (lf 3293515)))))) (node (node (node (node (node (lf 10000343173) (lf 3391829) (lf 8707908119275567382548) (lf 10000343173)) (node (lf 128104447402121) (lf 7896044219945569435678) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259970569) (lf 9150666036628746534988) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129453998121) (lf 945864784204152902) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 113809185431691) (lf 1144021519950659638) (lf 738675009203240986) (lf 113809185431691)) (node (lf 96218744414351) (lf 9298122875837170237480) (lf 96218744414351) (lf 96218744414351)) (node (lf 122609439695047) (lf 891801246032773128) (lf 122609439695047) (lf 122609439695047)) (node (lf 132507191861423) (lf 675614718815289352) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 117659959230615) (lf 7896134284241535614992) (lf 1071946879187402788) (lf 117659959230615)) (node (lf 3825541145) (lf 8855274920576303972398) (lf 3825541145) (lf 3825541145)) (node (lf 999917878962176150) (lf 1157554856136638478) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 69827377979483) (lf 82471291109388) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 122606218076303) (lf 8043564128240474112028) (lf 8707908145663846449220) (lf 122606218076303)) (node (lf 499761) (lf 8043681238323460374586) (lf 499761) (lf 499761)) (node (lf 8523604059) (lf 747687708901818404) (lf 8523604059) (lf 8523604059)) (node (lf 3408153) (lf 747675611388231694) (lf 3408153) (lf 3408153)))) (node (node (node (lf 581671) (lf 3539297) (lf 8707601875600417259542) (lf 581671)) (node (lf 102816082665643) (lf 8043735266125826129950) (lf 102816082665643) (lf 102816082665643)) (node (lf 1044953874296242312) (lf 9298239990318203011150) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 8855486620552901755048) (lf 141300801126474) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 26939175854089) (lf 6420169578360718196752) (lf 909811795312066586) (lf 26939175854089)) (node (lf 3288670225) (lf 9150368781461153497132) (lf 3288670225) (lf 3288670225)) (node (lf 5436465169) (lf 88520618311692) (lf 5436465169) (lf 5436465169)) (node (lf 62129856946257) (lf 738665113598590984) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 50031738724379) (lf 7895918115857467949080) (lf 882796794617561126) (lf 50031738724379)) (node (lf 11585104751533025091610) (lf 9150512897748741242926) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14564368585) (lf 1157552657516003348) (lf 14564368585) (lf 14564368585)) (node (lf 16980484317) (lf 1062940778772611084) (lf 16980484317) (lf 16980484317))) (node (node (lf 1319057) (lf 8043681221830785957916) (lf 8707908146763358076998) (lf 1319057)) (node (lf 1450145) (lf 9150548933142830039098) (lf 1450145) (lf 1450145)) (node (lf 14966972575) (lf 1157518573862993958) (lf 14966972575) (lf 14966972575)) (node (lf 3195173) (lf 909805198242299918) (lf 3195173) (lf 3195173)))) (node (node (node (lf 110512261177481) (lf 3482023) (lf 8781415873493153955862) (lf 110512261177481)) (node (lf 59926403915789) (lf 7895990182247599030312) (lf 59926403915789) (lf 59926403915789)) (node (lf 8634058124478226456770) (lf 9372026971011221946454) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1639378441600868428) (lf 141303082827884) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 46731190542357) (lf 7379454313390888255504) (lf 8560036937906308562980) (lf 46731190542357)) (node (lf 1523892) (lf 9298059827641410191404) (lf 1523892) (lf 1523892)) (node (lf 12544200349672429617172) (lf 111061479538700) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 16980582613) (lf 7748515291257270468616) (lf 16980582613) (lf 16980582613))) (node (node (lf 981886983818403978) (lf 9371873814539030609944) (lf 1071947978967466022) (lf 981886983818403978)) (node (lf 8389107741) (lf 8043618184630142189620) (lf 8389107741) (lf 8389107741)) (node (lf 121510733439131) (lf 1157552657650221078) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056893) (lf 108859570569228) (lf 1056893) (lf 1056893))) (node (node (lf 125906229436549) (lf 9372026939125384740892) (lf 8707908153360427843666) (lf 125906229436549)) (node (lf 125907840344261) (lf 9298077857433082495048) (lf 125907840344261) (lf 125907840344261)) (node (lf 2105565) (lf 91270270631974) (lf 2105565) (lf 2105565)) (node (lf 3506477) (lf 8707538824106122330132) (lf 3506477) (lf 3506477)))) (node (node (node (lf 42334217707533) (lf 3416479) (lf 8707773012386257649686) (lf 42334217707533)) (node (lf 1062952877965025444) (lf 7600959370658021179432) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 130306960629963) (lf 141303216980001) (lf 130306960629963) (lf 130306960629963)) (node (lf 9298240007368016167084) (lf 6124958618387998687240) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 954862087519273109) (lf 9371729694952907980816) (lf 7748524313849688014884) (lf 954862087519273109)) (node (lf 12685058213) (lf 8855419034664868462636) (lf 12685058213) (lf 12685058213)) (node (lf 52232641470487) (lf 1157515273717448718) (lf 52232641470487) (lf 52232641470487)) (node (lf 66528440148023) (lf 945830696726446088) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 8117414157133615939732) (lf 8855148809891132719132) (lf 945849388424118314) (lf 8117414157133615939732)) (node (lf 4228309023) (lf 9150512902146787754038) (lf 4228309023) (lf 4228309023)) (node (lf 6241820701) (lf 1157532866709061658) (lf 6241820701) (lf 6241820701)) (node (lf 3547567) (lf 666610818363850766) (lf 3547567) (lf 3547567))) (node (node (lf 126456052383911) (lf 6862972508620426952734) (lf 126456052383911) (lf 126456052383911)) (node (lf 1468220762757857351) (lf 9150666034429723279432) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1941733) (lf 93469293887530) (lf 1941733) (lf 1941733)) (node (lf 3342661) (lf 7231889370199221420052) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 13221666949) (lf 3359067) (lf 6125012669280108625942) (lf 13221666949)) (node (lf 6789194545579406164104) (lf 9297996769550045495326) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 99135754527527676485861384) (lf 9372062994310682837068) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132506789404841) (lf 1157554859894734918) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 113810124955787) (lf 963883583041880142) (lf 747682208726433818) (lf 113810124955787)) (node (lf 105015105872015) (lf 9298140890235679752232) (lf 105015105872015) (lf 105015105872015)) (node (lf 122609439694991) (lf 1157540562082611208) (lf 122609439694991) (lf 122609439694991)) (node (lf 140203773452495) (lf 7231817306008113594376) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 84628054252200188107210772) (lf 9298239956233342550032) (lf 7305676356389798494246) (lf 84628054252200188107210772)) (node (lf 12416639145) (lf 7600959373956556062766) (lf 12416639145) (lf 12416639145)) (node (lf 8120901719) (lf 141296774594574) (lf 8120901719) (lf 8120901719)) (node (lf 68727731871803) (lf 84670582833164) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 8191075032088930599054) (lf 8043591149838238384156) (lf 1062957272387125316) (lf 8191075032088930599054)) (node (lf 1564861) (lf 8043699252721969889338) (lf 1564861) (lf 1564861)) (node (lf 8523604047) (lf 1157533966891794468) (lf 8523604047) (lf 8523604047)) (node (lf 3522841) (lf 8781415869095107444750) (lf 3522841) (lf 3522841)))) (node (node (node (lf 22541666230281) (lf 3244397) (lf 6272640665065582018582) (lf 22541666230281)) (node (lf 129204227498123) (lf 9298140884738121613342) (lf 129204227498123) (lf 129204227498123)) (node (lf 181424653697099) (lf 9372081009808703979598) (lf 181424653697099) (lf 181424653697099)) (node (lf 16040960235) (lf 1157554860700041298) (lf 16040960235) (lf 16040960235))) (node (node (lf 44533509398537) (lf 9371648630159615164432) (lf 8707908122574102265882) (lf 44533509398537)) (node (lf 11879702697) (lf 7379535393577343860780) (lf 11879702697) (lf 11879702697)) (node (lf 5436416017) (lf 88521021014028) (lf 5436416017) (lf 5436416017)) (node (lf 111225898279994892218925104) (lf 7305658325498614562824) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1270064576834273307) (lf 8855193843688383250456) (lf 891803993603883046) (lf 1270064576834273307)) (node (lf 12819325083) (lf 8855401021365870575662) (lf 12819325083) (lf 12819325083)) (node (lf 14564270233) (lf 738678859641421846) (lf 14564270233) (lf 14564270233)) (node (lf 69827243729007) (lf 891806189405683724) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1315079681447624741) (lf 8043699236229295472668) (lf 1062958371898753094) (lf 1315079681447624741)) (node (lf 1614019) (lf 9150566947541339553850) (lf 1614019) (lf 1614019)) (node (lf 761945) (lf 1157533967026012198) (lf 761945) (lf 761945)) (node (lf 3211559) (lf 945833994992893966) (lf 3211559) (lf 3211559)))) (node (node (node (lf 900812294115631236) (lf 3342711) (lf 7748515298953851863062) (lf 900812294115631236)) (node (lf 97318390292645) (lf 7379517376979811090472) (lf 97318390292645) (lf 97318390292645)) (node (lf 8634058124478159274122) (lf 9298239996915272777818) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507057873101) (lf 130852689231982) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1243039680132481045) (lf 6862963493724590800912) (lf 747687706284572708) (lf 1243039680132481045)) (node (lf 11363464596172608667668) (lf 8855355984270085161004) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 14832804051) (lf 141302814277644) (lf 14832804051) (lf 14832804051)) (node (lf 15369674933) (lf 7453376393276635529224) (lf 15369674933) (lf 15369674933))) (node (node (lf 33537051025429) (lf 9372080980121890029592) (lf 8707746001783609655338) (lf 33537051025429)) (node (lf 16980091067) (lf 9298239976024551850036) (lf 16980091067) (lf 16980091067)) (node (lf 120410684874907) (lf 1157555956185153558) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105597) (lf 1044950569250865164) (lf 2105597) (lf 2105597))) (node (node (lf 1026919682362613892) (lf 6862945487022662680606) (lf 1062964968968519762) (lf 1026919682362613892)) (node (lf 117111747289221) (lf 9150512912042392404040) (lf 117111747289221) (lf 117111747289221)) (node (lf 1153043565163249824) (lf 1157532867782803498) (lf 1153043565163249824) (lf 1153043565163249824)) (node (lf 3350935) (lf 7231862348601457147924) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1207006484530167821) (lf 3539325) (lf 945838393039405078) (lf 1207006484530167821)) (node (lf 34637770743847) (lf 9150485872852442087464) (lf 34637770743847) (lf 34637770743847)) (node (lf 129757137707210) (lf 1157506477221642248) (lf 129757137707210) (lf 129757137707210)) (node (lf 9298240007367613317292) (lf 639585921796259848) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 30238650343447) (lf 7527109330774125920272) (lf 891802894360690724) (lf 30238650343447)) (node (lf 12416639143) (lf 9298239971626505338924) (lf 12416639143) (lf 12416639143)) (node (lf 52232641372183) (lf 1157518572252381198) (lf 52232641372183) (lf 52232641372183)) (node (lf 13798732086666477617206) (lf 74774978936840) (lf 13798732086666477617206) (lf 13798732086666477617206))) (node (node (lf 17044242358287) (lf 6862945485923151052828) (lf 8781713122063677227050) (lf 17044242358287)) (node (lf 12819325111) (lf 9150548930943806783542) (lf 12819325111) (lf 12819325111)) (node (lf 14832853205) (lf 1157536165243994138) (lf 14832853205) (lf 14832853205)) (node (lf 3260685) (lf 675618017350172686) (lf 3260685) (lf 3260685))) (node (node (lf 57727112241189) (lf 8043564129339985739806) (lf 57727112241189) (lf 57727112241189)) (node (lf 127008023109831) (lf 9372062992111659581512) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876133) (lf 909834887673495620) (lf 1876133) (lf 1876133)) (node (lf 3424585) (lf 7305793440084505690132) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 188425) (lf 3318163) (lf 693636814174634006) (lf 188425)) (node (lf 8560118009301034123400) (lf 9150485867354883948574) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128107668906183) (lf 9150548944137946316878) (lf 128107668906183) (lf 128107668906183)) (node (lf 132506789388489) (lf 141300532691014) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 927828394321764490) (lf 1144034165206794330) (lf 765696607235948570) (lf 927828394321764490)) (node (lf 8781505959783715651750) (lf 9298275998224501112872) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131405532684431) (lf 1071945231127920648) (lf 131405532684431) (lf 131405532684431)) (node (lf 9372026984762366017742) (lf 6125057697579801018376) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 119307280507017) (lf 9372080975723843518480) (lf 765703204037279782) (lf 119307280507017)) (node (lf 12416622745) (lf 9371846805035894243374) (lf 12416622745) (lf 12416622745)) (node (lf 5973385241) (lf 1157509776561881108) (lf 5973385241) (lf 5973385241)) (node (lf 8255135803) (lf 945846087204503564) (lf 8255135803) (lf 8255135803))) (node (node (lf 1318945) (lf 7379535384781250838556) (lf 7748542346939895201862) (lf 1318945)) (node (lf 2105535) (lf 7896134307331279798330) (lf 2105535) (lf 2105535)) (node (lf 14967070935) (lf 1157552658589745188) (lf 14967070935) (lf 14967070935)) (node (lf 3326235) (lf 8560172033800502018062) (lf 3326235) (lf 3326235)))) (node (node (node (lf 84122371432581) (lf 3211631) (lf 8707610882799672016918) (lf 84122371432581)) (node (lf 1053937981860438154) (lf 9372026940224896368670) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 129206509478091) (lf 9372062998708729348180) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040943787) (lf 115459526443090) (lf 16040943787) (lf 16040943787))) (node (node (lf 82209907429036952849055752) (lf 7379409277394614468624) (lf 1062934182642941978) (lf 82209907429036952849055752)) (node (lf 11879686289) (lf 8043618180232095678508) (lf 11879686289) (lf 11879686289)) (node (lf 120410953392339) (lf 91270269943820) (lf 120410953392339) (lf 120410953392339)) (node (lf 132507057856689) (lf 8707610875103090622472) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 120407060603019) (lf 7600842268271616311320) (lf 945847189132427302) (lf 120407060603019)) (node (lf 4094124077) (lf 9371927869829187059758) (lf 4094124077) (lf 4094124077)) (node (lf 67626072694859) (lf 1157518572789252118) (lf 67626072694859) (lf 67626072694859)) (node (lf 115457138711704186634616894) (lf 891820483057057804) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 99517413531813) (lf 9371873816738053865500) (lf 8560235117180634153034) (lf 99517413531813)) (node (lf 1613893) (lf 9298239979323086733370) (lf 1613893) (lf 1613893)) (node (lf 729121) (lf 1157540564095877158) (lf 729121) (lf 729121)) (node (lf 3162411) (lf 1044913187063660558) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11476787339) (lf 3473785) (lf 882787998524538902) (lf 11476787339)) (node (lf 130304812884139) (lf 9371765736944066543656) (lf 130304812884139) (lf 130304812884139)) (node (lf 42336231399437) (lf 9372081016405773746266) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507057823949) (lf 738665108095467528) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 117108257235077) (lf 9297933711458680799248) (lf 8560054952304818077732) (lf 117108257235077)) (node (lf 12685058213) (lf 7896134299634698403884) (lf 12685058213) (lf 12685058213)) (node (lf 14564368581) (lf 17247944716) (lf 14564368581) (lf 14564368581)) (node (lf 136354744402100) (lf 891787501197901832) (lf 136354744402100) (lf 136354744402100))) (node (node (lf 51129237020685) (lf 6641539521041959993372) (lf 8707755008982864412714) (lf 51129237020685)) (node (lf 12684992669) (lf 8855274924974350483510) (lf 12684992669) (lf 12684992669)) (node (lf 999920078253801626) (lf 141297311498262) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3219847) (lf 115456908869644) (lf 3219847) (lf 3219847))) (node (node (lf 3154452519) (lf 9150341752166807830558) (lf 1062977063596425320) (lf 3154452519)) (node (lf 7822338331541218279556) (lf 8855401035659521736776) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925351) (lf 1157536166317735978) (lf 1925351) (lf 1925351)) (node (lf 3473729) (lf 738671710936793108) (lf 3473729) (lf 3473729)))) (node (node (node (lf 5301739535) (lf 3441023) (lf 1044917585110171670) (lf 5301739535)) (node (lf 61026049810447) (lf 9298077839840896450600) (lf 61026049810447) (lf 61026049810447)) (node (lf 52232104534087) (lf 1157509775756574728) (lf 52232104534087) (lf 52232104534087)) (node (lf 62129856700463) (lf 666607519560531976) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 3691241495) (lf 7896107262643771342864) (lf 8707809048879858073636) (lf 3691241495)) (node (lf 12282290327) (lf 9372080991117006307372) (lf 12282290327) (lf 12282290327)) (node (lf 119311441748119) (lf 1157533965415399438) (lf 119311441748119) (lf 119311441748119)) (node (lf 113643749955258445145505848) (lf 738672804676943884) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 52228882915343) (lf 6862963500321660567580) (lf 7453376426261984362564) (lf 52228882915343)) (node (lf 12819292335) (lf 9150666024534118629430) (lf 12819292335) (lf 12819292335)) (node (lf 14832804045) (lf 1062938033081122842) (lf 14832804045) (lf 14832804045)) (node (lf 3408145) (lf 6125057700878335901710) (lf 3408145) (lf 3408145))) (node (node (lf 89464347826477860678565896) (lf 6862999530218191224862) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1035945575462789314) (lf 9298086866831360507980) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638257831) (lf 1062957275004371012) (lf 15638257831) (lf 15638257831)) (node (lf 3195211) (lf 7453376399873705295892) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 319503) (lf 3440993) (lf 7305649325995941199894) (lf 319503)) (node (lf 1342104577880981547) (lf 8043708244528061857822) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 128106595131529) (lf 9150566958536455831630) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789159081) (lf 1157552661139882058) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1187857) (lf 1144052856904466556) (lf 7748524308352129875994) (lf 1187857)) (node (lf 3288719377) (lf 7527055302971760164908) (lf 3288719377) (lf 3288719377)) (node (lf 1071978770998050958) (lf 88519813840904) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 9372026984762097385646) (lf 7453223270889304653832) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 7969822190145161560200) (lf 9371648634557661675544) (lf 7748515307749944885286) (lf 7969822190145161560200)) (node (lf 33539064422427) (lf 9371864819434403758126) (lf 33539064422427) (lf 33539064422427)) (node (lf 14564384981) (lf 1157532866306408468) (lf 14564384981) (lf 14564384981)) (node (lf 14020102025499227553852) (lf 765703198936973324) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 270353) (lf 8855274910680699322396) (lf 909835984299442246) (lf 270353)) (node (lf 2105533) (lf 9371873833230728282170) (lf 2105533) (lf 2105533)) (node (lf 14967038159) (lf 141298250989604) (lf 14967038159) (lf 14967038159)) (node (lf 3359007) (lf 8781541969884674048014) (lf 3359007) (lf 3359007)))) (node (node (node (lf 110511187370117) (lf 3375473) (lf 7305676347593705472022) (lf 110511187370117)) (node (lf 24741897609229) (lf 7527046293573482151976) (lf 24741897609229) (lf 24741897609229)) (node (lf 129206375243915) (lf 9298140915524447191126) (lf 129206375243915) (lf 129206375243915)) (node (lf 68727060930637) (lf 141302814392424) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 792721505079378056) (lf 8043492064049366286352) (lf 6272640672762163413028) (lf 792721505079378056)) (node (lf 16174686353) (lf 7527172396562072010796) (lf 16174686353) (lf 16174686353)) (node (lf 1744981) (lf 107762944606220) (lf 1744981) (lf 1744981)) (node (lf 1153054011597586608) (lf 8560054936911655288840) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 120409073868939) (lf 9371846792941266337816) (lf 1044926381203193894) (lf 120409073868939)) (node (lf 4094074909) (lf 9298276001523035996206) (lf 4094074909) (lf 4094074909)) (node (lf 104576584825608357357961242) (lf 909815645481811990) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153061708313116862) (lf 909835981346619404) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 125906229469349) (lf 8855419025868775440412) (lf 1062960570922008650) (lf 125906229469349)) (node (lf 178125984563269) (lf 9372080998813587701818) (lf 178125984563269) (lf 178125984563269)) (node (lf 1827033) (lf 1071947981584711718) (lf 1827033) (lf 1827033)) (node (lf 3309867) (lf 1071934784827932686) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13624500363) (lf 3219847) (lf 8781541974282720559126) (lf 13624500363)) (node (lf 8707709976289488486564) (lf 9150422822457658785832) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928551661581) (lf 9372081032898448162936) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590573) (lf 74774709633032) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 117110136348821) (lf 7600842263873569800208) (lf 8781532974780047196196) (lf 117110136348821)) (node (lf 1482917) (lf 9371873825534146887724) (lf 1482917) (lf 1482917)) (node (lf 8117540287063797563540) (lf 1157507577135939598) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8121147479) (lf 8560235080896750436360) (lf 8121147479) (lf 8121147479))) (node (node (lf 103914386186389) (lf 7600770212876601507868) (lf 8707773023381373927466) (lf 103914386186389)) (node (lf 4228341807) (lf 8043699250522946633782) (lf 4228341807) (lf 4228341807)) (node (lf 6241869901) (lf 1157516374034399258) (lf 6241869901) (lf 6241869901)) (node (lf 3416479) (lf 130849803452428) (lf 3416479) (lf 3416479))) (node (node (lf 127005875314855) (lf 7600833264370896437278) (lf 130850071953518) (lf 127005875314855)) (node (lf 1630279) (lf 8855419050058031251528) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 1071950180607967274) (lf 15906709733) (lf 15906709733)) (node (lf 3178821) (lf 8560036929110215540756) (lf 3178821) (lf 3178821)))) (node (node (node (lf 3154370575) (lf 981891930814890000) (lf 1071939182874443798) (lf 3154370575)) (node (lf 97318524510351) (lf 9150512894450206359592) (lf 97318524510351) (lf 97318524510351)) (node (lf 61029271330887) (lf 1157516372826439688) (lf 61029271330887) (lf 61029271330887)) (node (lf 1648386740299874350) (lf 7231799291609604079624) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 118209782161559) (lf 7600977371862391160848) (lf 8707908128071660404772) (lf 118209782161559)) (node (lf 3825655833) (lf 9150404811357684154414) (lf 3825655833) (lf 3825655833)) (node (lf 118211661586583) (lf 1157540562485264398) (lf 118211661586583) (lf 118211661586583)) (node (lf 16711884985) (lf 891795194289242124) (lf 16711884985) (lf 16711884985))) (node (node (lf 86441664369572614550798358) (lf 9297933718055750565916) (lf 909834885056249924) (lf 86441664369572614550798358)) (node (lf 17114325167) (lf 9372062982216054931510) (lf 17114325167) (lf 17114325167)) (node (lf 14832738461) (lf 88521021767706) (lf 14832738461) (lf 14832738461)) (node (lf 3522833) (lf 8560027918612425900046) (lf 3522833) (lf 3522833))) (node (node (lf 128104447402149) (lf 7379535385880762466334) (lf 128104447402149) (lf 128104447402149)) (node (lf 48933166964805) (lf 8855419052257054507084) (lf 48933166964805) (lf 48933166964805)) (node (lf 1071984270166769830) (lf 107762945048644) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3342667) (lf 909808496777183252) (lf 3342667) (lf 3342667)))))))
set_option maxRecDepth 524288 in
private def p41509 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e9490487551c4148263a9874f0c5e19923aad2f325ee1e943aa8b559c5e1b0c7234a3d8bf24b92462c18502851d563a987510e9a0eac1d4839f076a1d5490486970d3e18bc6ee8a3d1b7a0a4c683847b1c1e0fd45aa8e3b19a2098c05e88c50012002c0208d991bf208fc22b8ad1159e28fe3028a3e918b334471d85cb07520e9464a8427014200446cc8219047e07cc4624b559a0e37743a9875107560ea41cf86250826106c0ff8df9192a02fc12f8d9919a2115c11f80a111a128f63a987510e9e0ea41d2839703a60a5451e8e3b0c4a188c020820f037a1b4a51ec0010046352c97c8b55147a383a5aacddd1c960ed43a8874d0b8e17041cf8397030a35e419985570a7a0c9425e8bb3175e040472386e516a948263a9874f0bae17ec2fc86651b7a009c7074a3d812e37741d583a9073e334413180c10012002c01c803b1b3237e411f81ef080228f23efc001076a171c1d5839f0976050c06e816a8eab1d4c3a7874d0eaa175c2fc86650d3a4c0470747558ea61d3434b862f0d3e37741da83a9073e0e5c9808e0f07ea001497f829519a2098c3aa822504420c7411f8d990592076c0e6475587f60ed43db87bf0eaa1d6c3ef87fd241237e422b8431077a14cc25f84baa4130ed49045301876a11ec683800525ff377472585c70b820eac1d4839f072e01540428cd104c605a46bc83330aae14f4192899d11e6018c55b47a5a5e64bdc3d28e44a5f313fc97247a58ea61d3c6f0866f047a08843db87550f4a4be297ec05500094bee3628e30a5f31d4c3a7866f047a1d4436982cb240a06d46ce52f78ea61d342e885d30d2e179c72252f3a5e64bd62f392f0a5e71d4c3a68e211c8a18dc34b869d0bf20a34707847b1a0d4bc63a9874f0c661992977c575026e05a2976c2b5036e4b12975d2eb06760cdc4bf52eb92ee0d144d152e98e92143c2c185baa5cf4adc3ea52e587620fe295ec5c10e9a4af2971c3970b82064a09ac13500094b8618792df862a0b1295dc353034615ec95d52dd83b60bea96dc6e519ad4b660d18168a5af0ab413152d5878a108a969ccbf19820eb2968c3c50aee11aa30ac6150c32177235fc7530d7d346e2b7857107b9346668d8d1907594b3e21a849ca59b18dc34c52cb8fa60e32964c37705914b1e352867c93d34b1c03e807b13d14b1e5098079161d4b1610782190bee07a2961c3af07b51f463e8838ca58306dc10c52bf8762001295ec49d094218d434c52bb81be05aa95cc767104d4ade3b088528f87219c3e152b58c6a17722bfc1a30afe05a2959c867100d208e3b288230b75200e1a287c78ad2191412684610f8e209440147d18fa221c64398870a56343f429c90f48a5b14b438152af8bc60f6a956c28504754aae2fe85dca5530bcc1644cb3996a32cc1d652a7856a0d440db825ca54b0d2c1634da19b42368c1d652a3834a4a1c2e583aca5431884368529f82ba0b3c3cd929d90aa1f2a94dc34925330d3c36c529786a20ad41d64119834a046294ac7650fb124860d081a5124136966d28da707591ef609887bd044549a61da84d109751d5e3ab92688f7b1e4c41c87bca5270b841635291878e1772947c2dd01c54a36217921304454a2e16f82c4a5130694297811ca50f069408e528586e20cca0c6c1a106e60632941c5f90bb94a0631b85dca4ff0c3417d527d8be21772273c3b30c72113a271c4e709c616ea93dc4d509751f3643987cca4e30ed493843f187620fc293cc8670f3149de3a586ad24eb0e3442288470fad49ce3a3874b0c9149c626984baa4df219c4204861909a2182936c5ef0bb92016439880490bb1edc415c85d105549ae9098430a4d31ee4110526784421edc3aa882b0c99499617481d0a4c71d4c3a7874d185e19d4613526184e609e46774b1f8ea61d3c3a68b43167a18fc58f525f8b8e00140058470a4bb0ea41cf801104cd496e1d583a9017929663a9875114be29643018a5ca4b309c411252479c8e090c66b47c18ea61d44923475d8eba1f0292bc75d0fcd4956002800904b9494e2199251a4260892927c4ff021149360f581f103de32746cf80090399492e0058004a4931d4c3a886070c122dda923c6070c12310a3fcc84d0ff11d663dd81b10eb21ea2922c75d0f59490e2f685dca4671d4c3a79232a4831d543d281b4a47f06d491ed2230f6d48de3a9874f246d48ee0a6812ea4730384002460b83d6182a91bc2550ccd48d61398220a4671194332523183de06ca917ce4d08f2385a916c00d01d148ae2e887530ea2172c2fa84230c5948a6002822b03a1489e00f802719ed489626886d0a44721743d252218f221dae42e876aa43f1d443a784d50da148760138e04a4371bb45a052198dce30b2902c7510e9e0b7c36952038ea61d3c9029202a42f11542189215a41a0efa909c7bf2423205c3fe47af848e32f20ecc7af03b1483e21883c3241b1fd4905c85d0fbd482626883dca40f12dc36852058ea61d3c32186451675480e554863f154948063a9874d166a2cdc3398432a3ff091c22c91fd829a01ba8fdc455078547e63a8874f0da547de16086d28fd3217c3f451f5909a1eea8f9cd7d1c4614e471851f18486116456651ef984619d460e51ed8bb647ae27f84bca3d3190c3228c4ea3cf1d4c3a682890d3147961398224a3c7376c1398e3ca3c30ea41d281db0421) (ReplayFast.packedGroup 6 0x47c26f893b021a352c27f81068db74c1c01487530ea2172c36d9319078a109c91585e10c494c663a6875316f61d445bf86db14ae18141849307005216cc3a78b810e86172c2e383ab074a2da428a85650df221443af8807265a23b4017893b023e030c26383b708e14c4e2f0932a8db74c1c01485b30e9a1d443a785cb0b8e0eac1d483a5073e4c4c99f8601084e08641e283c716d21b6c17493191a514cfe98985b30b8e38ec30c932b266f0f14238532b8ea21d3c36853138b66171c238874d0e9e2e0499b930700521d445bf87430b96171c1d583a5073e0edc1e28b690a2a159498986010df221443af8807098e030c98cc11f1276031c98c53138e9e1d345c083c50ea20f1c3a98b7b260e00a43208aad07520e949958218a60f16cc3a6875116fe1d4c5bd874f1702172c1d483a5260e18043028a572626325421382190c8218fc2f88aad16c606dc1e286daa6271d343a98b7b0ea22dfc983860514ae011c02088ed26262d8c99cc74d0ea62dec3a78b810c7e16cc44385c707560ea41cf8cd100ca019c4ca8aad02d24c0413153138e9a1d4c5bd875116fe4c1c3028a57008e23b402085b3110e171c1d5839f08e211bc1e283c726264ce45568063132a4cf60b4933b80ba001299cc74d0ea62dec3a88b7f0c0a295c2d9874f07520e7c133932b836e1b6a989c74f0e9a2e043a885b30ea62dec1d4839f19a2190436d933515594c1e2d9874d0ea62dec3a78b810b8e4cac31f8b63266e4c4c9838470a66f1d343a98b7b0e9e2e043208aad0b661d445bf83a9073e0c241828a57168a4cd60db8266a6271d443a7931319264cce2f086d0a6271d343a88b7f16d214543a78b810e861be442b87630f661d4c5bd932b0c7e2d8c3208aad0b66171c1d4839f262611c413383c7035207dc36d81b714ad4cae3a6875116fe16cc64a93351c76106c20f875316f64c4c99588430ec21ec470793330a3a24ec0248a57004e07d299ac3090616295c024893aa66716cc64a8e3b083e1d343a98b7b26264cac421876110a61d445bf87430df14cae2d9874d0ea62dec3a185c70d5e12a4993c47116c54c4e15482ab14ae011c47653078b661d343a98b7b0e9e2e041e28b630c7e325420f8e3a8b67179c989874d0ea22dfc3a9874f0b96171c33285b3260e145428c851d16d22d7449d83c509be0364369531f8a7a3872983d31f0c7a1d343a88b7f0ea62dec3a78b810e860eac1d49307132a15b41a38b730e4a0e24184830b10ca295c49d875f10821abc25684b116ba23b402480c0a60f4c1c0618753263e18f43a6875116fe2dec3a193270df2214442988590ebe1d843b2886510861e34995893b033a044c014932d11da4cc615584b10d5d4cae3a7874d17021d0c06980d116d22d142b2932986821c92993c30b060a24ec0688b44a60f1d342e383ab073e4c6498f863d0e9a1d445bf875316f61d3c5c087430b960eac1d2856d068e1c945b9886507120c24185875f14ae24ec420811f0d5e01242568b5c96e70d1c2b686f90e4a1f96428875b90ce21922d9c7530e9e4c7c31e874d0ea22dfc5bd8b810e86171c1d5839f0eb6295c18482a90fca030c2d986f910a2214c3af876110ca210c35785b10e4a0d1c98c45b38b6606a43f280c30ea61d3c98986650cce1d343a88b7f110e172c1d583a50a1e145428c851d16e62da45ae893b078a047c08d803f09fe001421082c904564c1a2d9c7e501861d343a98b7b0eb6295c154875116fe0c2498f863d0e86172c1d583a526521be42d9851d0d5e24ec421811f0ec200a43d881f68fcb1d343a88b7f0eb6295c18484b30e9e4c7c5c08743264e1f94994932b0df14cbe06c811ea65b0eac1d480c0a6571d0c3a7874d17021d445bf931f09661d6c52b8309264e1f945b4875316f60aa498986650c7a221c2e585b30a1e14643578b7316ba210c1e287610bba1ec41f681f70052108a994c74d0ea62dec154875116fe0c2498f863d0e860eac1d4885310ae1d843b188430f661abc0fb84b10052030447653278a2a159437c84c5256621423f2c75b0ea61d3c98986650cce08f498f874d16d21f9426a8d26a64b1eb41e147e58e9a2da43a884510e9e1d4c31683fb078a1f94991c2cb0da51f961dd921f1a3d0eee1dd87ad8fce49140da475b8ea61d3c989866508a2199c11e931f0e9a221c3a881eb0da21b4c2ee84bf09a20b2c0db87ad0bee17d43ad83a9074a0e7c1cb8d9f0d8236823adc1ad0f561d6c3f283c31b56009c6f647ad9b2e37d43d681aca6431eac92bc8170fc91eb63d6925707854c7e989874d0ea22dfc3a98b7b110e1d3c2e586010c0a180c52b8b5d0bce199c33286d1262e4c761e28420a6372154434478f8ece1e3a98cc16b13294c5e3a8874f07520e942ee86d30bfa06dc108531580820012989c5d30ea21d3c31992f30da218c43a68b7f0ea62dec2e385c107520e7c12e93070cde11ac96884d116ba15443018b751c86387c29b8e2ca623351c2798e0ca61f174c3a8874f05d21b4a986c4dd0da14c2e09393098e1e3612983c7510e9e1d4c2e383a9073e0974333866f0bae18c4311846b260b0f14368469f9bba334411f8d988d3b1a7c2eb869ca6070cc4164530180b6001297fcddd1c8a09cc6de52f79c3611e472852f38bde4812600c7530ea2300431f8c4c8f4b01540a44755a5ee)) (q (ReplayFast.packedGroup 6 0x24444e38a3700f6049467153798e86171c43287250c7a11c29bbc85926eb20943c6537185421aba8f1d37126e610048f18dbaa6e736bc6e982731c254dc66e78dfb04e636aa9b7c05900094ce63039338a6db1d4c3a685fb05261a629b5ce0d1c3e11e471e53698ea61d443a68c5b17de30b46248b4107c219dc709535981fe4a1a994c305265216bc37c5327868e05725aed32716ba37b42028df4a6831d449ac40d38ea61d3406986032681034e3a9874d01a62faa9b3c3a9074a4b02607c605181d4d963a9874f26c7179c33353618ea61d443a785df0c46175c333533d8b8e0eac1cf933d01c94d7e2dd935d8f12215440f535b8ec61dea9acc74f0bce1b429abc7690f3e06029aac8730f3d4c6e98d8808a6a7003c1ee534ba6961d3c3a8935185c21b529a7c7530e9e1d3451d863f146d4d360fe9306a697135409992f305c22dec51c931916a94d2651c9318a68f0454083532796ba101c993532d9c1e38bc2748e46a6331d4c3a7874d26324cb462e53458ea21d3c17086d2a6430b845bd41ad835a4c841e05343818224429a0c60915294cfe7238a739bfa115471340d38c0a29ca068c7510e9e034c06886d4a67300cc6494949929a1b9c4a453358ea21d3c3a68c5f0dce312a999c5bb0df24adc40f532d8c862bda995c5ef0da52ab63a9874f07520e7c556866aa6331d4c3a69318a64f100c70653198c7e191457853138ea61d442e583a9074a083c21185f70c454c0626e88ec979317843694b4b883e0f624d9c3c3120b4c840d9488d8ea61d442fb82070c4904ce09992f3186e1d34446874f18221d4c60585c707560ea41cf826715aa190434f8b4b120a18b498089b296974bcc61b87530e9a302c3a78c11073e0ea41338ad50c821a7c099888d075602f453cc057000904ce5e492f3186e1d343a78c110ea6302c3a885c707560ea41cf813304ce2b543208cd1192a001c0b589b300c624144a1c0390076128a3b3c7670efd04ce01483a507524bcc3a6894314f2083c0008c370e9e30443a98c0b0b8e0eac1cf826701822b5448286410d3e334403180a11366341c0b48287046a04cc04a494380524bcc61b874d0e9e30443a98c0b0b960eac1d483a5073e099c0608ad5120a19040178d9919a2250c0d58063023e2d2c06d89b297934bcc61b83a9073e099c5e44c0f805e324a5e4d2f3186e1d344468751181e1d3c60887531816171c1d583a9074a0e7c56a86411c76180c3028bc914f208640238041120a18b44d9869f26034c040b453078bde073a97ac1b7037647e294fc19b253d479e31b91e6a4bb0eac1d48047018148ae2f287530ea217dc0ff8624990b1b043904c378ea61d3c1d4839f0cd6179c9788c05a5e609725cac3bf16ff4c840d84b7b8ea21d3c2f386d296eb1e644338786908b1d8c4224b69972a1c3c602466f86162dca335c66f0ba619aa556d2f504b9295e1d4839f14ae070c1334a5787560ea41cf8005147206dc02780bd00ae098a51cc3a9112b0e7c133462d8c82018c668462b8ea61d4431280490c45128e31685d10c55024e2d980ef01860bfc3a987510e9e1d343a185c707560e7c0498a3b146e28e43018b7302d625b2049c0eb0b6603bc25183fb01ea225406182ff02161d4c3a885cb0b820eac1d483a5072e064452b82c50d9e4bcc1648331027a2ab425e850b012632741768c7f0bfa188c10c81e6812717040758397075606543a9875107520e941cf825d16c6188c1fa8093011207a4108805296c71d4c3a785d70bfa199c72382ed1b792d766448c850802324a556c7530ea21d343a185cb0b8e170426f8507076e311c62486030fe31be42078857108e1fc252bc5b301d60bfc52b87530ea21d3c3a68743018e30cc61c8c370c062dca52bd313072e17041d581910ea61d443a7874d0da20b242f381331c76271c30189c8912b1d342e585c107620ed4282889489471d4c3a685c107560e5c25684af094628dc4888c29011206524cac0110016086249dc3a9074a221e10882170db7002400245b396d21d343a98b7b0ea22dfc36d8b5d0c06146425685b30e9e2e0444387430b96171c1d583a5073e295c2f086d324562ab41528641068a1abc42088430ebe1d8443288530e4a1be42b685610ad20c2c4ca8b7516c624ec06f8167023e04dc92f522b94ae17843a8874f0ea61b6c369862d0b662d161d4839f2669295e3a6875316f61d445bf86db16ba180c2d9874f1702171c71d863f16c611c45b484dd0e9a1d4c5bd875116fe1b6c5ae86031a4e1d3c5c085b31c7618fc5b18641155a221c2e585c707560ea41d2839f04ce098c237816b00be265452b893b24be047a52bc1a90e9a1d4c5bd875116fe1b6c5ae86030a321d0c18580c50df22d1442b81b70ec6295c3d982a9006a07da5b4c74d0ea62dec3a88b7f0db62d7430185b30e9e2e044438b692456497455693130c8238ea915c5ed07b52da63a68b690b8e16cc3a6874f17021d4c5bd86db16ba4c9c31f83b91bf11b6e3a8874f0b964c1c01486db11da4ccc21348ed8ea21d3c2f686d08db748ac1e5874d0db62d8c983802907560ea4060933911d948ae3a6875316f61d3c5c086db16c618fc98380290b660eac1d4922b018233444768065267203744ca522ba60e00a42e584230e9a1d4c5bd874f17021b6c5b1863f0b66171c1d583a51a52) (q (ReplayFast.packedGroup 6 0xe9407e8c33015e046c4a580ef0b660b0436a40af8e9a1d443a98c5b0a2a028c075874f18ba0d1c2b6819b0e860eac1d483a5073e0e5c061800701824a8c058891112961d7c18587870fa62074089838d015e16ea07ec7510e9e171c07e80e1001e4d2c36987ed8bce11c207ec74d0ea60e5c2e080eb0756064451b85cb0b8e0e9408d894b01e2311c25b8554814b1d4c3a6800f00160f241e78beb1866029407e47c7873e0ea412e87530e9e04cc33593190d3d02a631e84710b8e17042f692250aa9028e3a7874d0ea631741a3856d0e86028c3af886526fa1f1c97980a30ebe1e643a9874d1136171c1d483a5073e0e5c133847108de2bc43f688071966090465e805f24be02c40548c33078a2faa403c7ed0e9a1d4c1cf83a925e6099c57885c70f8e11bc44d83ab00c6090c12389111b16030402f925e8fdb1d343a980a30ebe21943a78c5d068e15b43a187248f8f4bcc3a9874d07520e7c0998c3704ce2bc498c86f780d233422d5c05f0009163631e85c707520e7c02d805d04c60b3e237817da63204ca09dc305059d03f63a6875307520eac06089110b960e9408f8c6f0062252a058c74d0ea60ea41d580c11222219440387990e9e31741a3856d03361d4462d87430b8e1454392863d014a4c9c2638065076e11c409940a58ea61d342e583ab074a030c06380a481531d343a983a907560304488874f18ba0d1c2b6819b0b960e940ae8c6b018600c4052c11f1295028e3a7874d0ea631741a3819b0ea2316c3a185cb07560ea43c3885101462d44052894b0a3a0c2c088810f0052031c0608c33122200bc0188a9517d602a40d481b715e2018c0589389084d02c615183b7078a04cc25587c681531d0c1d483a527120862052c74d0ea6028c5a885cb07560e9405282e102350296428874d0ea21d4c62d874307560ea40588c470a1e029448880c1272e04540218045152a128c1848ccf1a4e1bdc0a6817c814b1d343a8875318b602c4623850f01462d44428881d0f421d3c62e856d03361d0c07e85ab07020c241808a950b6604ec07d8115146e16342dd81830152029463545ab90a21d343a980a316a21d4462d80b1188e143c07e87d30e9e31741a3819b0e860e3437a86e70b6603ec51b836108170b045dc413b87560e942e5811f00521d343a8875318b6143c40e87770e9e31742b6819b11361d0c024803d17d612bc2dd92e9016a16346288071146e4b8c09d800481fb1d4c3a6889b0b960eac1d28389054e0a8c14f8a9515e22cf4953822901fa0d9e08f803d000903f63a687510ea6316c3a1811508161be2058c74d0ea6028c5a888510fa61d3c62e834703361d4462d874307560ea407e80ff146e16cc1808367071a02c408a80d9018230cc4888515054e0a8c37c8a9515e2102e300936681631d343a980a316a21e840cd875118b6172c1d583a9074a047c058840b1222010c05e9397094601c46938ccf029a05ea205c7530e9a226c15382a3053e2a545788b3d007a4a9c114800481631d4c3a68045009224441538a9481471f4c3d087870e9e1d343a98c5d068e066c3a88c5b0e860eac1d483052726252c05885ab0a1e145428c8c4718662fac3f680fd01fe28dc2d98367071a060c03880bd1222028c20547ed8ea61d3444d85cb07560e9408d80d7269613749bd800481471d4c3a685cb074a0e0c15380a3152a060c0248a3701fa4a1a205c74d0ea61d4462d80b10a322fac2878c470b561e1c9c9894b060a1f4c3d0874f18ba0d1c0cd8743195a03f407f8a370b660d9c1c68183054e029c54a804918d502c63a687530ea2316c3c3939312960c1416588510eee066c44d87430b960eac1d286f90816030c065811f186600a43f68005253e4e5c4889399016202da9ccc7530e9a12ac257813317d60f149bd40b180521d4c3a683a9073e0e5c15382a3053e2a545788b3d009208a45f5825d095e4d34058807105294e5e021804501a54a7e1d583a50e9a1d4c3a88c5b0f0e4e4c4a585cb0816030c08d83050e9e31743a188510dea1f4c3d0834703360ea40a6817d188e03f407f8a370b660d9c0bd838d00e2028c94f417d903a1e843a7874d0ea631742b6819b0ea2316c3a183ab07521b9c2d980fb146e16342dd817d00e2029494fc0bd1221102e3a687510ea6316c182874310a21bd437c87872726252c16585cb07560e9494f9397023e1fb42054a398dce16ca3f6c03f007a034a205c74f0ea21b541d583a50b96047c014881d0fda1d343a98c5d0ada066c44d8c5b0e8617040028a39076e17b42688d2527320f145f580d30086244425785bb081613941ef8503188d4e663a68753113604cc1ec8065008a244251cd1f926f617bc2f3813314724c6469453978e9e1d4416585c70daa4d2c9cac4dd264211c294fc6010e9a1d443a98c5b060a1d3c62e83470ada0ea41d28ca9195a4a7c08a81a918d608640f98a94a7270c140cd851d018a043a984c12526114e461a39378a44b1d443a792248fab0e3408887d5271f21543c4538d8faa0e329c5c5e30c454b363a9874d0bf24b329c4c6010df14b9e37c92e707194af63a9874d257a1a729c3c19d022602dc9c2c78910aa1de29c1c5c72696487c2f393818bda11a29bfc2771b814df631e8724a6f71d4c3a685c707560ea41cf846b087a016402e843918a202f40b492e31852) (ReplayFast.packedGroup 6 0x232a54ac415009d28de2e385c10aa60eac971874d0b06271c4a58cb119c6028463b49c781261d443a68bbd0c0a298a4a5c127024628c2486c3b10ea61d442fa862507ea104c486422f8276017c114822f076217f40f29243121b171c23592f511b30ea41cf8aad04cd1f2e3a687cb1315226e192822290131d4c3a688078bf21a5a3e5c74f0e9a2d0c59b930b16191e6e0938d848b1b0c9458640d98b8e0eac1d4839f0b1a017402a805b017a03440b580d9026630dc3ccc74d07520e7c66882630ed3102c457806911b1102e0328067130103662e3805d00b601543a9874f08de179c06c92d1081604ec33345838b82171c2a883a9075602f43a68ccf1c3e324c6818e2d1c86028429b890c88170ec42e085d70c5e127c1fa413b87520e7c60240d98b8e0362068c5c7269611bc23584dd2681028e20a804c8127028c3a687530126271c1cf85c7075605ac3a7875101a24e5436a40d18e9a1d4c04989c7073e171c1d5816b014a0344051889b01be4cf406cd34108dd02963a8874f01b6037436a40a38e9a1d4c1d585c7073e024c4e3934b02d5024e3a6875307560ea41d2839f072e028c075809301824a8c488894b014a04cc0328c6b021a4d2c65440af8cd64c6466840a987520e7c9b381b7254e18649788266814b02942e3846b08de17a431e874d0ea21d4c62d83a9072e0e7c1d280a301d6024c951894b061614741d580c112221d3c62e83470ada066c3a185cb0b82489439288650ebe207442886f50a0e311c27684f11996323c05685ba8127029405180eb0e9e1d343a98c5d068e15b444d875118b61d0c2e585c70b820e941cb8029015230cc05780d912961474185813b081604cc968846f08d62fac31e84d101261c945b9886501a61d7c42886f50a0e0bec62381df09da13cc1fb8e088817066c3a7874d0ea631742b68347005202a461980af0816056c1d4839f00d22bc42c18765a5e6099a2c1c451186d102e3ce876510da1e643af88510e9a1d4c01480a9186603644a5874f18ba15b41a3875118b614741858743190a1bd2167cd6f08b232c209dc19b0b05036605780a5014603ac3a7874d0ea631741a3856d03361d4462d87430b96171c1d583a9074a0e7c08d80d901862d440ac879b0f3a1d843b287cb10da04ec39281a90c7a099c16740af814a028c07587530e9a172c2e385c107560e941cb8121032228dc0928c510aa6201c4a59383023502a605280a301d61d343a985c70b820eac1cb80a90242064451b81250aae3142054c74d0ea21d4c62d85150e9e317405280a301d60d1c2b6819b0b96171c1d583a50ed2252c08d80c302b21e6c3b08809098e0edc235934a814b028c075874f0e9a1d4c62e83470ada1d4462d85cb07560e940548121015e00a40528c330ed2252c205811a8ed314540cd830b018e160e0898b7502b1102e3a68753015e02a402e889b0163001c00240a5815e02a43a9874d014a31442a7805d02421d3c62e83470ada066c3a185cb0b8e02c426f80c326960564238879d0c7a1d94436872481631d4c3a6889b249502be3a9874d0152048405880af186502c63a687510ea6316c1d48397073e0e9405180eb2546252c185851d07560304488874f18ba0d1c2b6819b0e86172c06380b102b21d7c3cd878710a21d8408986f9101200c430084c717d60edc21340af8e9a1d4c054805d113600143a6875307520e5c1cf83a5014603ac951894b0756030448880a9014a31442a780af17d600c465086c5191d03862e585c10a0d02be3a8874f0b96171c1e5842709be03845e440a5814603ac3a687530b9617041d58397014a16142c48583185228dc62381950916142a052c74f0e9a1d4c62e80a517721c3c05740a58a6602a402e8121014603ac0a587530e9a226c3a785cb0b820eac1d483a5073e0e5c1988143032a1da408d840b129603140638b5118660b042d980f5188e2a5405286cf195b4bcc637c25d0ccd2a562e585c70b82175c318850b091611241fa8005079611c23b4c0a900ba0cc4090874f0e9a1d4c62e83470ada066c44d85c707520e7c06181590f3a1d94436876904c62bc4002800d001e11c43e340a5815201743a9874d1136171c2268471014a00123b4c74f0e9a1d4c62e83470ada1d0c9be436586020d941c6440b814603ac3a9874d0b960eac1d2811b19522a544a540af81520484214874f0e9a1d4c62e83470ada1d0c2a0880f0ed2218c39040a9814603ac3a9874d0b820eac1cb8191146e02a462881250b1232c4057894b01de16cc54a80c516a236143a7874d0ea63174387840a952b1d343a8875318b60c2c28e874f18ba0d1c2b6819b0e860eac1d481590f321d7c3c3881d022616ec01480ad268502be3a68753072e170405180eb0756064451b81250e9e31741a3856d03361d0c2e585c7074a046c06181590f3a4d2c3b2886d0e4a18f498084708153028c075874f0e9a1d4c62e83470ada066c3a185cb0b8e0eac1d280af152a252c08d80c302b21e749a5876510da02a43924a958e9a1d4c3a880af0e9e201c61980c726a2345a057c74d0ea60e5c2e080a301d60eac0c88a3711360e7c0918bb90666017c0578004900f1d343a983970b82028c07583ab032228dc2e580f1188e03f625b8506815f1d343a983970b82028c07583ab032228dc0918bb902e605c43a787510b96)))) (q (q (ReplayFast.packedGroup 6 0x25d62e083ab072e122c21a8195028525263a9875112910c8e12280d125e60c8a4a4c5f50c49245620a805091971d443a686e701ea2a6448a802f18e51f4e3a8874d12911d8e07a8d5286cb18e42ee4323873e171c1d5816b0a1e0ec41d488d904ce195495583b107520e941cb83310bba0504164823b0bf20a9617d81850535091606883b10ea21d3c3a685c707560ea41d2839f072e05a41918aeb06664bcc12285d10bfa17d436986d1268a084416582c1097e16cc00282a5047a2364113826708a20f3c31e83650ec636ec53181d513150d9604987510e9e1d343a18a9912ea2a6c526819b0ada0d1c15083650e4a1d6c3e9476381261d443a686050c0e27245a08b51029a075468e42a58b8e1d8c1529319026621961e78470854b171c1cf83ab02d2024c3a8874d11962bc471d42458b8e0e7c1d5816901261d4c3a8874f0e9a1d0c4d28a370cd604cc9a584a92632232c6688d991392272c4c0840b048a15a415288af10ca1c925dcc5c726ca17742f6847096eb1d4c3a785d10bae17f42fa85f90cce37046dd86a51b792196432875f10821abc302860312ea49744d54aeba5e62bac09988d9155a4c646bc4aeb872e0e7c19192f31ab60ccc06883b10ea21d3c2288a370ba217f42fa86d30da2357c6ba82cb097e07bc00283cf1366359a51bc5c7134a1d8c23784710c72490a4d2c50f045a17724b6c8fd138a2694094896c91fb252c508812517651fb66be86a51ae91d96049874f0e9a272c4e289a50e1e18fc725432391fa0c8c2e3839f075605a43a687ed0c6618e4237813326961d9498c8d791196392c710853d13891d9647e87ed0c660e7c1d487648fdb23f419180d107621d443a783a9072e08e411d850f0da217742fe85f90536202497985c711b211ac2c1c3cf0009143e1d4839f0bde179c133432391fa03442e385c10aae18e411c823b146e0c8c2f687ec864723f42e385c10aae18e40688555047208ec51b843508a208f41cf83ab02d20ec404987510e9e1d343a185cb07520e9436986d1244a487c2ee82cb097e12dc23885fd0bea0fcc002863d04aa08441fd8427007e143c57589c9139626dc4ba891f067612941548605033a35d472183230b052bae5a88a6315d6356c6af8d6703de06b25a8c3a9074a0e7c1cb8cc1077632ca575c3a9074a0e7c1cb814d1a320eec68f4a63999e35d40a68d268a1f1d443a7874d0e862efc5de89a51756271c531850f06122dca51bc3b107520e5c46c844b0bde122c24485dd0bfa0a6a47ec8fd01a20ec451b4a958076030251bc39f07524bcc12e85c7075605a43a9874f0e9a17042ab8555000a0b1c170890d026619ac3e3931911962602486c5c708764d9423883d1244923f62e3839f075605a406883b101261d3c3a685cb0b820ea41cb92f304ba23f44868bbf1766269455e81250c821f1c508869f0322179c9a0866f000a4d141e784de921b0e7c1d492f304ba171c1d5816901a20ec4049874f0e9a243462b89c515d6252c32087c725c61a7c404800526820f3c235490d873e0ea412e874f0e9a0e941cb8127139626043878de919b608fc6d048fd873e0ea412e874f0e9a32c46b18d851ab608fc57b8aeb0e1e2af2404c3b10ea21d3c2e3848b0892113c2e985d70c620fd499b86d08cdf0ec48f540d187520e7c09d8057180a0342124c1291b0903662e385c10aad034609d805900ae034403885c7073e0eac06c816900020ec43a987510e9e1d342e083971012174c2eb86d1121a18f4335846b25a2155c199922507ea0fdc043808f01221f2c1248a950cde332465e8cb11996087429c8bb28cdf024c3a8874f0e9a1d0c2e583ab074a28dc08f8063122a245c47e88a30c0614643374a958e9e1d3457b89e515d64c2455e4a378336024c15087510e9e1d343a185cb07560e94014804d023603fc2d98a370962018c05a8af715ea1df41a3929506c928de04987510e9e1d343a18915122e23f418086030a322dca124c74d1302092410e89a4921b015c02c83b10b8e0eac1d4846f02661e6498c80c1010e388466883f508ae10546fc480980b2015c06885c7073e0eac0b4874d26ca11bc09987992632232c04380851316024c3a688091c8a19dc4db413b8b8e0e7c1d580d902d21d4c3a783a9072e02f409d890d00be1e6421e8439087e202414c8a9526c628da54ac5c7073e0eac0b480930e9e1d3454a89cb0c82260254ac3ab25c60ea405e80930e9e1d3454a8641122e2d0c617806300fa329254ac0930e9a2b7c55589e515d619dc0928d7c946f0ea41cb8299075602f43a68ddd19a2341c722827711ce262c0318aaa8f331d4c3a781330cd64c643cc490d87520eac05e85c7073e05a43a680610ec611bc099934b2632232c668840b115d232e6bc8cd1029a34a23b1c7530e9e179c31986668493024c3a8874f0e9a1d0c1d483a51392272c4578981134a25b4975819f09620aac32083610b0625d4465886510d61d7c3b187d310821f141c686af04920c2c30086030352247c10c80491355232e3a7874d13961d0c2e385c10e4a15842ab89c48b071814184822fa4ea1aba09dc0d907560ea405e85c7073e05a400080930ea21d342e083a50276017c114822b259a127c11792f304ce23642f3846b121a48941088a950b06232c51b8af1939218144ba48cb81261d443a689150c0a) (q (ReplayFast.packedGroup 6 0x4cc40d4863d04ce11c405740d9873e1e7407d80a90ea61d44251820d0a1e1d3c31185f30bea055c3a6889f01260eac2e385c107520e5c0b589cb02fe253c0028043122e0c8c12e805f00ae016c11582290936064c5df80d9168630bc4a586771af90c8e3a7874d0b8e2bdc9b08063015e334465a846f0482017c65e417f81f602a43a9875109460834287874f0da61d345f881570052317c44f80930e860eac2e383a902160c2c02687f1017a0edc002805700b24a9c23587c715ed055e054802901f61804287879d0e9e1d343a88c5f113e024c3a987430756171c1cf91f902d6272c0cd815717e2128c2568519007a00e44a7891706160aac37c885310aa1de442180b72662018c31e8a5715ed055e3a7874d073e1e742e383ab02d6272c0cd8009005203ec300875118be024c3a183a9007e00ec4a789170616147415584b10df2214c42a8779108602dc99880630c7a099c57b40a98b96055c05480a5084502a63a7874d0ea2317c1d583a50f3a172c08f894f0a3a0c2c07d86010e861be442c88250f1a06740bf80eb0222055c2e383a9073e0c8c1e28c1102d603044e58917272600bc0328b53153602a405743238e9e1d343a180fb0c020eac1d2879d0b96047c4a7875118be05fc07588af0b8e0e7c61c80c702d6272a180c3cb11d905fe05281570e9e1d343a88c5f07560e943ce85cb023e253c18580fb0c021d0c28e86f910a62154421850f01261d4c2e0839708461d7c28292050da20f1460884a906462e0417d85f70c4a076c5a193710c7a4d220abc751074a03ec28787530752128c31185f7240a083a07dc79d0756171c1cf816b0e9a1d3c2e580fb02ae109c5f880a516b9055e07d874d0e9e1d4462f80930b96055c301830117e1055e3a7874d0ea2317c0bf851d061600a44e5819b0e861be442c88250f1a0444075885310aa207c3ce80fb1bea349c2e585c1014a333c2108e0d02ae2fc41fe85bb09de142c625417f81f6172c0bf8301814a10820bfc79d0e9a1d3c014891f16a6272c3a88c5f113e024c3a18bf1095a180c28c817f15360aa418486f910a6215c42a884710861ecc35781f70c7a295c57b8247199d05fe3a6874f129e2d4c44f803d0086001448b8a630e9e1d3402d8ccf254e018c57b40fb8e9a1d3c4e5819b0f3a1d4462f80930e860eac2e583a5076e1d7c2718bf1095a180c28c8d271c5a13c401487f1081e0e041c4830106120c2c3f587f30fde2e0454d894f10e6209442a804302361e7c42c8779122e03ac07f80fb0de202dc6258a3b029a13940bf44f181261d3c3a6875118be180c1d585cb07520e9408f8c93129e00c4060891689c71d343a789cb0b96138c052842489c71d3c3a6875118be138c184830b153601244a744e3882a00a43af879d0e9e1d343a88c5f01261d0c2e585c10de6253c28e84e30c0a2a6c0238917055612c44a686f50a06312c2788c11078a30e40638d25127e348a278c19b0ad6019405b877f0ef61f7442388270f1616ec2788110929b024c25882ab0e9e1d343a88c5f0a3a066c429885910aa20943bc878d016e044c03280c718220f1461c44e38e9e1d343a88c5f0de6253c28e841500521d7c0cd879d01261d0c2e585c11a4e38b437c80c710a6216461c8855104a0f1440f878d18220444254856b01d6138c2828c4a8de71054014875f0336143c3a7874d0ea2317c0498743008a012448b8a9b055612c43028e2d1c1a24fc37988530da221541e287791822019405b493f8e9e1d342e585c109d2140c62547f1895a180c28c87f0923f143c3a8874f2645143e2f6879d0e9e1d341d585c7073e143c3b1816b15ee3044057806913951e763a7874d113e4d2c3ce93450ba2174c5dc48a386462e023cec50f2689160e06a8004881709046cb42458bde4992068c56d264e1d8439240a58ea21d3c05280d126961d8c2f6930c81a3029412280d107621d4c3a7874d0b8e0eac1d4839f02d6102c2c181330cd602bc3b480bd01820614002874d0ed2002c01b879d0f1313fc08240af8ea61d3c05781328817171c052839f075605ac3c4840b076203442c1c7630bda1d443a785830da1102e1d583a50b96046c1cf85c702d61d4c3a7874d075204cc33593191a52352c668840b0f3a17b440480c1192a043445148098762002c20a83d88f3b4c647178d290e9a172c2e384df1bf213044dd806915c11e26052824501a21d4c3a785c107560e5c3af8763026619ac98c8cd11bf2115c710854f028620240ca47638b8e11ac238863126c91d7e2f6922486471d3c3a693350ec6312a052c39f0752029460240e1897e1b42052c245024203441d887510e9e1d343a185cb0b8e0eac1d4839f0646030c9a58005001a0294003800f04ce0304235863d01c203ac3ce875f084e180448f819d115e317c3c489c8915f0674185851d021e4ddc37c475f81261d443a6875f123e2534301893e8f3b1d443a780d701aa1b523afc0930ea21d3c3a68743033a1e743c48c5f122e1d7c5f8479d81261d443a68743139226ac457875f8616180c3af93308f1315b41a3872502b21d8643688250f391d7e0ce87510e9e1d3442088430ebe1d843c4810f0b5e147462f93911391247e049874f0e9a1d0c451891f129e12c4155856d068e1abc937937881c325d4273854f01c20fe61d885cb07f20fcc4c0c5f5084d) (ReplayFast.packedGroup 6 0xb3c192853d17322eb44ce8bb3156e19cc0348cd4920301542e885d70ea61d3c33388e702761d3434e842b810a023421485c7073e0eac0b484f108de1d3c2e083970666155c2158b83171a24043838715172524063a9874f17fe26bc601862d12012e36558871515992e0e21485c70b82155c2378cdb1b0a392c8f88243156204a44ee442b8852171c2e08557073e0eac0b487530e9e2d4c21582cf064a14f451bcbad133a2ec431688f2859f0b3c6bc442b8852171c2e085570e9e2e042158a3697032adc3848ae896a7336c22c8e4a95e3237421488e702760ea41cb894b0532342c2e885d70ea61d3c3338d070852171c578846f194a09cc1218459153d237647383a9073e237412e4b51a4d6088a5a5c4290b8e17042ab8431085e2bfc4c4c989163319e433b809293131d4c3e58673160e262438a879a95ff35f429e8e5095ef35f41928e5091bb174490248b991ba23fc04188b895e3171c2e885d70ea61d3c333846f0b82329467d8ceb1a0e17ec2fe8459093e342c67b8479129d239e1d5805700b64b8c1d480bd00be175c2e887530e9e1d342e385c10aae239c2fc849d0d3a08a4118866708de23c457b8b430b8e0e7c1d5816915e22bfc58c853d11aa240403488ac95ef015c02d805f11ce1d4c3a685c10bf2127434e82290ba2175c3a7866711e2171c23782310aae0eac9718af7168738ac59ec6c11c4d2bde2e3839f075605a45788aff163214f457b8ad9136a01a45f94b199c36392c23d845917e626b40928a1895ff36146b58d7908f611640998bf30e2a2e3257bc47b00f6383c22c8a1a95e3336c3608cd691e3171c23785c10aae1d4c3a78ca519f6338c6898d070a7a11644c548e780be171c02d85c10aae0eac02b92e3073e05a41d480bd0e9a127c4788d6f1c5633ec71188e704622a9e4b68a9b8e5e389a473c7530e9a2a6c5538db304f2239446f867311cd2a9e3a685fd1c0a389c240872f12152a6e3a9874d154e01ec03e89f10ce627d2478c05f0b8e016c2e085570756015c97183a9017a0e5c4788a9b08fa11ec6be8e511c2614f42fe829b11c72bac45f808311c52bae03d807d13dd2a6e3a683a9072e342c6718d1308f214f467b85fd0536343c39780930cee2cda478c05f0b82015c24f85c700b6155c1d592e3073e05a41d480bd0e9e1d344788d7d19aa342c728853d184226d46118909143e1c24031807917322b641138b2291e3017c2e3805b0b82155c1d5805725c60e7c0b483a9017a2a6c6898d8515c208a41158a21154e23c409188aa95c3336c2eb85d10ea61d3c2e3866708de392c22c894e954f288403c8985024a2c8a510c7530e9a2894510867513d52a6e02f805b139228de29e85371ae21d7c51b4a638e9e1c543839263173a08c45944a378a7a32c43a785c708d6359c22b813313971c1c5fb49c98ea61d3c3a68c1d1842308c33a8709164608c45cc413b827626ee6f4875f13571b146ec49a58a7a1cbc611498b98062ffc3208acc92eb37943608de8929f04cc3a9874f129b2fd43398acb0c822fda4a5c5d70b8222bc2fc849c927f1004488cb0f17a619d45e6413b9222373c2eb85d10ea61d3c2e383a9073e32f409d8dd708d6115c33281331bba098c49f85f911db37844768de4927f376c6e787530e9e172c6e9842108022f1c55f86411785245e2fe8296827724442eb83ab0b8e0ea41cf805900ba02f46778169127e22bc48b8de10902374c6f28de90e5e04ea49fc5c7073e0eac02e81690752016405e8cbd1222376c6e785d70ba21d4c3a785cb072e10e422186651bba098c6f4833308be1e6449f84891ba610842008bc1178e1c3c5c1493f9bc21cbc6f249179ac633bc1d592e31bb6373c2eb85cb07520e5c4578de10532245c6d385fd1ba61084200891f93d223d248bc3ab25c60e7c1cb926113d626141998123160124466e7874d0b820ea41d2839f072e17cc2fa85f7052e37846e98da51bca32f448b8dd700b233bc25092610902244248bc7530b8e1704214847908ae126c2358bf5026619d458c4911965623b63978de8915f1d4c3a683a9072e1a7434b85fb0529228e3a98b390e9e2cfc1d4839f0c7a19041338aa6913f066c06383070225215e15b80bc90a719f4217921110751d062cd87408fe32bfc90d8b308fdf0bd4164837302051fae1ad872c8f8f15c42e747b58e961ab23d9c1a302d51e7e11392d68f3b0adc131478d8016178c5a5450f81fe0c44287477f8bd20f723bec5210b3e173a3bdc77b11ce0a84488477b85560a7c59e415d83360d0c031815c8de70ed493d46f1861614742dd935d021d143e292811a8a0b38f41398dba89e3171c1d4839f04c611bc3cc43db87ae0f6c2f4846e89df0a1c11d44e58ea61d442fa84132715138e12e84a988d619aa1c0c633064717ac91b417f8a9e140a0abc84901f720943be40d9855612c405940a981f61804287879d0e9e1d343a88c5f0e860eac2e585c70b820e941cf8397015200a444680d9083605ac4e5819b02ae253c185851d0df22164412878d022203ac28582fb1145055e3a7874d073e1e742e383ab02d6272c0cd80fb0152036420f815700521804287875118be227c1d480450092245c54d86d1061200140bf806300ca2bdc60892d100be481412e417f812612c415587430b8e0ea41cf80b70efa20943da884903ee))) (q (ReplayFast.packedGroup 6 0xe5c19987530e9e239c11287bf102e1ff409d853d160a494c2188bad17621a4c228863f0ea9239e192813a91bb17e42fd879b9b961d960138e1a811302244ba46f78d823792044c39f072e0ccc2eb85d10ea61d3c1d480890eca32b437b47658b8e17042ab8e2b1ade388c1928273163236cc5f887ca8def02242e385c10aae0e7c1cb83330ea61bdc3b2879b11ba09cc58c87cb09362fc45ba8d5f11cb14f45d648dd8ea61d3c7228aff156e2eb43208bb08f971d3c3a68b99173e1c1c5ce479b8ea62bdc10e832504e635e46af85f70bfa2fc43f68d6b08f22b6a3b2c6f7011239441398dcb0bfa2fc497b8ae08def0e7c1d48679a5e6097a278c53d17660b3e3828bb082771b046c0408987520e7c2e885d70ea61d3c4a582690e9a1a7465685c7073e0eac0b485c10aae0e5c19987530e9e0ea4131846f011204ec10e82cf0cf21c1c2788bb71726190c71046798ea626745d68b8f0c861bda278c74f15da1c1c5c942cf99b6090c725413b8b8e11bc2e085570e9e04ec55b8abb15622bb43838e2a8277171c237839f075605a42e0855702760b3c33c83251c5504ee5c68acd0f3625e2044c5c708de0e7c1d581690b82155c1cb83330e9a13c40998765011223f4167408d9c621b0c726406187520234038839711ce2e0c14c8aa70276175c2e887530e9e171c030805d199210ac711827711ba199c2378e21163e090c550462d8e9a02a459b870f1619018604688e702762e0c2e08071157a17442eb87530e9e199c030862d094217f41d48397053210e4221839f13b118b62e3839f075605a403883a9017a0e5c19992e305321d4c3a7862d087a239413b89890f962a8446f898516022ffc0318cda91cb171c1cf83ab02d235f457b8bb912ee276c0928ab68c5b171c1cf83ab02d201c41d480bd072e0ccc97182990ea61d3c3cc8bc104ee2a844728b251652237c316898491cb19cc472807b13e12a86552867315412f062e3839f075605a457b8cd517722ac44bb8065119d2af6046807111ce175c2e887530e9e0ea41cf8abd085610e45e04abd97d60e7c473839706660eac046807125c60ea45c1829902761d3c2e38169180a1f2c608898914422ca45918abd160130463a78e5115ee2efa4c4c7cb0ea626243398b34980b239c5c1808d027609dc5face5117e71b04726406191ce0234038806097d7239c2eb85d10ea61d3c2e385c107520e7c2ab843d178319941314b83811a239c09d85fb00e2252c3a985d10e9e175c45784390cca1a4c02e844307520e7c131839713b30ccc1d580bd0b8e05a43cc89d9003e2a8e65c82431b7927661d5807125c62e0c1388a9f1546276454e9203025235e25c1c74f1b962e0c6af4aa7811a01c4473813b0bae17443a9874f0e9a0ea41cb8429154e252c14c8beb11ba199c5e08bf3177209dc5708b2b16521c1c5914bf38e9a2fd456f4beb811a01c41d483ab17d602f41cb88e70852252c14c8aa70276175c2e887530e9e0e7c977813f17e6199c2788bc117ea2ee45708bff04ee2c025ffc21d0e122ca25fac4290b8e11bc3a98acb15b62a8433a8900978310a42e385d10bae1d4c3a7866708de0ea40468071072e239c4a58299027611f45e08901177209c454f4bf38b8e1704214855111ce175c2e887530e9e0ea41cf82630cca1d7c2354beb811a01c4473842900c12f0623e847b1b8217f47094abd8e120922046c8e70276175c2e887530e9e1d341d585c70b820e7c1cb808d154e2f0402a8059011e05a46648d6f0666155c7158beb12da0c943338e2104862af25f8c5c10bf617f424d4beb978201642e387530ba21d3c2eb83a911ce0e7c131866508d602345538e270d862f263af8e1c9783023455388e70276175c2e887530e9e0eac2e383a9073e0e5c67d805d0872110c05e8ca502d2338c33282631a0e344c199879904862e0e1928abd97021c1c55d4aa791ce10a42158055010e023c04888e70276175c2e887530e9e237433388ee946f11641218b5091df10a42e3839f075605a4278846f0ea61d3c2e083970666155c5538abd146e2bb44778999172218b45c94aed88520b3c29e8b52946f1d4c3a78a36957b2a9c21485c708de1d3c10e8679163a1c245c14aa78852171c2e085570e9e2a9c1678b530a7a2e02553c4290b8e17042ab846f171a2e0a33cc429059e0c945a9442b8b82252c24f408d885619e402c8abd011919de35280930dba2bb2046c0591c4601546b785c7073e0eac0b488e702761d342e083970666155c7158677011a2a9a33bcd6f1c560c942e385c10aae2a6c33b4bbf960a1c1c58546778e9a024c3e58677173d2af62fd85f9156748746d946798856239c09d85d70ba21d4c3a783a9072e22bc14c8d0b19f601746528bbf0cce341c1218ce30e9a0e7c1cb8d1306660c9454e8abd0cf22aca5dfc05d19c60eac97185c7073e05a447385d70ba21d4c3a7874d07520e5c1318665087a344c199896d0e5e343a578c401077d10ae46e842b15e12ee666a82431c89272e0fe81cc9203335422c8e44885724042e3839f075601540b485d10bae1d4c3a78667085211bc473813b0b820e5c199855717722efc57f89cb085626224e5c5d10bae1d4c3a786670852171c237813313962b825dfc1330ea62ffc5c78bf30ce62bda5dcc4290b8e17042ab839f075605a43a9874d16a6) (q (ReplayFast.packedGroup 6 0x1d3c3a685cb011209ac6778de91bae299c6f08a870bee17f45f88ddb1ba6379423c872f012630b435286031bba2f4c332930508412a1e6f080610bb2175c2e887530e9e171c1d4839f1bca1cbc0498a870bea376c3528ddd0cca199c002846b00220972543cde507520e5c14b83a5073e36946f08dd70b9617046e9849b08f22d2c69b850b05f60bb42798b6494cf01842ec85d10ea21d3c2f985fb0bf2376c5438693156624ec5338185012e47dc53e4a878bf617e42f98ddb00c217642e887510e9e24ec5338185012a001453e91f700c20eac2e3839f154e0b1a53ec5d900c200141d585cb074a0b1408180d5006e047a533cdd31bca0ea41cb83a5073e36943a987510b96170469b850b05f60bb42798a4d96da27ee528860516dd09ae1358b4293d72c1c3848b3a92971d3c3a68b2b16521ff6384870724a51eee53e8a7f0c06299a3aac7510e9a034c54c47319ca209cc6e5426b81122394526826b0bee17f45f887310eaa1eec0f082c9063a1b043fe48378e5e19fa3fec2250f72217c41b8e511c864bdc4a5867d0d4a392a3ddcbf10bfa17dc030874d0b9617045a5809d0a161ab40ef89d913d61ff43978b2b0f764daa4f5ce4325ee20fa356c7510e9a1ab23aac7310bfa17dc71f922f1c9a276441f81e105920c744a58e470d4a1d5241fc7530ea22c9c5928603161d1cc62fe85f700c21d443a685cb0b8209a45a5809d0a161b9c39889d90ffa2c643978c2d0126306c5e9860326211ff62fe85f70bb21d4c3a88e3d1c26353c27987fd027a12f4718853717aa30ec3018c3c8ffb17f43a987510592077c3dd87f10e122e945d3860514b11fc63a78a870f822f6a3ddc0d326d11cc62fe806104d22d2c37385c10b96142c04e85f70bb21d4c71f922f1c9a2764398831d027a252c25e8e471c6a1a9429b8c1c8e63498c3a982c903be1cc433a870917351cc63a8874d01a630b2373c5c10b96142c3a9874d1ca2395470d92f71aae13cc137cc1b0cea3052135c08911ca293403087510e9a172c2e083a9074a0e5c14b87bb0ffa18042fa849b1696142c17d826b04de1ab63f886ad0dca1b8c57d46ad8e9a1d443f885b30dce2cca137c3a5072e01845a582fb0b82172c285874f0e9a48bc6a98af916562ca4590870701f22acc591813d13d509ae1d2839700c20ea414b8b4b05f617042e5850b0e9a2cdc9b98ab304d609cc58c872f1a6613cc60d426b82421d4c3a7874318ce37046a7826b04de0bb427985b316da2dc45b287310e0e11d45b586ad027a20fc9ab89fa9697061404e47fd91ca0ea41cb82970f761b0447283a9072e0a5c3dd8b830bfe17647268dc51696239c18e82250f7e205c3fe92010a6e38d425e84ff0046354a5a5cb4b0ffa205c3df88dd04492efe3fb867f173b217c41b4b8391ca0ea41cb82970f762dd63608b36969714cc58f847308652cde72682731b891eee6e587bb157717d43b247bb9ca2372c13985d10ea21d3c1d483a5073e0e5c7218abb11ce0c7411287bb109a1ea436992f3059648c46d04abb9c86372c13985d70ba21d4c3a78533163e11cc21987f70ffa217c40b88370f7e19f411086a515752c7e030809d027a2aca526c5d70ba21d4c3a8874f0e9a172c1d483971a2610ac6858d0f05321cbc0498a4d24c22c646758c2d0bee17f468186a50c061b446838bd3263a1992526c0930bb2175c2e887530ea21d3c3a68b41165611e467b85f51a061a943028d07149a4c5c3334afd8c062a12570ce350ebe37f255ecc3f0e12310255dc23d0cce392a559c0610bb20eac2e383a5073e0e5c16382c905f606140028aa782822a9606d816a91cb17e42fd88e50f352a6e62c8a930c122fa24ecc0610bb2172c210924b084926263608e469297175c2e887530e9e19943338451047a4a3247ec7150e1e02a2473c061074a0e5c1648149030a0bea472c5f90bf61b0470b80271b892376389870d01511d5e3608e3e8277009c6e54089811204ec4ba462d8f96308c3848c208277171c2e08557073e0e5c199874f02761d5c7158d6f064a237470f88e5177e18b2472ce2307520e5c14b81dd1536271a46ece2307520e5c2fb829711ba389a3abc13b073e0e5c19985d70ba21d4c3a783a90eae2394332866708a215fc11e82210f7e205c3fe842f08622d2c57f853d052e11e42fe8d6a91cb1d5c09d85c70b82155c1cf839706661d4c1d488e70bea17f414b862d18221cbc7238e3f1b021a9419288e491cf1d5c09d85c70b82155c1cf83970666126c47388fd0f95245e72284791c1d23f6360922e91cf0e7c1cb833307522bdc1928d791ad611e43aa87ed0bee0a5c6c088dd8e5e18b23abc13b073e0e5c19985d70ba21d4c3a783a90eae392c332866708a215fc11e82210f7e205c3fe842f1696245c97b4757827639441cf839706661d4c1d48757044a1efc40b87fd11ba17d42fe8e43052e1a9458348dd8ea61d3c2e0849b25ee2e745cd863f085d1d5e09d8e511b0a171c2e085570ea61d441d583a9072e1d5c2fa85fd1c860a5c72a86a5166a024c59c81290dc61b944f88b2f15fa04040c847579ca21d443a685cb0b820ea41cb849b25ee1d543528e430bee0a5c72a8b2716562c8c37186e502522c8457c89eb0202142a3aac7530e9e19f44298c27106e19143ab413b8bf617e455985c70b82155c46e8671073e) (ReplayFast.packedGroup 6 0x37047268e3d1a9e24ec5ffc2ed14a9239e03085d707520e5c198823b11ce0a6a5f8cbf1263e35c25f8c53b0a6e35ba548c7510e9a024c62a860515212fbe3a9874f0126313c3848bac97d71b147164a899512386a5d5c6a518392cb6388870518412b663a9874f23e639146108c1d0c822b6254dc7530e9a2a6c6ba8e2d0a762cb46208675187524463a9874d12212ea63a7874d1832306c3838c12957b1d3c3a68abd11fa2eac3838ba882d314e460940af8e9a0eac2e3839f02d211bc5d9817d0e5e11e456f89b7015e01a40994a998e9a2a646e04b8b8ea61d347268e271c6a11e429b8b8a97ab2a2c5f08607151921962e38864978300f408f4bb58c7e04ca0bece271c421cbc0be4bb38b8e17042ab87530e9e39147118aff1202262a553caa7174f386c5d2c6c11c2d2a9e09d8027154d2e8e29e8432973f18246124b8ba3de2c8a55ec74f0e9a2af45d14a6f8dc629ba5c4c3ab07522f02545c7530ea22f7c626860915151cc63a987510e612aee3028b8a953336dc6af872f09d214ec62044eb89d62aec70b44eb953213aa5bac0610bb2175c2998537089e33ea5b7c675184909be3a9874d04de2c825b6c7510e9a024c624860317b92c7e5b286e5182d2c263a9875118861b945b64b0395322aee70484ed1a792a6e0698a470cea290254cc4e909e6350a520c75314812a162ec8061000a17443a8874f0b96171c1d483a5058a078c0de8b0895070bdc08447558bb2018400283ab0b820ea41d28397013a02640c882f7058a078c0de8039258905fe2ec8061000a17d41d585cb0b820e5c04e8099032213fc25c83f300760f2c2134089811225d20b3c0d30ea61d4406a870914b22ed43048b8881ab1d4c3a8874f1535022654c80890b9617040b3817f0bee17f406a82f703be142c52e89d902d61d545f944eb9c6a13ac6a94a4195061f045eb47f18b82172c2858d131a16340c6878cf719be1cbc279894281ab05fc2fe85f702ce2a6404480610bb20b1458189d9000a29040ee80d514ba271c55d8a850eab1d5c3f880d30e5e38d46a984eb1c2d034e3a8874d0126034c3aa860717dd1fc64a187050fe12a163a88e131c7a39347188a5509d2250c3728a850f822f6255dc5fd02d72aec70d40d58756172c2e385c1073e140c285854f030a040c0a180d502d529062ec8061000a0b142fe85d10ea21d3c2e585c70b820ea41d28a4103c6142c0de8a5d16134b14003800b09be1b42581c17f0bfa059c54c808900c217642eb874d0b9617041d483971a26342c14c8d0f094233dc397844f0a9e33fc28184e90d5a2c6460d417f82ce2a6404483a9072e0a5c0bf826b00c217642eb848b163e113a544c6c51c11291e3a98751148d2926302860716291f7e70680271b751cc659c8a490c122c4a0bfc3a9072e2a6414b8167011201842ec83ab0b9617041d2817f05f61cc40c28095000a1f7c2818bc102091f7e2a787de8e6301842ec85d70e9a172c2e08d131a1633ac68784a119ee09cc397844f0a9e33fc28184e9166505fe1d4839715320a5c0b380890b961704398817f1482142c5ba86ad16de29762ec854f097929060308a4082ff01842ec85d70b9617046858ceb1a1e128413986ad02fe113a398c0610b96170468987311caa1ab42858a41830a29f404a49c7830a04224a1c7510e9a024c62486051511059e54c839f072e0ccc0b3894316062e7c5d283250ea61d444e382c903c2077c5848b070c0a29024e3c5fd0c021d4c3a882c903be271c33a8bb514ba18244ec8b88974b175c2e887530e9e0ea41cf8d810e5e024c3528cad1af12e7e2fe86010ea2172c2e08e131c9a2bdc4ec82c905ee077c2858d4f138e29642798b370c0a2e9a5abc6c31c612c0e4a1839f072e0ccc5814b378ea61d442e585c1176a1b943718b57174a0bdc2854a479662291c3028b2e960717f470d82c905ee2aee0128d56952b2c643a9874d173619d45cf494387520e5c54c829702ce18041cf833301121d342ff858d1a26342c5ea8ce28b1b01842ec85d70756171c2e083a9072e122c2278099013a15540c884ff000a2a541f9416782ce17dc57d416787520e5c54c829717d60e7c19980890e9a2aec5ff85f51286059c5818dc11abe16346e24b038ea21d342e385c1166e2ecc5868b090e5e30443718555180a2c0a5d9c325004e35aa59bc0271c2d059e1cf8397066601842ec874d0756172c2e385c1166e4dcc0138dc11abe1cbc1928bf1086a2ecc29d8db7097a12ec16482c70a16040491c816712d930162e887510e9e481a5ffc74d1c7a35d42828e3f0b1b1cbc2c64abb9b962aec721494380c217643a9875107560ea404c8005128603025f8c0930152175c2e887530e9e1994099863f25fd2fae1cf839706662a643a683a91a26342c14c8d0319c617dc5eac32519d6343c930872f16192a664ba808900c217642eb826b0922113c54c854f17052f0601b80c097072dac5b8c6c116df1b1471a4a558ea61d4452a924916b218145ad4b6b9caa2c3e3618e3895f71d5c7214a998be617e42ec806113b217ec49d80051532372c553c6c11b892a661cf8397066617e42f98a99004e386c6b5832514b207bc0f88d8f0012322254cc0271c192a1e6cf8009193929563a9875114a629543018a4e94cf17e42f989d884d7344c3608d0e8113175c2e887530ea2))))) (q (q (q (ReplayFast.packedGroup 6 0x29ac3728e46917b01f404188bc8b1b047403085d70b1a172c2e0811d0a06022403885fb094217dc03085d70ba21d4c3a785c706621554273817f15322acc113866715b22aec525892f265a2fc45d54abb93aa29ac7254ab38b961704281874f0e9a2a345958b2916461c1c4974a998b82171c2aa85cb0a061d4c3a8874d04d22a344978bf1183e307461186e30cea3932546c26f13aa3942543cbeb1c851cc63a8873094ff19d45cf47bb8ea61d443dd49fb93f63792526c7530ea22932537c75115762962497ce1b125e3952520ca411b8929ae3a9874f182a30643208ad69497383471f84e91c5929266d784811b8127b60f881ef19321b6c6ce48e1873e0e5c19942a980e21d4c3a8874d07560ea45908b2f16662cc44f6867300f638f44708a470c0602fc0238b1082ff0aa40bf8e12948717042e385550ea61d445928b27164629145f886051c85047608e8a6b1c691cc63988a491496180c5214a6b8d8a3952529ca8d0c0629aa4eac74f0e9a171c2e08c1b18322ea4384855506622e5a08ec5cb0b82140c044807107520e5c08e829513aa29a452987510e9a2ccc36e8b3094d329a413882791bc129a69bf8da693ab02242e585c10a0617cc533893b13aa294e00f8a419b5e13a46db49fb9bb213a46e949d58eaa1f7a49dc0610bb224ea3aac7510eaa275247bc3a9073e097208ec5d1240a0472154c47d0902381208ec5c1011201c403085d70ba21d443a785c707520e5c08e829b0d260aa411c83310aaa139c8fb83ab011201c497185c107520e942f982110b96140c0848b030fbe1d444a18b0913f617042e385550ea223a43728bf118790aa61d483a5011201c41cb811d053617cc10886930ce2172c2e085030ea21d3c1138a6724b60aa447b8a411b5e383470d8d8f01a607bc3718a59149f1c2454b4a4187520e94108875107c213a471c8e2d1b6e364c0b381ef0c0629fa47bc3a9074a08443aa84a58d82390a154c3a9074a08443a882a911ee13a46d78e0d094a363a47bc3a9074a08443a88e2d1b6e364c252c0d303de29ba154c7530ea21d3c3a68bcb17ba2f5c5ed8bd914d22e1447b84a50c0a0c2415483630676067c93b493981b61eca497c4e91c7123a66e582ed1aad047603085d7047604743e0c2c10f81232e2e08071094239447098e230fa611ec5d447d39c2613a471847c18e9e17443a886d28eab1d4452087c115f909ae50b8b1500f223ea08ec5c10b8e01842eb823b066215542e5850301121ab408e867104f236bc54c8dca823b01842eb823b066208dc08e85f316ad05fe23d8e22823b172c2e085030756022403892e30bae17443a987510e9a0ea41d2839f0bfe084434e849d24b605fc175810904ce48cc3aa811d16ba09ac5ac88e916b6293c60789388eab0eac2e583a5000e046c02942eb80c21764002417f8b9605fc210426b8ea21d341358bdd11961f4a135c6e50dda2f620bfc5d70ba20ea41cf923304cd0226135817f0bfa17ec2fb808900c2175c2e887510e9e170414389d9046e08ec198875509360bac21a92f123ee24ba4eaca4117b21814534492f8bb20e9416281e314ae4bb2175c17f0bf617042fe8089050e01842eb823b06621d5424d85d905d6001411b85cb0b8e0e9425e84bb089a142c25f83cf08a20bdc23882c503c60c8c16592ed03d600a449786c1150e26cc6fe492f87520e941cf83971b4226cc70048e79b3a26cc6fd42eb82fe022403085d70b8e170417585550662163611d81e105910bae0bf85fd0b96170428185fb0e9a0bac6898cf71a1612846878cff16ea1cbc2748c4085d705fc04480610bae17443a8874f050e08ec8fb8a8483b32ebc3028a5a82ff2a9c2fa808900c217642eb85d10ea61d443a785cb0b8e17041d483a5073e0e5c0bf8a8b05d6155c0ec86c11a26372c721893b09161634002844b11ce0bec27f84b907e612fc1e783fb084e380443280090cce24bc6d048e78bb2018400285f51c86175c2e887530e9e171c16482c5044e199c5b18d5705da29541e4847083b305fc2e385c101122a9c175855703b22a2c2fa80610bb2175c2e887530ea21d3c2e583a5072e343c71f8dc51276122c2c680050896239c17d84ff09720fcc25f83cf07f6109c6fe88650052199c543892f847a07bc99181ac91cf176403080050bea38fc2eb85d10ea61d3c1d585c1072e0b2416282270cce49347238b630d4a06446a98a5313aa025c0778b89125d0bae2fc80610bae0ea41cb88e683b30224553817f151617d42fc80610bb2175c2e385c1074a0e5c6858dc11c7a0014559855709161634225826908a22e0c17582fb09fe12e41f983cf07f637ec1fc83bf00121f846ce885f03de07625c1c5d900c22a9c00280890bae17443a9874f05920b14113866716c630441f6886509712d8e03085d90756172c1d284ff020e497c99784b895670cc45594a8b8bf201842eb85c70b820ea41cb855511cf0cc411d8ab3053505fe55385f50bf2022403085d9074a0e5c4738b83097a0fb427f800505f60b241628c1302fe372c7218e5517fe355a0bfcaa70bb212f41f684ff18220e941cb82fb0bae01841f7844f0bea02242e88c211a1e38fc6c08e271aa605fc52a853d044e2a2c3528b6298431cbc2d980d31b760bb46a34c1387520e940de821098232a9c1d2839705f617d42fc80610bb2) (q (ReplayFast.packedGroup 6 0x1eee53786050e1229c2356ca4f14bd0fe650b807b11f50aa63a987bb055218243028bcc85531d4c3a88c250c0e2f3a0eac1d50dbe37120eac1d507f21ab41d2839705f6023427f80610bae08ec04480710bb20eac19892e313fa0aa2356c5f50bf2023435683ed09fe1cc471e8c211c8527f62e887510e9e0fbc54549d78ebe1082252c54f089d0fe62eb81d500c208ec2e887510e9e12942f991f70b82022403884a1011a175c03085d90ba21d443a786ad12760fe40bf493b95f21d443a68b2b0dca2c9a252c1d50bfe1294533873083ab07542fa85c1011201c42f984a100c2175c11d874d07560cc497186df1b8229246e58a210e5e01e492d890a8dbf007c04443f9a40e113a1ddd32307750bb62e3832308e1075636f85f9011207546e08dbb1b9629fc39783eb01a507561d5808900e201842eb823b06624b8c04686df0bf217641d2839704f238f449d81d505f613fc154c105000a0fcc25c803f07960fe20eac0610bae0eac044807104760cc497185f904f238f449d875105da0aa492d81d50dc628e2176c5f9011a0fb427f8a5505da353a154c3ab011201c403085d704760cc497182a89277022413c85f900e201842ec875107d6293406980050dc6496c46481f103de32640048d9c8dbf1b7c475c6c11b951b7e25283ab011201c403085d704760cc497185d10ea21d3c36f91f711d5035e00280d7020923ae47580d30dda2952475c08d0bb2138425c80610b9610841e5800483ab23240ea89fd00f223aa464c9d700f2232236fc5c10bfe17443a8874f0b961b7c2858a6723ee034c044875114aa075437289d700f229f446446df94ce1d5208ec01f1b890236046811d0bfa17d449d408d95220234044811d0bfa17e45218a6900e20e5c1d4829b0bea01842ec85d70ba21d4c3a785cb0b8e0e7c36f8e3f0e6227b423e8e27089600141e4842708e2002463749ed8ea61d445228b270c0a2c9236fca91011a022408e85fd0bf2290c53489ed00e20e5c1d4829b0ea21d3456c8ae50dbe2d02572c7530ea21b8c3398b3895b31d443a68b2b0dc62c9a548c089023a17f42fc8a4314d201c41cb83a9053617d41f58731003e36ea521c08900e204742fe8397075217e414d85f500c217642eb85d1046e4c5c5214a7f8ea21d3458c82791b7637146e5872f148f024c61686051501290e53f8a4700c2175c0448071023a17f41cb83a90bf20a6c11d85f50b8e1704198855509ce2b6413c8a4308fa387c7158e270e5e2fc45484ad99b7637146db8db31b9614dc3978a9094ff04742fc89ed1c9a38c42768d4f00c2175c04480710bfa0e5c1d4829b047613842e887510e9e0eac19892e323ee0422523c0610bae0224038811d0bfa0e5c1d485f9053608dc2fa85d90ba20fac98b80610bae0224038811d0bfa0e5c1d485f9053608ec4f684e10bea17443a8874f148e29fc13c87311c7e2a2e8fb86ac94ff36ec6e280d30e5e372a523c0610bae0224038811d0bfa0e5c1d485f9053608ec4f685f50ea239347188e3d01a61b8c1988a7f1ca235f429d8bd493db04742fe83a90bea01842ec83a5110e022408e85fd0bf227b45348071072e0ea414d85f5143a0fb43988a86943b022403885fd072e0ea42fc829b0bea1d345998a471c7a16362c68e3e93db0224038811d0bfa0e5c1d485f9053617d403085d90bae17441d28237047627b410881b7037248a24f6c9ed08e601842eb808900e204742fe8397075217e414d85f50bb228741f6808d163211f43988e1f089e29fe08e85fd1515023608e85f9011928764f6808900e204742fe8397075217e414d87530e9a287458c8b2f0ce62cca50ec9ed011201c408e85fd072e0ea42fc829b0bea38f45238083023a17e471880610bae022403885fd072e0ea414d823b0756171c2e083311ca215549718d7d0a7628a24f6c0610bae0224038811d0bfa0e5c1d485f9053608dc2fa85d90ba24c5c0448071023a17f41cb83a90bf20a6c2fa874d149a29fc1f689ed143a36ec71f8279153316345954a1d92221d4c3a88a1d01a527b62fe85f90bea01842ec8dc11c7a27b43dd4a7f8ea61d4453d8c15182e09bc3028e3c949b022403885fd072e0ea42fc829b0bea1d341f583ef0eaa36ec71e8e3f04f22ccc2c6c72f1c85047604480710b9617041d48397023a17dc2fd85030b1a0a645268a4b13f61f4c13b8a7f0902385c35681df150b27643984a7f811204742fd8a4d0fa616344fd82770bee292c1d4839700e20a642e084a10bae17443a987510e9e172c1cf8b25164e20fc3528605084a4cb452281fd18dd29ae58c84810d5a385a526c089023a17ec2e080710b96140c1d483970b1a0a6452681df1509293603085d70bb2170404480710bf61284526817f089617dc45e875515320012526c5fb0bee1d4c3a8874d182a306c60b826f1c9a38f4372860516ca077c53d4a1d8f7629fc41f490780c2175c2ec85c1011201c42fd84a1089617dc2e887530e9e0aa40f081dd044e199c53588bd0eaa29344a18a99039a241c24086731612385a483c7511c9a391466a8d9d0dca091c57248bd9c1a120471e42a9811201c4154925b117a287403c890695af1d4c3a8874f0e9a2e5c60a8c1b182e306453d86050e12390a55dcb1f18351f4e3e98e4c956700f410c4a998b960f242104a6b8ea21d3460d8c1716ca) (ReplayFast.packedGroup 6 0x13ae2e385c10aa2172c2818a411b6611e45d4408d89d618e42c188930119160e2e385c10c72154431985cb0a0604743a9874f1c621f4c7228e23157a14dc1168c3b187e190457144eb8b961704281803d07560e943cd808d11260ecc02f87f109d60bdc08381e7000a0b142c18bc08fe300f43cd808d11260ecc2ee805f0b961704281811d114608ec14382c90942076c17b89d509021fc2451c05f076604742e385c107520e7c198855509ce11342508089050e2a6c11b81bb0cc2099a44bc28703d1224e2e585c10a06047401e83ab0936222c27582f703d20424143930325c5222e2e385c10aa21d345d48abd08f20cc47138bf10e5e3102046c5cb0b82140c05783a9074a36ec6e28a410e5e02344a1488786621552057c0af0ec91f7e2f68420815f009c706811d1c2602bc2e981d30b960ea41d28e1704661cbc19185e90422108406947cb965a308a1b2c3b306c91f063e588fd0c591e6e08e92fa8ec7024c3a9874f0ec518b63a7874d0c591d8e5cd8709184d1ab602b809c815f00f405783b50bba0474319802704650a9608e8bf2815f171c2e082a50bb618e42a880af07c3016c1d585c7073e0cc41638147154a0012057c11d054a18cc05782339c26385c7068e1b0d5a1cbc04940af8b8e170415286390aa218cc2e58503023a2dac5f880af157a2fbc3e98a4b0d4a4cb2057c2a50c7204745b585c10936171c2a88633046608b40578b8a854b074c2e586ed075e108400183b3023a171c2e083a9074a0e5c2a883e10662052411d82a505910f862e385c1076615443a683e11c26385c70d872f17e2225a1f0c5c70b820ecc2a8849b0b96140c5b58bf1111622441f088928ddb00f42ee42c38b8e0e941cf83970f4a051c0c2800505f624e4161442b87660fe62f085dc823b00f43a687530c6e1a6414691e707f2047468743f9807a479c475803d0e9a1d4c31b8699051a489a175c3a9074a06fc108408da5e60842044c5cb078e1082030c1b70da500f604681eb011201c403085d90bae17443a987510e9e17041d483a5073e239417585f70bfa07740ef83f90942001416282cb037a086400586d1097e00f412e86670ec6112c0bf842b122216cc13b893b0f8116ce6e98ddb0802373a215ce231202239a01ec7510ba21d3c1d2808d0bb20184175800503be0b140de83a90bee086436884bf001600f416582c911ca170404480710bfa12840ee81eb0bae0eac2e585c7046e0cc446c92e308a211ac08188e70a16241c53583ab00e24b8c51081671b0205bc6a942eb811a01842ec83a9074a2a9c2fa888684d7289403c890a83ab00f408141678ea21d340b392190b65059e37186ed16cd02360b383f9075207541cb808900e217ec14c85fd0b8212842fb874d011a1cc471e88bd153238fa046c1670bf617dc0ea8089011a376c13b8e3c811b059c04683f90bfa170404480710bf612840ea80610bb2175c1d5839f072e034c154817f010610ac58c84a515ee39349718333166e296430389fe82cf059c13585f515f509ae0ea808d011201c403085d90bae170413584a10f3612942e0808900e212841d48397052a29a40bf82eb0f83389c72a894b1bc90bae2e0808900e212843a885d10e9e24ec8fb82ea8f3702240ea826b14d2170403884a107520e5c14a839f06660bac044801f149110ae6e984811bc10bae3a7874d16562ca458087090f3509ae0b385f30fbd059e0b3860107520e5c0ea808900e20a5404680610bb2175c2e5839f04d617e45348e4d0e620fac1f6800513da12f425c83cb08fa109c713800908960974486426b82ce18041d4839703aa022403882951bca37141388a8482cf18041d4839703aa02240388295011a01842ec85d70ba21d4c3a8874f0b960e7c0b388af14d217fc39889ed07da001450e84b90796109c004825d014a199c57286e3114639120b3c3a9072e07540448071052a10ac0b385f907d629a43984167811a18041d4839703aa0224038829500c217642e585c70b820e7c0b38a5d0a9e142c25d89d90e6209ac175810102861eee00286df81ba1eca175c08d0c02276406980610bb2175c2a7844d097607542e887530e9e0b1452a86e50f760bac36f83cf0cce497c5ae47bb8ea21d3c5f6870717c1059e30083a9072e07540448071052a0eac1cf92e306662764398826b24b6059a135cde904e2372a0b3c7310ea2059c13586030c0e2322135c16701a61d443a787bb04d51b7e0e188f68d5b384c3528e0e83ab07542fe85c1011201c42fd84a10bee0fe43568e3f1c2e393424082a88d5b07542fe80890bee1ab40108e0c8d5b075404683f90bfa170404480710bf6128403085d90bae17443a9874f0756172c1d280d3055205fc22584a525c61ab40f082c50592295411386ed0cce1d54285810324be160c08f46ad8756022403885d70bb2018404681d50bfa17042fd84a1055205fc25292e30ea61cc492d807d0106230445b860711610fe62fe85f713b107560448071072e0ea40ea829b0be61b7c6dd85f91b5e1a4c04680610bb2175c3a8874f0756299c6e580d3055211ec6d984a525c623ec52a87c102ce496c1fc86070c061ab21fcc16701a61d443a783f891f7022403885d70bb2018404683970752075414d86930dbe17e46d785f31b76299c154847b1b66113c6e280d30dda30143aa43f987f2))) (q (ReplayFast.packedGroup 6 0x200642388008f8b211c3e2481190ce2042407c873101d1e4e41c87928f0720e43c1481f909a20ba3b6c84d0ed9207642f88288b77209c2dd481b904216ea40cc81f0b75205640e85ba9027206c2dd4595903216523f8c8130b291f6640a8594871b1f641c647d78fae0e323f5c753007a1d3434b4181833206020bdc19902f502d60cf80b4830706640c147dd8b324b3a3a0c74d0e8114b63a8852c8fb71d3c3f547d3834e215a3cfc34b0f3d1dfe1d7877e848b003412240d9833e03623e5c74b26611f26004934c8c5700f431547b1875e4d4a3cdc03d25791e361d78d1a8e7f149c96a473d875e4aba39dcb1924c503060d380c08177069c05d40bf834e02fa1ecc3af07b102f60d380bc82cb068c0b241638346058a225c3b3089506560d08194832306840c846bd8ea61af235dc7530d751ae63a986b887af0ebc1eb43dd875e0f7225cc3b509710f561d783d487ef0ec41fb43f387620fca1fac3b107e912ee1da84ba897b0ed425e44478766111a227c3b3089d047e0d2811e8237069408d444987661122226c3b308991c0e3a88702831f06840c741938342064a396c74d0e7d1b9e3a6873c8b071d3439d450f8e9e1cb2279c3af0f1913be0d2850e89d70d5c2bf44e780be139a274c0891ba50f862fd91e6879721543d843ab871a16ec95c87da86cf0e343ee87da8647061404b42c38bf2125c972426f830a1e920b4c0551695059e25f83c0823b48ac01e87530ea2189444693128113022408e922b02ce00f43a9875102d2174c312888d0ebe4c4a08ec167076a022408e803d0e9a17041d483970586384c70d8e171b5e1cbc2f085dd0c7209bc24d8cf7053605fc13c8b2a85870b0c31c8168858700f43a880890ea605a42e986250c6604742e385c107520e5c137829b0586155c02d8331058e2d1411a42c382d209bc0b3811d0b82126c1da874d07c2009c6e28dcb1b8236cc6af8ceb14922692137c167007a1d4404487530ba6189431183b50b8e17041d483a500ae09bc2ab8331058e4c5400281bd041d09be02b803d0ea202243a985d30c4a188c0b383b50b9612ec98a80050796108a118c8730f9107063978e2a82d3059c1da823082cf2a2413781c10c72059c0b4426f80ae04742e081c10c72126c01e875101121d4c2e986250c4605a4143925d013105a62e085c7038218e42a8811d0936176c1f0832302d2009c27541c1811209bc91585c1023a070425085c707520e7c0b383b300be112c2278555066208e4133803d0ea61d442e585df08ca188c446842282cf170408e84a10b96140c1d585c7072e15441618893115e39540b4816700b60cc417b819502910b0e2e385c10aa2172c2818e4d1196342a137c1c1023a0e5c1d4829b0b8212842e3826f0766017c2278887047509be0e0811d072e0ea414d85c10942172c28182c31ca224bc457826e85870d9c19141c183820ecc118c089007a0fe20e0c11d007a170424d82c3112e02bc0e083ab0b820e5c11842c38b8e17042a8811d0936015c2e5850306460d9c4978e2b02d24bdc198888f05850d9e2e385c10aa2047424d85cb0a061d3c3a6888b06ce11e43e0833117e21f2a1b3ce2709d23872191c11d0f363942044c089174d0a96007800484630cc417b81908383015c143809c815f015c277408d8766113c09e809c81130a9431c805f07660234057811d007a0eac2e585c1072e39547288e431b9608c42ee87f10942344c22584a5090202240c983670a160bdc0e082c8846302bc0468dcb023a394415285c1046212846898481064508c631c805f076600f43f885dc838300f41d483a503d2079c0818231038200121b3c1670ea61d4415488a303b609bc41f86e316dd0c8e2e585c10a061d4c3a88e551c8624bc0b38c1704de305430281db14f505a62e0849b1c564bdc0b442a5815e02346e5811d0b82126c2e58e551c560a9497b836705920bdc2858d570dce13cc59081db15ad0a960468e55054a02bc6e5811d0b82126c2e58503064622bc4978a8d02d2059c0ed833115ad05a62e085c70aa6172c2818e2b1c7224bc0b48d848647172c2e08503023a126c1438e2b125e4bdc54642a5811a0474728416782ce1d443a68aba811b0a943e983230c72017c04683b5023a00f41d585cb0b820ea41d283970bba1fc4250844b094a064c2c1850b05ee00140f381030383070455945838b820e5c1d5819301120ed425c83cd15061d342c188bd0902343c67988b10e5e10045ee45839c7e351c39784f30b0522f62e083970756064c451872f1a1e36046a98dfd02de100450948a38ea21d340498c2d0c062f4a3f8c03d050e08ec0f283310fe10c8e31c80af0b960ea41d28dbb1b8a1cbc04986a51b7a0c8c10880d3084217a491947d3815e0234152811d0b82126c45183b50756172c2e3839f072e0d9c16382c905ee142c25e84b90aae016c3e981950282037c3d948b19a1e13cc66f48af82fe11e467d48a38ea21d342e58dbb1b8a36cc3978479012630b430189d717a51fc601e83ab0b820ea41d28397050e225c11b800505ee06ec0c88219007202523e9c03d07560ea4143809903ca001401c80c086cf0ed401e83ab0b96171c2e083a5072e0cc42ab84bb097a142c17b889703ce07a41628193046248e41b381028b071d342e58093183612046818b6d0d4a108404492331a0d) (q (ReplayFast.packedGroup 6 0x211c2e58b370b822d6424d840f1222109400583af01121d443a6826d1bb637a40618505148d030e6f48911007a1d342e08397008e012428280c300e229a413581e905ee0652061c7530e9a1dec39d8029073e0e5c6778099018601541af83331529141639d8753073e0e5c33a87070ec61cc460e426d895a09cc59b85c116b2126c39d85cb081e2444212803d0ea21d3413681e50a0a372c3828a4684db09dc1368275166e17045ac849b0e7600a4044804700921aa438280c38ea21d343a185c7073e024c616890b128e067c25880b5061614743bc80fb271e0e34089834701861ecc4db46a984e600a43a683a9073e2d946e5867503fa336c12e8da3047e2b7a256c8470b962cdc2e08b590936103c488842500160ebc044863d0ea61d443a7874d0e862cac5928b29164e12b44f686a9008e012446f8937033e0c2c40b882f16020cec1b1836710de1c7a417cde9075e0e7c1cb831d0666089409a87bf130a484466d8065085d205e3a78b290e9a2cac1cf83970e121c1c5808b230e630ccc09f8004895b2cdc2e08b5909360224256440f96b22cdc2e0849b01120fec5a08479081e20fc256cddb1296390a207cb4108f2211c1db8b370b822d6424d8089007a1cc46ed850503ca2dbc0448ddb04da09d4632873b0c7a1d443a687430b960e942568675102e30b4424884b1082210c28c87cf0eb64adc207882f00522d349909367023e2b7c4a3834506160d9a5b7ce4301261cbc71f4731966e17045ac849b0e762d0423c83fb01121cc420288a30cea1c145b2c75307520e7c6f48ca104e6372c0fe8cdb04ba368c11f8ada96830fec59b85c116b2126c7068b411146386c3978e1696831d4c3a78b191672180c0498b3b0e0a386a59ccb190ea61d443a68b390ce62d02423cb370b822d6424d85cb08422d94488884716cf387c70284011be1211e5b28b6716ea11e44238df516de390a423c5cb08422cdc2e08b5909362d944888b5d01121cc4423883e96eb172c2108b370b822d6424d8b65122237b422b8b6296cf172c2108b370b822d6424d8b6512222d9c5b64b738bd619925b6ce1b1c0210047214b678b96108459b85c116b2126c5b289110b661d4c2e38b6716de2db44a5846b026619cc58d4b6d8b96108459b85c116b2126c5b28e0d0e6224445ae8089108f2db44234b6f8b96108459b85c116b2126c5b289110b662d7404484790802252c2828b1316db07f42714b678b9610846f68df508f220fc45187050e752d965ac8b371bf6388c7098e3d08022d941df87e30ff210c472887118e161c440544b6588ae3352271c7530e9e171c1d4839f09c52a865ad8aa115552d8e1d483a5073e0e5c6678cc508024b4a5adcb190ea61d3456d867515bd2c5e2008b94962700f40f288468e631cc458c82a892231d4c3a6891116322c4c3398b1696b3179c1d986310dd92d5e2f585dc9697326471e81f11b812d166c48d971b3a362c1398730966f00f43a9874d166718bc34c4b318c5e1a5a597c631089525262ef8948965b21b43924b2186261c0a58fc2b1017920660cf881b10324d6c9c780b50712044a58ac56f0aad2c4600883d896130d5c1314b0385661aea57ec37d03252be6024831b023d2b966788cf30b9d2b6604e809715af0ac40604abd80323b4255dc01900463a02559c479085d2a9e6a38d4507592a963b987fe9537149408f4a998e421d6c9654a9188aa0f0c546c431151712fc544c53309752a1616e82c694ff17cc2ee4a7d85be0b1a53dc2b504c529ae1da92fc94cf01540a34a5f8322027252ec351055a0eb252cc5f907e9293e2818104949b14ac08d4a458bee2912524d2b70df129160ff81e48fa31f4439c4a43848601b2520c5e5041a106c31349d593aa1ffa41ec75d10791cf620f873c94730f0c25f84ba944b09a41124a2183b622f20d7c2cb035d28763d491f5044523961fd88e4942f134425c4a138bee0a0c4fec20303c927ee1df806d13b31dcc3f349d7a42a10ba4eac75d0441269600584152585250e2fa841307e924ee13b82208e7b002c39e492f8bea24ba49cc01b1cf924be20983f6922b0ebc2f185dc921b04540038050920f483421749018a6610c20e4c1fd03910b9e3e481fd05ce07940f3837707590b9617281d086b716041ad87b291f70c74111485190a223de3ad872091df07e40f248eb86f20652473c0a100d9239643983f491b30af435f4855844606d418e8854919701b4464c7710f7d230614981e4917b07a40f3826903d61d6411048af85ee0b2244fc22103d609a40f24893822a0392447c82310f5222e2f8801107b9221e12184590c9921ce239842e90cf00440e8485f88b210ba42bc69b0d46192a42ac2cb058d213610d88ee811b017404643db875e0f6a378c19d0de103460cd80d0908f02248f148398e8e2dca417c749265116ce04485b2894b01742524829811227ea413c517113d20960058914904302249b948178e964dc23f9c315252d1be63a486f882b7066c0ad41598336056239bc7450e6d1ce63a287388deb1d2437a471f8e8e1c7a05bc19f016d02ce0cf80b28d5f1d2c3574113833a044a087c19d021d04460ce81108e431d1c39047258e8e1c9238ec7470e391c8e3a387228d571d2c35547cf904a1fca3cbc7cf0f2d1dce3e787728fb3205c3ec4795902e1e523b8c8170ee1) (ReplayFast.packedGroup 6 0x2c04277804a82cf2d641c0821d1c3e2ab46ed87310fc637d43a8874f0bce059c3684731809209a43a9874f23ea1fe41108731085d2c9e1c0821d1662179c5934b3196b211cc530936a964f0e04556821d1bb62d6470f804904d21d4c3a78b271657199c332823d08a22752593c5cb043a10841c08aad1bb62d6470f804904d21d3c3a685c10c5e126c7218bd30ffa2f42587c3bf161b482c3db421d955a2d64271821d24562a3a556c63316b21d4c3a785c70bce11ac33249378b8e170425b8550870324dc1c086c31ca924de1c08b591c721d7c49b86331081298601e87530e9a2cc249bc3b5126d294e1da890a8703205c1c049d593aa10ba154c7530e9e0aa433543818702294c10d85cb0c02108454780490e7e0ec42138b590b8e17041d4839f072e0014556862f0532015427183330aae07f453080a4955b086c57f4a8f809200f43a9874d07520e5c14b82950c5e125c34b473f8b9610845ac873e8703294c5ac80490b8e1bdc044863307022a3c11492bf161a11ac5564b0d8bd20f249784a8f96b21d4c3a785c70cd6199c1e3846a94c31d4c3a8874f151e23f43838bb7177618145304a8f8e9e2fbc5868605151e1c2452d4b0d8ea21d3c6298709175d2c0601e83a9072e079c14b4aff96b21d4c3a785c708d62dcc2714a6f8bd21d4c3a783a9073e19ac588825c94db08f40d84a5394da0ec45ac8aff14a61d7c4204a53807a29b402483b115fe179c3008b590ea61d443a785cb0b8e17041d483a5073e0e5c2a88b0117c22f7c53786050666294c979934504321b442ee84df001618bc97e829896032bfc2f38b59009200f43a8874f0b96171c1d4839717e24bcc9a286d10bba137c3178299155a0f3c97e4aff8bce00f4550c6330bb929be3a7874d170e2f943848be294db1b040448b59009209a47138de514da2374388925294db2d64713803d0ea61d342398b31245d103e20786aa948f00f43a9874d07520e5c14b829509221a5a4f6cd57003a344a3ddc3b30b8e0e7c2a781430f7612ea4f5cd9d1b3e20dc6d149b7800a252e01d80968f5b1eb41df4843807a1d4c3a684890d2d1bb666a872f19ad01262f388430c6201241d886ec908701241d8803d10862526319890a928f0ec449bc03d1217179c2ee48f58eb2088a3b1c1b10f561d8c3d44879a42210c2425c7530e9e27aa423c1c3058d1cc611e873090872084420d2f309c51cfe3a9874f0b96171c23584e30e7e19aa41fc03b018120be3ad88149043205c40cce550ebe2c3a40bc3b70ef71b043628ae08ec748448fa843311fa088a061cb010ea61d340618b0c8e7f06e40048949084d1aa6198823a818719cc58340498092030c59b8e13004e3702024cb3716b2030c71180891bc21d443a9803d0092177c31286230b82126c2e383a9073e0e5c9158d9d0d5205fc6858cd524ba097411f809900aa2bfc57b855706662ada354cb37018601249158d9d0bbe2d6471187510ea600f431281eb01120ea41cf825d011237843a9874f0cd611442178cd50fea11d611f92230361030e02485df0ea600f43a8862316b202243a783a9073e087420f80c324560974335873f2681030e02485df0ea600f43a8862316b2087420f80c3004e006c63f40c3966e01242ef8753007a1d4431180c316b2087420f86a90b82126c23a46a988f236bc00c8c888c5b11f423c8cf68a0b02241d483a5073e0e5c23a8505004e3692282c477129604ea23bc27704e633aa23ac4e91042252c70d421d8ea21d4c01e85df0c4a188c04485cb0846083427140c380922d6404483a9073e030c12e8b590092030c6c880891bae2cdc2e0849b03b208fc66441d98ea61d3455040c39c0a48ac0ec4049807a211c1d785e90bba0224423804916b2332459b8e231bae17a42e0849b007a030c32a847504e62d6c6d9821d047e2a546c881e900220b040e8447596b201247158b371c46387c2e0849b0ea61d3c23a8911107e2ce430180930e0a2cea23ac84701860aa61e2934081872d6404480491c0a00f406181e503b3009c6d940c38ea61d3c33580bfa54e2dea024cb37018638f404485c116b2126c01e80491a1605fc05f81d903ca29a44f641d9966e33545ac817f011237842e0849b0e9e1d341d4839f1ca2252c53481fd1b3a097411f8add0e0a2b7a024c2a9166e030c71e8e13011237842e08b5909361d443a787430b8e0e7c038805519aa4b646be850500521aa40ec8047009223847288aff15ee155c316899d175e2ec449e88f308ee11d42b6814d0a3a20620eccde10ea61d442e385c111c22bfc57b855703b22eb2398c4510cd51aa65ac8089166e37843a987510b8e17044708aff15ee155c5d68baf0c062e1a282cb37018601540448e3d1c2617045ac849b007a172c1d483a5072e109464c80c1080a026c0c884ad042e0bdc0f444ad9c7a378401e875303ca2d2c4708a6d15ee29ba207c84510f102fe6858e3d1c26172c1d48425193202fc20288f501423352154cb37018638f442383af0b822d6424d85cb07520e942078d0b02fe00140058011084a0864154440f908e2cdc2e08b59093602641d783a924960302061c847075e2d6459b85c10936172c2078911084a002c061847d163211e467b800509d22d640448b370b8e17041cf839700aa35ac97b8557066614f41928b0484db07f40f240c3895a)))) (q (q (ReplayFast.packedGroup 6 0x1d4c3a8874f0b96171c1d4839f01a606bc1c084691b9e108422a8bc3178a2afc302825f00c229921c0c089137506be06986010ea21d3c2e585c1035e10843af86d1078a140c41483810c82190c5fe43818ea61d3c4148c450c8a2fea0d7c0d3035a022405f89bb0092171c2348dcf08aa0e02069c0bf0c0201243a9874f0b96171c06981af0ebe11a421083810c8619145f443818ea61d3c5e18641178d06be069824125e6367c3618d9281a718042e580d310421082069c0bf01121d443a786d301a606bc3a9860b07021ba45f44381817e02243a8874f0da6034c02483a9073e18143758ac7070229c2375c1af0dd31c1472a460b80921d441d4839f04c62b120d7c0490ea61d443a785cb0b8e170437486dd17b22f9c5f685030c7e1d7c2348bc481a701243a683a9073e034c1c08ac8835b022405f860100921d4c3a8874f0b960ea41cf8e211bae389c3618e1d0ebe4bcc36986d11be2108412f8d91059612fc12081ad1586181456240bf835e02fc1fd86010092171c5b68e1b080a328400583b988de0f620d7c0bf114639540248e4b077200f41d283970c1606bc97c82fb11d21d520d7c0bf076200f445185dd10a6012472583b90ea61d442e381af0c6e3944352875f1131182e05f83fb10a6012472583b9007a0fd4239889d0fee20740d783e10e7e39440f286a50c1506be05f83fb10a611cc44e87f524460ec401e88a30bba395402487510e9e0ea41d2839f072e18ec34686eb25e607ac6d087a3035e1b4a451c0bf16d522762178e2a913311a460348539c5601245a9475580921d4c3a8874f0b8e2df45bb863f08de2d82375c03d074a0e5c06986eb0dd229543aa84ff03ca0bea420ca691a15205e0248b548f83012472547af8dba1cda3d1c04907520e941cf83971c9636841208de88f3723dc40a469f8d3e1e6c6c5824319691e6e12087ae8e7f17041f08287093d1bb636e8e5489c700244e543b98c06024c36e80bf1ca9035671584551c0102fe05f80930e0a02fc3a9874f0b8e170406a85510f4503563a78753017e226401e85dd017e18041fd80d5077218dc044874f0ea622640498049007a171c2e083a9074a1cfc10c83f5093e015c00281b908de1bb406084e28e7f18dc044874f0ea622640498049007a171c2e083a9073e0fd424f8a7900720024133846f0dda138e4878aef00ce30221dcc74f0ea602fc44c803d0bba18041dc83fb01aa01242e383a9073e0e5c31d88dd176e0ccc39f879b04c611bc57784e318111e6e40b8b5c8e7f0ea41d2873f25e6086239fc1210ea61d3c04983fb007a17041cb802907ee0fd427f84970d1a065492d8b3b146a243c1b58593095e01e414f873e89c7138c535800b16ce11645b144e38e9e1d443a98c5901260ea41cb879b017a0a5448781db00ce4b6c5bc43b9817e1d4c3a783b909c61e8e3888c4e89c71d3c3a88753017e0ee462c80930092391c3718c45126e1b421dcc0bf02cf1c1404940bf8092180c05f81671312180c32080490ea21d341d4839f0e0a19e457a4167807a1d443a68089076216cc32088dd0e0a17745de822d15e902fe05f860307f6138c0b385b30c86171c024874f0ea20ee22d9c0491311059e3a8874f00920ea41cf8af302ce16cc606826719a22c4422b8df88b6701242e3846e82cf1d443a786010092171c35281670773303440b846882cf114422a83b902ce0f621dccdfb0e9e1d44579889d009200f41d4839f0bba1b4c31b8381836e097a05fc60307f61804024803d0ea21d3c2e380bf16ce37c423483b1080e32341fb8381181a0ee461a89370e22314a1c0c0491c421d443a786410c7e2b440998707180224dc52b86d482cf0ea41d28994817f1b145e4404996b201247158b59167a01260b380490c5e251a024c167070211cc05f83fb009209a42d983b70f4629bc22887c11082275421787ff0eba089446e8da3047e336a420c77b1bd11f062d9804902ce0ec41c08b590b82127c04882a88f4716cc2f48167007a0ec455045b3955a16ca39fc181016a4d6c3d1473185ee040a2d9cb591081138e1fd87510e9e03543038603152d0e0605f83fb043b00f41fa41678112059c2e985e915fd059e0b38e1b174a059e1c084e314c2059c05f8b59043a4dac200877b25ed087602482690ea61d3c2d98b2b0b660e0402483a9072e02242718a610532059c05f83fb04d20e7c2ed821d047a19541108a6f0f7e2d745b69211086614cc3e0833300aa495210ec5b30702138c5308167017e2d6402482690ea61d3c2e3866b08a2275421787f70ffe2e743ae822508d61cfc11f8731002207340fe88531c7a0874721485387f610144518ca119321cbc64e473f82ce02fc1fd8ccf19b61c4c451473194c2012413489ea8b670e042718a610112059c05f83fb009209a43a8874f0b66376c537845111463784429860318561c146f444e396b2170424d849d0c5e4db21c0c08902ce02fc02482690ea61d3c1d4839f072e0a5c14a862f14c2482433384730122114411e89d50b660ebc12e82a9802200120b3c0bf07f600f43a987510bbe188a05fc1670702139404485e90ea600f43a886230c4a02fc154438182ce0e043af8a86843b20dc71f4167807a172c556821d164e0ec4547816708e6298497283f50e7e109c002804907520e5c14c8b59010a138c57f81fd261e) (q (ReplayFast.packedGroup 6 0x316405487431862145441188590dba1bd21e9c0bf0bc6105470f81f319190bb62f680c317ea02fc02485c708d20bb41e6c67317690bb604980bf0e0a38aa175cd9108f2363a0b3c0bf168617bc1cf83a90092022412f80c317ea1d4c3a782eb08f24bdc2748d8f0482059c054867315dd059e05f80c317ea17840b3936a85d717bc1cf83a90092022412f80bf0b82126c0618bf50b8e0bac5ad873b0c8a4e044a742eb8bde0e7c1d480490112097c05f85c10936030c3a9874f05d61e8c6f48add15b618fc4ea42eb81121c4446e925307a50926134847324a5030e02480c2838f1d4c3a8874f181229dc3028c0c838b01242058e3a837f391c1208d9e81a7207c32540bf81a602fc5b8416b812618fc05440d396d602fe02480bf018716cc72540bf879a02fc12480d301861a942f08d47004a3832061c16b072e0bac1cf8333049202fc024867101861d3c1d4848b07a60a6437482771616190433c8a9c82d70e5c175839f0666071405f86710186034c024803d0e9e1d341d483a5095a0b1c164816b09160bec14c86e903ca09dc0df825f038e2aac55487091aae05bc6c2416b91ba05aa124c1c505d6030c1cf8397079a0ccc124843505da23741e682eb095a1bac0b5c0d302d51bae1cb82eb073e0ccc04980bf0ce2030c06983a909160a643748277109627b2176c0490ea61d3c1d4839f176e2e4432282ed15710926375839705d60e7c1e68333012602fc33880c30ea60ea424588ed05321ba413b884b160e092459a46eb897a034c2e585c10a15071606985d3009217041cb81c50dd61d7c3d381950322153c3aa86428f4f0bac1e687530e9e28d41cf8397066636143848a0a8ebf071405f8671079a17843f646eb85d6030c06980490b820e5c04980a90c7e04cc21a86eb032a06443aaca6b10ca12ea375c09301521904024874d07520e7c13189e4838b0bac06980490e9a17041d4839f072e04840c883330dd6024c0548641038a2792375c39705d60e7c090833301a617040c880bf0ea61d3c3758755146a282c384816a8eab0e5c1cf8121066617040c8874f0d4a05ac3aa85e11bb51d561928705141d1bae1cb82eb073e048419980d30b82064405f867101861d4c1d4848b11da0a64374827713ce27c4192875485d702fc06180d30ea61d442e083970112122c0ca86e9079a1bac6ab8e551b0a05bc17587550dba28ca3aac0491c961a94275c5e11c850bae05f80890186122c37480d30dd6355c1e68d8502de012472585c1072e06543a6809301524d3c320813313ca10d427582eb12d91bae2d986c1017e0224061848b0dd2034c6a983cd1b0205bc2e08397032a1d4c3a785e10dd638fc3528a34879b174c1e686428dd702fc2f086c11c7e059e35281668dd301246838d131a1e1cbc04986a50bc2340a0e2c25f038a0b1a05fc0c30ba60f3432180d30b9617041cf83970dd21bac199875509120b1c28580be8eab0ea41cf804904c60e5c19985c10322353c6be8de1177205bc57b89da8dd7174c044884317e91ba606185d30dd20224421848b1a151ba62e983cd0c86030c06980490b9617041d4839f072e0ccc1318bf5092212246718cef19ee341c6898ca50a160c9445882431569190e02e854f08990f362e38049018610d425d83cd08e1182e3838a1085db17bc12f42eb80920ea41cf839705da0cca061c5d30baa0e7c1cb84a501860ccc02f82eb08950bb613385d30be20bb2175c5d50092171c00283d108e1030e2f680c2835b017c11c40c38ba6030c0d684ad00be112c17682ea895b23746f443d3809237746f088ed012617843528dda835b030c06985c1072e174c2ea84a503221fac024803d07520e941cf821b15ee0b1c16481ad05f60fd4256860b053209b41e9460b8baa01644db44ad8ba61fac01e85cb07520e5c213861903ca0a6402c80c1012d06b62e985d5094a086c3f58af701a606b21e9c25f03b2071e10d80490f460c946bc82411ab506b62e581ad0bc210820d6c5d5009206b452b85d30fd601242e383a9072e11c4225800100b20a6405e81d9009e06fc34f41ad872e174c3f580490b96171c1d483a5073e4a1c23882630896016414c81d9035a1a7a061c3970ba61fac02485c70752071c06183d304360a6402c847108950f4e2f7897505d7174c02483a9073e017c1338238838f174c3f58bf4835f017c11d40c3952a030a069c5ed0ba606bc01e92f9011201242e384710896016406941af835e071a119c6430c822e4a0e3c5d5097a12e4221800507a6175425e8443007a00142a785cb0b820e5c2f081c709160fdc0c98427007e04120e3c4b90d9e12f42a7839f072e022419982c6835f17b40d782cb09fe022427084730ba6012401e87530e9a172c1cf83970bc21b3c2f784210976153c19982c905ee291c175869904662d1434f81b50f4e1fa45ce83e7004e2c4c6dd8dc1258e36f20d7c4ff01120e7c1cb82c7058a0ccc080805d0f75034e2e985d5007a0e7c1cb84a525f20ccc16382c9017e0bdc07f85ed0bc20ea41cb85d30fd60a642e5842105d6496c02980d2835b174c3f585cb0bca06fc0e3842100a2034e5ae8911095902fe36784b880c3018405f875f102d02fe044804900c202fc3a8874f1bf21b4425f83c10fce491497987510e9e1b4c16580491b321a7c0da4061835a022405f86010092) (ReplayFast.packedGroup 6 0xbae01980611c1a2d0c3a9874d26d611ec34e82931a050a76019808900920ea41cf8011053a098c4e5429d802200cc02485cb0b8e10941dc41d9806601840448ddb25e607120d5c08916860ea41d2839f072e06ac6d292f302fb01246de80330ea600f43a8862307f618940f583a9074a36241078241083e05f46d541ab80661d4c01e87510c4a1d34915811d03b21a74134829303b60e0404481ab0f461b040df41ab81120e7c1d4804904be2d0c14e80490ea61d3c3a689d515b62b7c56e863f03550a765a1803d117a363c23d8ce683b302241cf83a9009248ac12f8033023a1d4c01e87510c4a2d0c1c0829d122e0f441758241144207621e8c033111a384c00d8c98853b00cc3a9803d0ea248ac08e8381168602241cf83a90092097c31281eb0e9e0a747228d9d04822b6c56e81b10c7e0d1214ecb430066223408e838100920a7464a801b1c1d0a76019811d076e48ac3a88753007a18940f58089053a1ea420483d11b1d10269158033111a1d4c01e87510c4a07ac00d8c7b07a309040d8429d873e0ea4024825f23ea1fe4217843308b2114c14e88fd0f462d6c110429d844a088c14e873b0482200a1e6c9cd14a203c449543c7804a2a9a191c9d50c7e2c920dfc049037d0c2610d8477108108760249246838f015419141c19762048c4e140bf80b60522019c033017e2d0a06ac5570975030e06a8c06814b1d4c3a7898a806700cc2f683d2806702fc02485c708de04cc1cf83a90bde099c3a7803309d6178471d8d97199e091c3828ad2806701241cf83a90bde099c05f85c708de00cc3a98751074a0e5c30081c10186392c6d08cdb014a091c1f08acf15a2084451f41c18c0201241cf83a904ce1d3c1d281c715a608441f0869e818702fc02485c708de1c1409940a58ba61d4c3a6803d00661a64134869708e601247258de919b6090c4ea40338bde030c01986190b961f7c1cf83a90092070412f80c300660e9430c821900820fec0f580bf0baa105410e80a50d3e4bf41e6421d8092388c7228d9d1bf63784120817d88aa2e52052c0bf038200cc0618619074a0ea410c841506120fec0f585c70b82155c1cb839f06660ea4024825f074a1a7c0528bb302fa08747008b53172a368210ec0490e5e4cfc5c641c1818600cc1d283a90c3208640208309017e01242e385c10112087405281c100ae016c24f8557176623c40be847d078e298c4e443c780921d4c3a78b53129a392a0bec04902fa38aa0e0c5d50009030e01980c303760872061c5ef017e01242e39381009202fc0618e211c46178470f86a503820f1c66443cd8b820ea41cb849f053207621e3c049017e388422f85ed1be1030e2f080c2868b10bc90887aa85db488c0d941ab8ffa392a061c0bf0066012401e87530b8e0ea41d285ed0bde11a4108821d018606ac6ee8e451b3237e434f8cd1117a115c8f08133153e19d456741ab8bde17b41768d9d035637ea176c3450d4a0bb21a2c5ef0bda365c0d58df485db0ea41d285ef017e171c02485ed08d208741cf8397079a07020d5c5ef017e171c02485ed08d211543a8874f03561b541658bf5026600cc0f581b30f561ea4908881f05da1a94339842d0e22390a176c1c1047a192a0d5c03307520e942f7821103d612fc10e80c3035636746f0824116fe47ea0d5c5ed0bde087425f8455017e171c02484690356070210ec3a9009222520e0c03307520e9410880490ea6030c34f8ace835702fc2e380490bda11a422a81330ce6241c8fd41678ff210ba06ac7510e9e30343208ad0818702fc2e985c10112087424f873f0153015c11b4033818603540198bf50d4a070422a85e10bda37d2019cbf5035602a406a80c30d4a0bb40b387510e9e00cc1848bf7181a0fa45fe86e30bc238fa184c0bf0092171c1e38468806706ac0548bf501aa19d417680bf00921d4c3a8874f0b8e170425180331856303454b8b3f17da127c23483d10116013c99c8912806706ac05f80490e9e171c0199381178d00ce5fa80c301aa1a940d580a90cea1a9c176816707be02fc28c80330f9e21642f680bf00921d3c2e3846914ee0c2437c403380921d3c2e385c1081210341db846917ee2c7453b849f011600cc48140d5817e1d3c3a981ab0152030c5fa80490b8e17b42348c0914e61cbc06a41ab817e171c02485ed08d2030c5fa85e103561a9431f858d026506ae04985e1017e171c02485ed08d2030c2f78bf50ea61d442c687051c0203546d18c0714ea06ac30483be8383030c5fa80bf1c4e178470f86a50382024a176c5ed17ea02fc02487530e9e171c23482ed02660d143398c0885db0bb41e9c0c307520e941cf8397079b115422c92d2868b2fd406180bf0b8e012423483cd012617bc2f082ed08fa2c642398167007a1d4c3a88a75180e2c6c1fa83fb07a60d1436e8d9e868b02fc2e3804908d21d4c3a88c070126172c2e083a9073e07bc0d583bf15ca36ac143825f1b9e090456741ab86121f8c40f864b0e0a1b741a281ab16921b3c5fc85650a2a1c843f286f487a702fc2e3804908d21d4c3a88c0701261b7471f42ed97ea11cc0b380c30bde02fc01e87530e9e318c6c882ed015219cc2c78a9307ea0fec1e98df10ea61d3c05f85c7009211a4604845b08ba1d4462c8309081612fc36783c1169e1f8c0d5881f0c91102e3a787510ea6))) (q (ReplayFast.packedGroup 6 0x249a1d4c01b004e3ac21d2c5fd07e90e7e2eb85d10d7a199a1cbc51f0703167c08e437b8d3223640f240bb86e6167409e81908153030405d82b101510d76291870281fb147c07e43458a0e135408d432386a24a9217ec5af0b6a16dc38483631531092e1ae82fd2595056e2b6875b24f21f0c391815b064a092a184c5a105d50c0604d80990b4604041bc805503210bae1bd86e685cf18e411d823706960adc13342a988ca2cba14ec24314862324110425186aa143a119c5f30d621a6a10fc5750af612ea10ec5710aee12ea019c03314b9076601982e6838b00cc3e341bf80661df209dc0330fe5047601985ce814b00cc1d6408f84a208da024c033046e07940f48251061e0eb2020c1c1145d00f609289a28067047446e86c50e221b0402083b30066012401e87510e9e0ea41cf8e4715c2023c36892f30bba0b2c25f8d9f0c6a18e47268de504be09040da87ab0f52495c8fa83c3043e11445ad84410149047602083b30066012401e87530ea20ea41cf8e4b023a390c72a92f30bba18d431c8e510f46097c33b411d903206fc70d8033023a04ea0dfc0330ea600f43a8862307f618940f5874f25e6139436886d31b46380425f82cb018724141e040618916113a020c0610082214a049c36d0e710186979809300c201243a987510b8e0ea41cf846f04ce030a049c09300821bb20d5c9af1436048c5c7417f84662e420bec95313c2049c4ed416b896e154a0b3c07b00f22752099c63f12f9024e2e3804900c211bc09940618f8201062d981670126171c024804100c2139423481330e5e00cc3a9803d0ea2188c20d8c9d003237120b3c0930b8e0124020806109ca11a4099872f2456059c6cf413382d604ca052c7530e9e02945668ae90c7e2b9a0b3c04100c213940198753007a1d4431183fb0c4a07ac5398dfd077e1f9c92281b30596023a052c23d0ea61d3c8f480a48127010403080330ea600f43a886230c4a106c1d483a525e6083c360809307c23932049cb430b66059c22a86c125e6171c024804100c21394234874f07520e7c12f809315a606fc37b41678d82018402084e51bf9024e03092f30ea21d4c01e80330752188c0208b430b6611542e3804909ca11a4099870707f61d3c1cf825f014a1b4425f8937077a4b943f1847302cd023e01991f880c316cc0308041011e1d5c024803309662d0c1d8803d0ea61d3c2e386c11bca2b841db84550bba11a409986371c9a1a943828c08811f2fac047806113561b1402083b1006600f49408e30811f1c442e385c10aa201243a9874f0d8a38bc35280930e0a313a030c71100c22d0c21887ff0eba1b0446e821d044501865a183010b650106019806100822bea044c325044901060208765011d01065a1808f02fe01040be80330ea600f43a8829d0b8e17042ab8625041a0224470874f0e9a06ac19284f08357006463b417f811e074c0448b430ea61d342e083a9072e127414a869d02fe06ac2828de0808302241cf83a90092097c04781d3006601845a1803d0ea61d442e383a500e201040e286250c460aa41078029083e11a41e9869f153e23440998acf054219d425887b502ae02d20e2c041011200cc03087530e9a376c0e281d908e61a749b541d98066018472180891bb62d0c46e81d925190106047803300c202245a1804904d201041758ddb1c76071472189d5060311543bd42eb8066012401e87530ea2189401381eb1c1e13a46c78e1b04821d8a020c08f03a60ea40448397052e00cc0308b43007a1d4c3a8874d0b8e17041d284730d2e176c17585510602238402a8005061218943118041041d0c262e085cb0a0602241cf83a90092097c6ed81c51c5a390c525853715c50bae0448269006601845a182eb1bb6071472181d904421efc388887885d7023c0e98089006600f43a987510b8e17041d483a50c4a188c107804114d623842ab82ea860300cc03085c70b82154454382eb81120e7c1d4804904be023c0e98b43006600f43a987510e9e1d0c2e383a50c4a188c154820f0c56107c23483d30d3e23444998acd02662ac45688ad3159e067c25382ab0a3a0c2c2c2856106c60cec1d542a9806600f43a9875107520e943128623008e083a14ec02709d106ae04481d307520e5c14a80490ea61d3c1848027164a2ca47078641064505fe5a1862d02fe342a0bec055006600f43a987510b961894311820d08460ebc154408f811e0bac3a88753007a00cc14e862503d606ac2398b430092372c9158da316a60d140d8408f85d600cc3a9803d0ea20a7431186250b8206ac24e808900920ea41cf808f2456047492e825f075e05f402a8301000905f602485c708de2d0c3a785c1073e0e5c199855725b21e645c68aed1701023e0198753007a1d4414e86230c4a17040d5849d01122d0c02485cb07520e941cf83971b4a05f4106925d08460ebc008800504c6023c048805510990bae14e808900920ea41d2839f072e0bac5518da485d70224024922b0d3d0a760d5803300c236ec01980610b82126c24e803d052607a470683a9074a0e7c1cb82f7078d07660248e3b1686116466741ab806601840d58dbb03b20bac14e80490066018471d80891686171c1d4839f08d237d422a826315950a7617581d9009200cc0308e3b01121d4c3a785c707520e7c14e825f15ba2b6c31f846f1595) (q (ReplayFast.packedGroup 6 0x29560d083030d9627e2523c1a110de1b1c52a4a218342068c531458f8342270409182cf0346163c4e98a2114c1219618382a7005e0e3443280fb148d28864948307034e068409188bf054e00bc19c8197074e1d141b1886506ce0e340a6887d01f602dc2d684b10e7228ac33886ba8b1f06844e0812312520b3c510858f06160c0c51689f9139628ac39ac1a10346048c4f8896d034e22fc25883390b9a0e8c0cb86c90e06273451786011ca61c84435886d108a208c39a87f28b1f06840d1858f14c70d8c530c9f112d9295e2e183950e59270e1ce85c90a1d223e1d386850d75163e4e081231442069c0d088bf059e065c0d1839d0b920e9c4e1829f055627bc51586bb14a219c43438685142a287c4b684af0b1e143c39c89cd111d270e4e081230342270c4fc8929034e22fc0cb8a2106724e349c7836710de295c3668a5d144d270e0cb89c10246288419c938d271e24a406289c302252976063802b0225295e4e0833902460b3c0d089cd14ab1c845174a51874e187c35f4a4f806212bc525c113148f053405b4a2183421d2c3a48a2b139628b24e1c9c10342048c49481a7005622fa432c02f054e219408949c18b920e740d189c10a1e270a4e0c1a1034625941b08929067628844e0830b0a3a291a524c6710e59291e3a381a3034e22b40d08965059e170c0cb83a7072a3924373896d0b26291c30086bf137e0aac35287d0948f068c3a381a7115a065c52389bf05564b9a523c1a1034625942c983a70d7619c439c8a4910ed288649485cd074628843814a3f8d9626e2510c2cf1c92068c0d388ad034228844df863f0c8206ac4bd8a33193e00c401789a70c4225ca519c5c91466107c2384a33834e0e741d381a500a608341334a218346069c45681a51396186c4b989fb80a600bc64f49f18b860e5437342cf8b860e5437382ce93db069c0d088b50556282a4d0c1a10346283409289a0807b06840d1803c923706840d181a51236049449149eb81b2053408749e59382048c51649cd824615b451749298342068c0d28929024624724e5c3a70c3a1afa167c1a1034625b42e4839d0a1e27244dd82ce939306840d187150e1201024ddc1a103461c1c01ec03d141d26de6b689ab995e11646bb49a381960f0a4cac32b058d262e11f81b0833f066c0cf806a93130a1c0f249818aea4b624bec1010b4606422edc6390bb525d615b80c089b7135c26d811c929f1194226494d8c6e0a3411d4947947a145452c4945a47e088a49bc359055a0972495c39b072604f419946818d021af2493c41507ed231600088c4922f002453c49138a9e12f2488c28b04fe0292487c6d106321b62483c2c7061a0b22482c5bf25ca26041f94903847a0c7411c44e986de07442749306872f087425e8397097523f631a844e91ef0aa42cc844c91e317342e181a1034a293a476c247036123a60268009042123863618d0c91bb172448a85dd0bbe11c2468c1a70342025a464c5cd034e0694025805300161082460c1a7034222f62458096916334443608d0c9147360c3608d7e9143371c3608dc2913b1c3432648999c521b04712489598e207b46974789834206943c4488d85be1b6243cce370d8238ca432d38f2719214e1a38720909b17342e185fd0a15212e06380c50185210e0138cc29083101c2008c8690530c440f34821862a0c340f3416b8ade165c0b548198656029240bc5750f65099620d83f484c309841cd82649007177c53f47fd88ae27ea3f9c2ab09621ed23f6c6850e591436185851d02224e1405a45098a1a16fc28447eb8a42140a3f2c30f055e076c10b46f586161bd23efc01f002a3aba3e7c7df059206360c68373032613f43e747df86f212b40c987cf8b3a12f23e3c5d70f8707a40f382c505920dc4157831505b602923e0c5270a3e0fda3ddc5fd0ab2155c2cc84fb25c91e9e2de849e84b3096c12c80a48f470164245844a8d3b4b94184869c8f3317f41d292e50f2f1484213477d8bf623023bdc6350922112a17cc2f903d11d962cc84a08ec707f400485e50bee29140e784e30ebf079c1bb830d00651d5e21383f68eab15cc2874753837a07923a8c23700021d440f2437b8bf60dea3a8c5d103991d3e5ce882c8e9b0ac404580bc8e870954238473f8b361b9a39dc63906ee0dbc0d747318b4a0baa388c6970d420acc35f46f78c72176c27383f525ca14562cb85148ddb1a9432546eb88ae0efa374c5a315f91a9e31b82368d3f115c48383c28cf318e40d6823706e20abc05246778af61eca333c7731065192628f850a8c8b1e5c3ff462d801207f4304462b8bf60a4c0f446198aee0472304c1cd06a2073a2edc05f0895173e27181fd0ba2079a0e4c0090391010e021811e8b97169439645c788060efa2e0c20503c516de2fe81e889d713ac05745b384760d2c11b458d840e079228cc2bf0179145629081c48a0b11f4219446388c6104408e44f180be18e42fe81af09d7079411b836f09d30c3c22e44e58476117411b44ad86f204042d18194835b18e40d64477813e026222ec2b50696029222dc1e503c6175c1b7823a88a734bc6388409834e06940048408881b06840d28730881706840d18331028110260fe804a87c3069c0d083d087a700340d181a5251d0f461438094878f0fec02943b9801e03921d6c1a7034206944a288a100f6) (ReplayFast.packedGroup 6 0x7d613481a10346051405b8d831aee05d40b986410c7e069c1ce85c9074e282444188b51402276c38381711422280c0bcc68f0d1217742f685ef08d206bc12f41758342068c0a280b71b0617241ce850f145e1c5c507417184d2069c0d0847302e105ce05b81a1034605140d3839d0b920e9c2878d8302ea1aec0bc8a2f141e230c38a8a3b111e1a0c0b9817113e505e60d080b7034605146c185c3072a05e450487070dce28420bcc5c303420e5438787090dce28c20baca0b14561c3c51a417383421a0c4e18a2282e3026c03e8ce0821f33d40138ce8816f05cc0d1810f016e04a40d381a1024e22940b8896709620aac3a581a512320b3c0cb89c312d6158419d872110da208c28b851d12c225a436589f112ae25b418182fc82e7043c0d081a303ed05c608780b7024e04a40d081a3074e1aec0b885870b0a25b4341895e82e3043c05b8129024e05cc0b881a10346270c4b5833b0ac21d1c16781970f3505ce0d081a50346246428d851d12b605e44b44171816e06840878129024e068c1d386bb138625ac19d87470ce2069c45281a512320b3c0cb85ad094e12bc4af895b02ea1a1c0bc896d12aa25a41b1829f06161f4205bc10f059e069c0d0819703460e742e483a7123605cc4ac88b503ea02dc4d0830b02e216b425884a71416280c35d81750d0e143c338896d13ce00f41b5829f068e1f420b8c1a102e6043c48d81a312b202dc4d0851d03ea158c0cb817112da161c0ddc82310b21b7437a41718b860e5439681f5021e246c05b89a10a3a06840d1817312b2158c0cb81bb1046216418583a702e21afc30086f882e306840b98341140619c40fa810f123602dc4d0851d034625642b18197037616ec3c787671026201441188490616069c45a88830b9a0e8c1d38a0b13da05c43da8a4f038218144ff8029139e086421384250be20f7c2fc848500fa279c34585dc868319c40fa810f123602dc4d0851d0342068c0b989590ac6065c0dd85bb0f1e1d9c41188490616069c45a88830b9a0e8c1d381750d121a3c50589ed02e21ed4527860513fe273c0e08029043249f421341c18f1e1d9c52541bb821e02dc4d081a1034605cc44182cf073a17241d385350b0a280c0ba8a0b02e2295c34486950d1e143c7248e291c8200f432081af0c0a05f42ee89cf0376097a0b8c60102e60684087891b016e268428e830b034625642b182cf138600f41a3817082eb0e9c34186ba816f07d40d08173021e068c0e080b702ea07de2c38a6083eb06840d1874514c102de0d081730346043c48d85cd0746145c288851b140a281c4ff89f112da0d04381817913da068450581c1034e22d42e1839d074e0e543008621139e00bc18380b70ef203ec1e5884903ea07dc3da81d3035219c433a867313ce280c14b83e90936099c0d643418342069c45a81a312b217240329337140105e61d38178838306840d388b5074e12c42578a0b13fe05e630d86be82eb043c0d081a302e625642b18197104616ec436878f021e06840d1817312b2158c48d82cf0342069c45a81a312b2214c50786c70d9228144fb830314b905ce1ce85c90a1e05cc0d381a3021e04944548175133e12c40d089f112da1d142c4891b059e065c01e85611c92393c320863f0d4a25dc4cc8e4102f22684185851d266505e60d381a3115228cc64f8031005e265c310896e82e7069c0d1810f024a22a40ba899f096206844f8896d0e8a05cc2c4891b059e065c1ce85c90ce21ce443d850f007a1584411851d134221d43ad887b032e068c2b0872110460d0428b898d0d96266a0bac1a1034627c44b68173034e043c09288a90b12246c16783a7034a1aec35f86710c021ce443b92b702ea26844e5861b13f625ba0bac30b0a3a1be20b9c1a303422992087c1a10346163c504810f175a05cc1b6836912da223c58241738346163c4ce81a114120e9c0878bad0d76270c0e083470ada19c40d2893d0b6a2ebc28e830b1382069c47982cf032e05cc4b685930e7221ec43e882306ce129c14f8b990d0e2c120b9c3a70d76069c47981a11412065c4478683160a2e6414f8591094e0eaa049c593012505c642886f8821f06942c7893d0b6a2ebc4e081a3133a069c47981a11412065c1ce85c902e2143c0e040d982e612c415583ab071a05440aa80fb26ea03640b7810e82e70aac0b9417185561474185834702e205ce0bc817702e60e3407d937513d505c61a3856d09620aac28e830b075616ec0ba81710ece03640a686f08b6b27042c781a5127a068c0d388f3034228241678a630b6a0c1c1818a5b168e272c4f88bad12da12c42c981a5127a068c4ce81a11412065c36586c9174207042b385170f3527061678c688b6b163c5348a630b6a069449e81a3133a069c47981a114120b3c0cb838d25964dd43ad8a5114b600bc41389c1174129462c78a6914c616d40d388f3059e272c52884b1175929a60d08a09034629961b68a6094c7068c2c7899d0342282419f8347168e1b240e04a51834a24f40d1899d034228240cb838d25964dd43ad89c11742159c28b80c7075605cc0874a2da6ea03ec28d8a4e93831b1c0e0856d0e4116d60d388f3054e0aac52d89cb1759163e16781a70342065c49489c102460ce445f858f0b6a16bc28b851b0a3a289c50a8a2d1442291c52a8367054e0aac4e98a511455)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x287a0adc1a703420f2c0688123117e0ce449480b70c7a068c32d865902fa286c031824d02ba212c230414f80e206841e580d10246170c0d183950ce2120c50f84a107d228a42c5872d12d902ce0cb80d106724b2c06c836710de1f5c422935b034e06841e58123117e02dc31e85c303460e541c580b30b52018c032817d0356198c32e80410b221c8c0fa8a4902e503660d381a10796034409188bf067202dc31e81a3095612c40d585910cb21974020817d00c6056a068c3cb016e069c0d0819703460e9c0d28889141224f4479814f01a20cfc24287490a3a179c4f8896d06da03645d683430c021af4317854117321a042ee4541832e0f2c0d08a09034e23cc0d2893d067e12143a4851d01a2053c0d180b713e225b41b680d9175a164c31e84a700f60e2c1518ab70cb601042b6882316590e2e3eb83ab26b6055405943438e9218f441c86f91762216c32d836705462ada19fc3cb14d203440a781a711e6069449e81a1141202dc31e8197034627c44b68745067e2eb415580d906ce16bc28b886f17421c943638bb0867f06840d183cb13e215044b640d1829e069c47981a5127a068450483cb016e18f40cb81a307160c2c1818485168e27c44b685930d921b2c0208ba10ada145c063872501a221b4031806510462adc0d584b10cba2eb20a7c3cb016e0e141c3834302a60cfc0a78347156e2d1c5d8865b175a18fc0d388f30962069449e93870a2e14745d086cb090918fe55b80b70ca62d1c0d388f3034a24f444483a3074e00a4017803114b62e1c305c1b70c2a08622e5c725095620ba117c2ab096208ba2dac1a3034e22b44ce83cb016e0a8c155897b0cb6164229ac659137502b60d081a3079616d4064812513e225b42c38745034e22d42b1891b032e069436386c901ce28144fb8517018e0c0c05640c9879616d448d80b70c7a069c0d0819703460694454895913e216244b687450a6a1b1c36480e7133626342ae851706060324056cd2b0a76131440692b3194e1e3c40a80ad022514d60d081a312b20db42c481a71152246c2e683a3034a00f44dd85610e3a218c4358871108a1ce433887030c021f2c4cf861d0c3614d44b745b5816e0f2c31e85cd0746069c0d081a3034a049c09488a5123227c44b687150b0e0d8c2da896b06761c7c431886b10e2211439c86710e0618043e589670c3a186c29a89508b6b06840d281a312321b1c36480e712c2255c2d6c0c91a5516460d081a3137e048c51540358342068c1e585c3072a1b9c4b685cd07461c0c49480b7034e0694358861d0c36014c2c7851b005e00d447c458f8342068c4b9812313a515062e683a30e06069c47981a5127a02dc358861d0c36296c29ac053005e146e64f8c9b0e5e325a288c62f121512161e58485175d01061e581a103460102242c1a103462792234c5f312290f2e0d081a3028a228a1b5c1a70342287c484807916450d0631786b10be61a62167c62f1005097e24888fc83ef0e9c1ca82950bf60a620fac2ab0d5506061da82c90bba12f417b884c82e31f3419340b78342068c0a280b702e207dc1d3839d04c635dc6b08caf0486069c46788d5034e0e742e4850f1b061c3c46b4171816e06840d1814503ee05c40c089ab1ada07d402c82ce83eb11441ce85c9072a113422486350a1e360c2e58d611aee069c0d1839d074e32bc131806504861da44bd870712fd06060d081a3028a02dc6bb81f71ac207d42e4825f08de07dc1ce83a704c6097c0d081a3028a02dc6bb81f71ac205c42e4847106d606041e582cf04461edc41581a5068224c21e5c1a51262002c1e48c7500622aba1b5cd61034a24d4167836b04421edc41583cb00160f2463a803115810f2e0d2893506830d040158c74868301640d381a511a20134248864b083e35ec3528d72859f01cc670418182e216241b084290342068c0a280b71aee07dc6b082cf19c206043d088110682499c1b5c059034e06841b4c26901290d062b0870f0a810b3e05b81a1034605140fb8d6102e235dc03c82210f6e20ac326870f059d0bf610681cc859f06840d181451b05097e05b81a1034605140fb839d074e098c5668ab1073a17242878d830e1e2b4a0fbc1a10346051405b8d830342068c0a280b703ee26dc12f85c9073a143c1a082cf04be06840d18145016e07dc4db85c3072a0bf21a0c5c3072a2e4c17ec6e716d21c1c3848b8e859f1c5c601425f83ee172423741f78342068c0a280b709ce017c31c844d03ee35dc6bd8451035a08f431c81af04d211cc1d985c304be357414384a10bfa17742f08d730d4a4b1c3a7864a84bf0e9c31c81af00be0e540e9829b1182009c6b441f78c72017c2268451035a08f40d784e7076606840d18145016e1a4c24482891ad235742ee85ef0bda17846ac8d651ae607bc58b41f5848632ba0bcc2df03a105d623e827713a905c605b81a1034605142e183951b0605d40b8872d02e705cc3878709146105ce3058a0882e306840d18145016e360c6bb817502e6190431f839d0b920e9c0b881f51412220c50089db13ce1c1c0bc8a1083eb06841ce85c9074e1c3c3848885143627844f78a3102f31a4434586950bba17b42f7846909ce097a0b8c1a10346051405b8d831aee05d40b986410c7e069c1ce85c9074e09a40fa870f0e12221445f8a1b13c228c40b88179143d) (ReplayFast.packedGroup 6 0x25b42c381a7116a158c017891b0a3a1d240cb802b095606ea015c0290796024c09281a113fe068c05b85e7110627c44b685870ac600bc48d830b0a3a1d2431e85cd074e280401580a7076e00d43278659007a20e4300842125061af201ac1a1034e22d40cb8a0b13da12c401a40a78342068c1e580b70052024c09289f112da069c45a8563005e246c185851d07460e741d38395014e28141e28dff1376198c0be806325a5029e0638113098e4acc3c3402b8342069c01588b481270f2c014891b034e068c454802b0342068c1e580b713e225b401489590b12069c454802f12360c2c28e87490c7a065c05680b3133e024c1c382a312ee197432d89990b9600f2049c1a3032e246c0d388a9034225642c480b3133e0db405384ab012614d44cc40b3855612c405340ad8342068c4ac83cb016e27c44b6836d0052069c454891b005e1d240cb85610abe1574056803d1332266c4cf86630d9a0aac4bb898d067a03b40a740ad834615842af803d0cb22662053c0a70b7602ae3b380b48127069c0d188a90c7a065c2d884ab1332197432c92eb007a0d9c4378722808300c42578035838216ea017c02f00520f2c01a81250342049c5068563016e18f40d183a713e202b44b6803d0b0e26ec1a3872510c621c4020838313da1ce430e86710d79010601a83cb0052049c09281a1141a02b401e83470ac602dc31e872510d6211401781a7116a17341d187030c02187402086af141500be01483cb006a04940d08127141a069449181a7116a158c05b863d139e0c1c01780ad007a0d1c3928869271e4a744138a050d9627dc06282cc808312c42578a0b0c3627fa01ac029079603240d081a3134204a44b44029879617341d181a7034600d44ce88ad01260a9c15589730b2200a4242861d0e0500a601a80930796068c4ce81a7115a0aac2c88029054e25cc14f8987071206844b281a5123a0e8c1ca851d0082044407580ef25ba264a020c035012616d402081a3034e22b4151897b016e0f2c4ce82ab0b2219744d78569070e18f43c3875b01b21c8a053c16f02ee4d7c08840298346069c45682a712e60a7c4c381a5123a0e8c1d38029006202ac05389a70c3e085c35e82931945024e0d081a3006a25940d2891d034e22b44ce8881079602dc1d183a7012603440b780f1070a0cdc19a897b131e194c36484850a3a02cc0888029005e00c44b9860b134d02ce05b81a3006a024c0688071034225940d388ad00f2261c03d89b5024626740788335131e1b2424283cb066e25ec32d859112da05440bb80b306c218f43c2878b10e221140ad86af0c0a163a0a7c51d06161f52078c151034600d40d08965012626741b081a5123a065c07884850e920c2c9c692b7029d056e0d183a7072a1cdc39c86e50ce2264c0ed829a82a3068c01a81a1079605444ce40d1834600d44ce83cb034203440a8c9f10e2625b2068c1a3006a069448e81a7115a00ac068414f834a068c01a891d01e2121428e81a1079627c437a86dd12d903c60d281a3006a247436486c7131e26e407385ac81a3024c05981a3006a26740d0896506c2069c4568197016a03ec078848501a21b244c78c69066a0e32078c1a3034e00d445680b3016a03ec049899d034225941b081a5123a02dc2e685c30746065c1ca8749061614341c680eb01de03c419b8993137a25ec17d85070ca6197c0c040d1834a068c01a891d06061b244c740938166068c01a81a7115a024c0a780d10169053e0d281a3123a069c01588ac81a303640d18035133a010419d80b70c7a053c3bb409393e206840d183cb12da034406c8035008215944dc8569035625940d388ad110202dc2e685c30b920e9c1ca807102de01e403d8d55130e26d404984a10532127c3c481ad0452119426f8cd9014202c428d4093806a068c0d08965034e22b403d89b500f2261c1e589f112da0364059899d016e18f433886870126103c2c8414f8eb61c7a091c69514ad034602080d101b3170c1ca81a103460f2c0208035133a1c24373896c81a3068c01a899d06761d1c05981a112ca0d840d2891d079602dc31e81970e4621b4437836706160c0c242898f13e225b42c988230a2e28fa059c1a3006a26740d0896506c2069448e81a7115a22041e580b70c7a065c1d385b90b6212ac25884a7035616444da865d0c9e196402092eb01661c8c4378367060e0c2c4b984850c3a1a0448540b38796170c0d081a3072a1c244b686830e5900d61e580d101660364510803481b3069c0d083cb01a2048c45f80b70e961d1c2c88a2f0cb2286c0328c608167069c0d083cb01a2048c45f85c3072a0a7c15589ef0b221fb40d381a10796034409188bf0556164405b81a3054605f432e8a1b00ca196c020817319b100d60d083cb01a2048c19c8929032e068c01a85af0a2e1474513848513e229544b68367148e1b1c4e4403583420f2c06881231252068c059830b060612144fc89f112da1b244e480350e6a1642059c1a703420f2c0688123117e0ce449480b70c7a17340cb81a30fae0d9c965838d0f8a2004422886f24f24dd45168a1501b22194059814f075627342b581510ace06ac0898a270cb200a41e28591084e1804117414f8796034409181a113a628540d388bf067202dc31e83a70b52053c35585910c3e1af40ad80410e4605cc341868515d6)) (q (ReplayFast.packedGroup 6 0x179c049437b86120dea41cc471089120be12a82448ea7122451e44eb83961d4c0e641af835e13aa3afc5e50ebd209e1d880b0904718cc05748198012073a408c057047113ae02b84ea85cb016424582e48fb7049420d8207000e1f6a402c3b326dd200e24592e49003007c7b6440b8596102a314c629057a1aea3afc5f70ebd1fb631886350d751f962fb820713111f7e29c84328fb707943a6804e8f2f16842c145498c621522023c4970586011c3cb83f48faf175c11b827f073d1ac635886268fab09c47d647cb8db21b4c1b087ca86030c04358874e8a93121c08e84670a9211323e8c457047e2d423e5c52909bd1f1659086d68e3b1c7436286c322e91ebe85e86c30e491e8639f86c321010fc61f881b083af06c40eb82208d531f9c3ff86a8866b007467442e587ea0cd4972425384a60b92316c4090c591e3e36190f2866b054424583350f451e2e36286c320191e1e36291088f0b14f421840ad8dae02b43694779a3761b048dc462d8c5a09b40fe84e303ce073c1568377104202923b1c49702491aa622a86a88ebf29140ff81cf0ebe07323a7c49705260b9c31543198db21b4418c835c870b18d41c2474985961b623a2c6c1226d1cfe83787398d8241c239bd1d30e6b1b048e84725a1561c8e36090ac8e3f43ec36090fc8e3b459436091668e2f4014360900286af0d5c0b141d989c609b415681d88e2b130429c920e829f1d240a745b18b62177c2f290268e130d340b1470790ba192a37ac6e50b15196e2f3865a8de3179c2f08fb28dcb115435546e384ee089236ec14d13611a762f3869c8d8f125408e46ad8f561aae92b92110d5323941df469d8bc2469a34ac2410b111a46123845f029a18141e1468f81a60f0a2add20b077e20ac911855a8ad71b0c7ea43018586125c149862b0efa011c2b58300808f0b0c24b82930c561df4180804707e91a2e1bb82948d1302ec3564685857e0af4027468388b247fc55284308d030dcc0c845878bda161a305c5e70c1519e62f386788cbf179c32f460b8bde182a33cc5e120e5197e2f0913a8cb717848b446538bce17848e3464f8bce178480346418bc2179c8de463f8bc2435a307c24300dd182e2f090fe8c0f090c111460593b201ba301c5a70321172e2f085e7215d16ee22f824700dd16e60b1834d06ae08e22dac0bd009502360ad828d092202322d8d0730bd640922d7c89f131516b622f8af08b53006c0128e7e8b23009480c458f848225122c5c2410f561efc2c4c89f0361161e2f085e7230d15ae15d855e8ad307f43be45638ba6174438844eb8ba6174414384eb112d15862008ea28abf07940f4830f04311576026804b07f607ac5ca455b8c96181c0d843f187e2192a05bc0b7009d15662de849a8a8312940254535a34a14be36091a281a7034c3f1451d80360094741451ba30a1b048c14517a3961b048e4450d85620292278c6c321d913a61be8190898f0bbc0f444ab851207a2252c119023614bc02744858b322c52241c4ad028111862e9832d05920ddc11d445b889e112c2cb85710aa9103e22585990aa9102e0f581b287e3207c3d443e19056192a1e8c36f07a10f2e2e883ca87a30dc42db43cb89ea0eae3e084b887030e04227439789ea105c091438d8fce0f0a1c5c29903c90e2629c8430870f0a240f243858912113c4a3844a87070bdc1624367864a47921b1c41709f20fda1b0c56f0aee11321a2c4f709710d0e1cb844e867f15bc08e433d88360fda19bc331058d0cd628a844e86174a1c944852507e1067640f87e2809318cc024414f833a053a183c36f10310c0e2928344818b17ac06242e78bf21a72166c5ef09d1092e19a824a854f017c33c42a380be0b9a14dc46511ed0996142845a815325d4054424d89e216da119c56d10a508be318894e845317bc44642158bda003c26e92c2842708541d0821283eb00843ef41c180b222f20ddc62f046503f62cb80fc835f015c1f041ab848608820cbc05707a102fe19880be8303016c354417d8bea29020b9c3b5094902ce31c80b282bb0de44be415b80ae25320a8c059118104a62fe92e4824b17d413241238bfa0fda089c4090ec503c602d840a81b30dd439f40d18c7206ba064c52f15f1031e2c087da818b18cc12a81cb03a2000400482370fca0b1205bc31b023502ce02f844c815b0d64053c5790a1d024e1d892aa80830ca4488403d8ab616f42ac40358bf60a0c0f44031855a0a52017c2bd0c1e1a02015c2a10f6900a60d081a30796298401783cb005200ac09381a1034a068c0948919061614740d388a50e9202dc31e81970e2a161c1b1803112d6158419d872310da21bc4118367095612c4151895d12ce19740be403180560d8c01485870e2a00bc1e58127034206940d1812912320c2c0d388a50e9202dc31e85cd032e00c42af855d12ba258432c866312ce05f41558337045e0d9c300860310fa256c39c8737078a19cc371842112be0fa44b14031816e0f2c014802b024e04a401883630b0e1c5401781a1034a068c48c851d0e92065c40988710f5d00c60d181a70342229425584b112ba19644b3402b805e1d2401483cb016e18f40d381a1032e068c48d851d0616024c0928563116a27c44b68587005600c42578041006a208c1c382a310da1c940be865b007900ae01481a103460f2c049812513e2) (q (ReplayFast.packedGroup 6 0x23261b583b103ba0e741d3801f1b7e1d0e2fc86628e8317e4330466384c619863178b568cbb069c0d08497012d19560d381a1074e0e5414b8d090c27015404a444f8666155c014436b83ba19541b58055072a113c2e1839d0b920e543c48553132d0dae1b586128cab0dac1d383950ce20a5c0d381a1012a184e674802319ba1e2432a448183ba0e741d38b5704c50dae24085c30ce201c424f83a7072a0a5c3c4861306d6007c6d88db50a6e371a309c5c30b921542240c39503ba113e1d182fb251509e61d1839d074e0e5413b82791b490dae0d381a111c60daa21cc47908fa33d2113c04b040e10820eec39d074e0972070c439133a017c1d983b70b921d0c2e181a703420e741d381a511ba0774070802909ce089c2278105012a099c330861309421204550461387de2a82227c1a7034202541dd8ce9004633721ddc01f003a34c2070c439133a017c1d98005089e237421c899d03ba0edc2e48743047a11441ce83a7000e099c33086630c720ecc1db85cd074617242ee80e109be264c2e485cd076e137c0d381a50776247c02943bb8c261b42070c1a7034a0eec32e805303d6184c0d887ab24ae03841e1465d87f618441df87e7248a4c8c0da43bb8b9a0e8c0d383a7034a084402988c907f60fb438184b9097e0eea240c3a3074e17e42f982111191113e1db85c908721d0c4ce843503ba361c02f88d1003e33920eec8dd0872267431c805f07660edc2e487430b9a069c0d0839d074e0e540cb82670cc219744d08ce51542024c4d585f70bf6363421088c9089e36546cd87410902077449f49af834e068c0a6806f0ede1e4c0968073010222aa4d0c3b70b9210e43a1839d074e23744ce83b304ce198431c8451134226ae0d381a1032e170c55080930bf612824d3c40d097a213455049a1873a0e9c1d9805f04ce18e42e1844f01e210344468aa1012617dc42688c9097207ac4d08976929f17dc0ee88c891bb10e44ce863907660edc2e48743047a11440d381a1073a0e9c133866111ba26ac0cb89a7034e06840cb8aa1012617dc4208b95077e07cc3f1876d129d26ae00c88a0929f33344738d0091bb26744a784350872267402f81a7034226ac0cb88dd18d926ae0d381a118fa007c04b8c6c91bb0edc46e87990042321a46ec639076617dc46e49a7802a33924d0c2cb097e26ca4cfccf5003a34ea4cec3b713371724235494f887200a41158227076e17243a1839d074e099c3308663129d26660f981f11b0d253e27381a1034e02541b2894f076e16ac1708012929f173447083a30e061b4a470c5c30bea17cc250465591c233f221cc3b70342068c1ce85c9072a11ac32a843508721f2e0148143066519561ce83a704c6198c33086550b920edc235825d129e00040e183d3076e0e741ca87cb02e60ccc423494f87660e741ca8005129e10f44cbc333005122de0d381a1116d264e38186d0923f18443684841908232442018e0a91b71204201891e916f27a448f88db010622da48fc1a70342247a4c7c5c3034e068404a80970526126a4c6cd4d1a6a05d466e4987930e3424674827308f227524c3c47b02ea27541388dbe8abb069c0d2855c92fb2a6c081497b85a20b124bbc1df058925be164839306e21fbc43e811525890df64b081e906fa02924b6c2df0bde1b5a4b5c457241d220e1b9888292d3149408d474d8e9a014a2cdc59b0979259e25e84bb0a3e167c285496580b202724b1c70306ba14a425c496183ce0abc0f4495d84020a040f242e78506079415e82e692b70d3c4acc7551232143a4abc69909261b9a292c5250a5612e24aac2bb01810bf62f282fc92a3147c2bc811c831f0de4083818e929f0ecc99d417182e21c824a6c5d10bae19924a3c2b504b914361bb850c927b0adc12e417182e2218a09bc137000924c61b782fa92530ac411b487785be21da491c2b5161118b62fe862c842b105410a4145869a2602071c11501c5037e16084bd0976037c0a2814700aa12b21a9c3530f6519de1a986769233133c25d48f7862223da3e1c5d90f8523be14088ee85230a4417c47078e0e088247cc91911f1246e12c879e9233002476e8017070641aa484c5f50bb923e689a800900323b7247bc52526b114ee29d9089210a14dc841453ba56214f429d90f091e70bcc17b819091cb0bbc2e048d78c72017c19692ac90e30bcc0f1436186c221c2343c687160523562b884350aad233e00082369187017c31c8236918315c42ab48bd85be22f2446c88d007922fe177889f058922f62f781ca89d709f427548b5859249fc16348ad8fee22a65ce88368f1b1e342aa489f85e20c5c081488f8a12141c29083f4911b15542b885da91130504441c3790591220616b82c689d707e42754603812a180c04c475184ce18cc11d45818b024b62275c24f0ea2175c2e984ea90fb0bdc0f1487b8662016c11a4751849e09f43a84877859a0b1a43ac11f02050d0e2eb8343089921c628f838090df15bc28f85970239216e42d92c290db115c2184865861a0c4c369485b87ba145425d48598b32047230cd2c307b2147c30c48538bea0fe2180c5f90601152602e854883b317bc0ec47db8bfa1f6a046c6350119094e0068252895717ec255429b8c620a6a051c00b01450d8e2fa8362867b17d419e45ab876616aa023c5fd008d214601c855e9097) (ReplayFast.packedGroup 6 0x8fc12e82210f721efc3db8b9d0ee2495c415867d0cfe01bc03684b1055602d43bb80fb0eb621240bc8d490c9a1c1411941798d4601a403d8d3f0c7a179c357866915e2119469c416780d201ec0b38d3e80fb01a403d8d3f034e068403e8cdd032e059e0a88d31004e34ea03ec06900f634fc00a8c71000e34540058d39001234bc31c80f11a5a059c03e84c11a8101f6034807b1a7e18e400a8c71001234bc0058d39000e34540788d2d02ce12fc65583b3073a0e9c25d807d0a660c740d6823d04ce26bc2f389ab0775059e0348cab0d22352409fc3bb0042179c0498d3a80fb01a403d8d3f002a31c40038d15195603c4696814d001234bc25c84bb0a6604bc3c883bb0ed621340378365048e179c6a4407b885201ec01880691a6a06840d1844f00fa32ac0a1800102f201ec214844f00fa00a403481b719ba0c746aa8d3504e22d4494682230a6e11cc23d87bf1a8234ec92b84bb14b212fc26883fb077a34e203ec07b0852113c0348d350062069c0d081a3034a14cc21887f50ffe1dac3ae813f02821e240008cdd1956101c11f822111ce01b4638816700fa15744ee89df1a72028c3ee413f80d2113c0018d35034e068418e813f04460894134826b012a33720bcc23f1a5e17bc0bc426b80d2496413b8d311a9a32ac034823f048634bc2028d4880f701a42168cdd114e01a403d81c31aa901ee216807b08621fdc3fa8b9d04d601a46a483a3073a0e9c1ca85e10bde17b45538d2f1a72156c1238caa84d701a46aa8cdd0852170c1ca887f1a9a127c396847d1aa2069c0d0872f04d620da43fc3b10c6e4a0a216c069085901ee034807b19ba10b602b8d550386069c0d08097012a11cc134828d085a35343fb8b9d106e354203dc0691aaa070c21485c3034e06842e4807101e2155c45983b1110a21fc24e807b112122ce0348d5501e210a42e185c90aae179c3628d41134e0eea0e1c0690a6614f40e18d2c9157210466e48a7804234ea452c31d1289210e0348d3b021e006c42148a1a3ea0882203c069002a101a43cc06908ae117c69f8b2f1a91214e2ef8aa08e8706840d187428f1306840d187889087114c698484180d2069c0d28015004231c40518d3a8f1301540a047438a9e01740a1440788a60eea0f8c06919e2007469c40a1834e0694029806907460e741d3839518e234c45538cab19ba101c0f880a1118d101e03483a3073a0e9c1ca8c71154e101c69c46938746069c1d381a511d2085a087c069021d19561d88852881b134c25c40698caa103401387890cc601a232ac65510f1103620688a08d1b3854331c6c11c31195636186c51ca513b626a84b8887318dc23441b78342068c0db43d3847e4a321e7c4c10d210ee6690814d198501e603c89991b7107b62e683e9084901e60f681f11b2901960d381a10346019445c8079153e018c4c1407980f201f450c43ad8a6610c4219847300c9089e2e185c900b616ac2ab41dd8b9a069c0d282270845070e0d081a300b6050a099c1a3034a134c1dc4083879e12ea03fc05d028101a63c48e1480cf04cc4bf4065834e068403f806500ce01a445980831199019e0d381a10346229c04188a480cb06840d1806700f601944a9407f80fe019421c407f834e068c46980691155000e2e181a10346172400183b50aa2050a018c1dd006210240d381a1034601fc2278055012a025c0a08143081a09a4239831d0a66070c9298d35002e32020e1c07f089e0eb40ee8a6b0386389436088f8875b01fc13cc5c30342068c2e4844f0aa206de02a814280ff077401885cd0b860e741d3840d04f20ec403f85070252127c202826280ff00c413c85fd076207741ce83a7072a01fc0f28663053101fe01882790bfa0ec40ee84090b8606e40ff8005036e01fc25d849f09a21e6213cc031081a07740d4827908a6006c69d427983ba0f4c018840d04f217342e1850b093a10240128c8719ea38546908e07021a13b41d642798b9a00c420685c30a1612740ee84bd04f21952138c98d1a7d06de0ee81b704e20b1a32ac3b503ba0b7c1638271000909e61da840d081217341ce83a7072a00442118263080a0a645228279116e0daa13cc279108237aa202c5fb0cc10dae66e801718d900c6018836b11e2101469d80231b591016018836b11e2009c32a4279908237cc2028c82806309e40188001089e29ac458427986d6007c0108dac84e304fc227407f80060e741d3866280630dac2e685c3034e06840d28271006209e404a88d10d1a1a4c082807f0a0509e613c836b1b5a19560128d3089030e5445a427986d6043e01380231a7501fe1da8480806300c467c836b0042380a018c27906d6170c24e8395006201fc0874553942e154a03fc07f08f6007c6d6407f847a01fc32a807513a9195642184398342068c4c2807912bd01fe0d381a111be01fc45d427986d60e541d1839d074e36940138dd084e30dac2e1849b11a209c46e8802119d909c62e1836b093623441d38395052e08f40d381a30caa1d0c13c8e111b7e3424669847b04e2232213cc743074e0e5414b81a7034610e413c8ce9194609cc464c98500ca237a13cc3a7072a0a5c0d381a304f2261446f884380ca210c65b4743930e33d40ba8e108cab36c400f8cf886d70dac227c5c3073a17241ca844e86d70dac1d881dd073a0e9c46487430ca9)))) (q (q (ReplayFast.packedGroup 6 0x65c2e185c90aae03cc07881a70342065c033806907460e5401180a11b8e14f417d8b5e81e3018c0598065089e03b40d381a1032e03c2079c45701e3019c0118db081db019c076845702f103b603381790b8617242ab80670342069407881ed19c214f450d80ed128103c609f806680cb02cc03180030b860e9c1ca80f11bce00c46ea845701e603dc6768299093e019207bc0f11bbe37540d381a100aa06dc468853308e610c43fb8095173a09a441b8de281e702cc07980550cba263c08740f3800603c407b40b3800609540a880f300ce069c0d08197016501f62e1839d0b920e5403f855500f903ee02c877a81e703cc12a40638006018c6e640f382a2043a031c067034e06840f8819701f5000e001821b01e6069c0d08249089e37bc0f681c319e1000e07981f7049207b444c821b089e00c422b827104f210bc03187ff00061d745124279834e06842398279036e026c299826924a221b213cc23f00ce339400b8c6d0812008c674427180ce06840d2893301da2772031c1a7034623fc56580631359000e10d844f0006069c0d0847307a64a3412186130b86127424f8ce50e823412135c23f143a262a124c24904ab07b4458424981e6069c0d0805906d2054402c81a7034208943dc8b9d044e38640878097012a0a4c2398e11106e38520fbc0f300ce07b465181f7004a330a113c02500cd07de10d81a7034205442278cc7038701540db8097012a14cc1244133800e0392079c31d058e04cc3c480f303da0b7c67240f3863a00a4299807f01e6000411381330e861e2407b803105920b1c1da85cd034e0e9c1ca81a5038632fc6788def047e07dc2188433075a1164239847b0d16076c14c8df71bd60e9402582cf084d07de16592410fe9070e16581c3194607b600e806683bb18bc94141c38e8614cc033823f036a1eac908886d02f3007467c40f781ee019a099c31d005203cc00082270b861724033855700b2110c07b831d058e019c0998325027f00746884133859632bc670813305be3562099c39d074e06a411f825d036a01943d482691141043e0338023004a36b207dc0231b5103ce2e185c9063a00a40d081a300fe05042ab8069072a03cc2ed88b501a2068403482c9058e00a403385c3034e06940cb81db0512128407d83e900a600741b540f3863a06840d1814101e6228a07dc5fd09724b943678441012503ce18e81a1034605042e185c90052155c03380f3064a00746888151004a3862079c06701e6054407bc01d19d903ce03380b3804a374203fc0290b8606840d185c90aaa01fc2a840a180ce06840d280f301ee2492033c06900ce0284455407785be219a033c06900ce34fc03b8d3908ae32aa050c06900ce34fc03b80a11a92116465540a180d2019c69f80a1016608f46aa81c3034e06840cb8d3100ae0e8c1ce83a7072a18cc12a89f11a5e03ec55381ef03621eac908843308e6025a07dc0691a6235542f683af00ce34fc03b84510b860e8c1d384f30bba225410785f50be6354469d849b1a9a11e43978a80816701a46aa805700ee069c0d18cab08b2352431989f1046e1da41468d4d0e5e3542050c0690bda0ebc69f807708a2170c0d381a1195611646a4844f04f201542688a1707ba0f54005809703da0fa4167849a80cf01a40338d5480fb02cc199406780d2028403e80690bda32ac03b84510b9a170c09984d10e86285c68a888b07aa34b40a6806707da142a033c0691a5e32ac1d9807703460e742e483a706ca177469a825d0c621fb411f8d490a1e019a050c06901f6016466e805f000232ac03b8d3908be35242f38631076611441ce83a70bba07dc050806504ba06a4087840508a617f40ee8d4d11b634ea087c06907763372050c0fb00b201a465580771a72117c6a486310766170c050813e81f701a465580771a72117c6a485e70c620ecc07d8cdd0bba05440348d3b034e0684087801b012a34c44a78c7081f701a4655807708a234e443c85c300e203ec09fc4a100d234ec65580771a72117c6a485e70c620ecc2ee85fb004e34c207dc07100ee11440348cab1a72117c6a4863110f20ecc050c069195601dc69c845f1a92179c04985dd11c20fac050407d8d8a350203dc7bf10622274111407780ee01f41ce806900f634fc31883a70c72098c31a8cab072a0164222843f19ba0a64032407d80d201ec69f80770c62352465586391a6a090c1ce83a704c617242878635072a170c3968d550342068c03e843b0f9501f6569870515a901de034807b1a7e0ecc2e480fb19ba01dc6a6807d02f20eec010813f0bf634ec00084890896242c238417980d203ec66e840700d201dc6a680fb19ba32ac03d8d3f047e34d402f83bb00d208f411f8d3505121a9a03ec06901f622aa03bc06901f6337403d8d3f00ee09a413b8d3500be01f411b823d027f01a400a8841080e31c42ae8d3880ef01a407d8cdd027e01da050c6930141059e11f822080ef01a4655807b1a7e352403b87bf035634d403e85aa80ef01a46a480fb19ba32ac3b88167080e01dc123806c82cf01a46a483a701f6337465583a3073a0e540b38aa7258e1a9441a882b0c96091c203416780d203ec66e80211a76178404983ba81f701a4655807b1a7e069c0d0839d074e01c402c81511a76059c0cb8d35012a025c134829308e63534421801b0352) (q (ReplayFast.packedGroup 6 0xc36163830d059114362d18912826b17b436c83af001e0b1c074834f026a1602284c45f0b8d03f62fc848901f913ce23e8457085d0c3618680d1035a1cec01944e58bfa079a26dc465209d128602c844a893b13f4076442192aa0252028c42100a1101e0a18407028d12562998a38890b117c12387ac849b153c12684bc814313fc050437b85120dec255424d8ba6153c02e824c8143028425e41f7822a17440fb8382890312f4126c24d097511ee163890700650af615e8463861e029222ec38f07360a621bfc37f0dcd114e26684ba889f199449b8668888b0e4c3734441899a132407684fb0ea50eee12181b50f561ea490891f5103e0eec218443f8a4203b20abc7f302ae0e02001c003251510b630d852c860b0c1437c42ff8846125448241118cb21aea077c0ef05fe0442204c5d30da1101e1b98194880b231497e43f18aee03b21c0c4b107010fbe1f883ef22ae091c79743f1a1d23c5412190d087df090411f8f4287d707a44b0882105920f661a4837101490f462fb82f70bc2054413c85dc879b091c22c86a507e107de41082f705b207dc08143c787ba1dfc2b143bd899203b21ddc243110e1c3c11143b98be6177c35843ad9d3a158474d43a78b46140a1d1c5a3020614221cec4fb01d90e563ad8776831f063c0c941598ec20562097c7bf0f2a04ba1c2d15f08ae453a1c0c2ab016909c600784d304e10df63f392450fc647d41b5c23f0b5d0da62cc8904825304a42cc80ec80cf0414084852b00cd0d960c2810486c717d497c866f09fe0d8c2cc83350a8e03b21b0c59d0b4612f21a1c47d115a10ca19fc11502090816100820501490cd625c848509790c463e282c4860f134413842fd8836013a0d0c00d03410b363d786c50e4905fe22a817f156109c613884b8854f0b2416283d106920292001c00310ed09e600187c284e3000c42d425f8006143212cc0030c3109560018950849b000c1b0424980060e02116c003068508ae001886e844f000c48d41f780060df20f8c0030ebd07b6001854883b3000c0ec41c580061b1a0e1c003070906fe00184da8083000c02041b780060c1a0d3c00304b1069600189108347000c28a41a180060b320a8c0030f8d04fe00184e48277000c153411d80061172087c00308c503f600186f681f3000c126404980060122019c003006503de00181c481eb000c0df40f3800604ea076c0030239029600180a48143000c2e892e50b3212e41e5833e80ff000c23285e90efe0f54000841308220a6c1c2822f023a15cc332866d05721af203ec05904bd01e602a818715b101de05e87d31251019e188811e8053000c005841509fe0fcc1fb85d100ee4b0c337821d09922162001c2550052015403c853300ce0094001407981da00a203bc5d107d60f62001c0290006019c0d381a1034a005c34680a3027e0284640815100aa025c04a8c8b08e609a4929831d0f1100a6014806700ee00a4113866280ef009470a406980162012018c47b085d00a600183af0b86172403c85f10062177403b802900d2222c21d855680d3000c03c807700520e8c1ca80690be200c416482fb075e17742e185c901fa04a4220855280ef000c1d780790be200c42ee807d00ed00c603485fd0902000c03c85f100220e8c0d281a7014617f41d385f5042e07341d7807f006208ac002407f800601e400885ab073a0e54199407d873a0e54116833280f3069400181a7014601a42e685c307460e9c079850700fa083c07b807901ea019a03ec07f0b8601a42e680f30a0e069400181a701460ebc0d083a7032e17f40918129125e157c144849f0c724a4403e40f78b8601a42e68507034a000c0d380a307460e9c1ca82fb041e03dc03cc92f00f2324463c81ef18f901fe079807e81ef019c0d081a5079903d607b80f901ea248207bc0670342069449680ef13a101fe1ce8395066601fa079c1a50006069c0518069073a0e9c1ca80f30bae03dc199844f005222d40a8863508820a644a1855e81ef03cc00185c30b9218e42ab926881e7000c1d780690b9a170c1d1839d0b920e5407987030bda285c26885dd012622d425d86d107de0ccc2ab875500be0aa2079c5f5122902ce23c8ba2800703dc00185fd01e6054403380230669000e00180f30342068c059805d028610d40d38097021d03de2e4800308e203cc07b83b31215043e0338025003a33d207bc0f300061724070c63108e102ce03380f301c218c40598151003a008c4258ce881c3000c2e48470816702cc113806703e203dc00180e10b9a069c0d281790012108402640b3844e02cc6c6810f038607ac0f687bf198606dc6e8823f113638620f8c017190d07b607b800308a2019c0d381a524ae005c1df83c7190d070e07b8cc300ce000c22881a7034a043c0db8dd1131608fc3d58b950ee2005c1fd806f190e013400383b8836f01a40d381a1032e267a0bcc00905f902ce0598066827f019c0d381a10046005c050819718f90286050806681ef000c03385c9004a00746f58cf102a211aa079c99b000503c626a82e10db103b60d081a3028502ce0128d6880cb0c7453e4063876a49b2001c00300c6019465d40a1802e0074636406580ce069c0d0801d1946065c0118cb680c702cc032844f00c6019c0d381a101da065c05080231ab902860598065089e018c07681a70342) (ReplayFast.packedGroup 6 0x7e60fc81fb0149233e00b8ee68b1308fc922875d0b11233617b8150919317f416581b303d6079c0f282f3050204e2462c2df12da4a2c16386fd126122ee2f0815114260bbc17980a502724a64163479b87864c943f182cb23ea23ec163456d836a4c943d584bf2422240425d428b833615b43cd416980b203ec03e84910ae205a404e818b0aa909fe13f828b00660f64408468186c21a02054c03b015122e63608f548d0b0ae4467868491671b047a3479f8d823caa398cf3b0e2b1b0479e46f1803a3c0a36dcef30cef1b0477a45d58db63c1a13ec27d06520292252cf3304db1b0479a425f8d823c720e4c59f012d04ce18d82ef116e17442ea826d03fa002433b813305ba0b5c12f84a4826707243cf82c6822b045409946db8d823c2234ec6c11e590ac61588052877b152c2a283bd0971023e1948057011e029233cc05f090117562ea86da8cef09b40fe80848cbf13ec32dc4cf01d9194e25d85e70bc20b1c3aa88b08c833d6c305c6c11eb902160008085009504d617081348b97080429b4587827e0cb4057436b86120daa141c5d30ba20294173828303ca0af44ab436b8e624b9216cc2d91329037e25d82c9058e051c06f8676833306640cd812c835f06bc378836b003e197a1b5c1af0de222dc00e8678835f172c32f81af0cb622cc320860b0b0e22ec22b86530d3a0dac92b9211077e0f8c217436b8ba21eac3df836a8ca7115c2e888b90c9f1aac0f587bf03ca09a40b345cb916619042c385d1004e1a7445d84570b96196c35588c88b9722cc32085870032231445d8457004e1a7401186790142194c02b88270c9e1c542e548c98f7e1eac3058855847e215245cc5d10d5b115c356898a9167174c2e888b30cbe007c37882e5004e1a72459c8b90ba6174400e80251165231e0f582690ef523162f085e71dd1172e23085ca9177179c2f08f58917319e445bc2f7063522ce37882e50d3911862e9805b08c2057a10fc23f0445059610f816491630b1436a831312c522b63f38a90863717441f540438636010a455c055013922a607982c491170e4c44548a7840a079241bc83705890a9e4b082a710420b12307c459029a183a451c2ef01492286226889d88ce03b244cc01b004e3a5a44ac6c31f05224636190cc891f123c076482980363a823e3c3250f8d0466414811891170aec30143db8b8a0f6a444c88b00462222445c88b1ed60064731488b803e00744454829863620a2445c0151cf9222600e80171ccd221e3629056910b1b0c89248798d8a1b0c8ca476984821da243bc47d0ed121be36090e28c5318a431145298da61b642948b2090270e6421647c19de208fc7be43c58336159c40942ff87e20f1417f41298ade1f04094455d8016249c20a855d07e9219e17a896e8f1318dc3c445c9861e1722396c5e70e59085e1c88216826b137409a485b865e222231fc5c712c5089e1b8822685cf17ec173436d8bde18fa0c1c36d030520de18a8836805b12bc016462d801218b20d0c2e9034101fe318807e90b3166446a484d86522202425c49714b11d561a7875487e3149c1f8458d8bee1632148c5fb05211f5e02b87d6854b0ebc15248498a4603b2350c59f0b421a820abc4030802055a14ec45f0539164e2cf85a10d2d060e2c9818290870afc35e484187360a5a0acc347046615b40ac41938b3a0dcc09e8192907b0dc40194837856a4b0241ac5710fef165c07645618aca15823f9c24311cd1fb636387eb8a9a03b23eec7ff0eba1fd4911824110a911ee2cb850b0b8a155a0afc05b0662060423d8238828b0bdc02a8185117e0514164832f014a14dc14082bb012905160af832b028104e616a82db0149039e17082c709da135437980e7027205123e5c05903851f1e371827711521ee2097c89b064a04ba3e1c00900051ece174922c8f5f0cc41864789851a015c11b897501311d7e31a875e8eff0abc1bb81db052d1dee2fe81e4890f153c02e8449090e12ec25e84070a3e15ec07644e9812e13a404c477780020c1e2f683068ed309dc49d883d258d1d86223844b00ba15523afc48d0e211d0e86090c70802430a03ac57d0ca2143a016c02d053e01d405a474185ee0faa35dc6bb15091b2e29486cb16420b1239ec0010b32167404e472d8e521b421f5c3eb0589038602e854b0b7a05cc07084488e1f152c2de8481097a18c42cf88388df34a2c590896c83d325840f4882107b104e625b813901cd1bde27f86cf80ce12e2363c4bd0976133627d84cd01d91aee16e855105891ac676186c11d811abe3608ec28d27174c36b468d8ba21b5a345c4b909f612ec1e5867d8a8a03b2041c5ed09a20f5404192c28cc713dc08b81068cbb0454081462f8a4212e21d1c40504de0d343d941f7801e4d1c08a81f707461fac9614493892603b230cc2e10589184e30482628be30b741c145cd8b2e155a2e4c2fb03f2029210bc39305e6085a2e3c2ef12f50b461688032809f081c027406180b201822e1c4bd0b5f12e497285990ade1f040764581869a04e42c045618e424c6c262408f8c66023a2aec59f04b1156e2f1833d0e7a2024092851f0aee167c0764553876224222a8c36f03a2073c187811c883f140424383f2809f17dc0f283af083e002c0278005010b021458f454988ae275a29bc28103c514ae1c7839b0529145622f82430c99))) (q (ReplayFast.packedGroup 6 0x17b4170929309ba03a41a6857f0f6105f6004820d024a05f417e80870a31176e2f782df25160b1c294836f0eaa1ca406283328b9f07fc2e382df044f22f41638227148916d600686ba8b5f0bcc451452b863214ac25d45a183fa173c41e81e28b2717dc1f5458b89f613d4268824901d915de0e283f28ae313fc2b1c5af0cdd154685286c1214d14ae2b985568a030b142a882c6842f0b7c2f7928b0a52085c17b85c9069e0b1a27cd0890d82421a26dc00b060d133611f8944816f172c102800b000a02940f183170109013605b804c8407029410182fa8993165c42444898b2e10fa243c6e70d31119e84784538d8242320c7c18f0209103622c824303621eac47a8771242201bc093843087db17ec28842d1a5920b421f4ceb31dbe07bc75043cb86e2210419940a7869e029a07ac5ed09a2285c07a83d481cb003c269840d07ae105400783cb09a613ec27f83d707d20fb436380ed0aea0392185c05d0a9e190c22491ed0615111e293862e888b151422944118c6a0964226406780ce167433743cb899210441e583d4884f109c3d142518d1a09443684441857600e4060443d91060642215c061084f175c4014417829a04ba1fbc13f046e16cc1c9826687b74a8418c43c789ea133412c84ba86ff016412c80ed043a112208ec11d06190c2e2458486827710fc1fa411da5c20ca4196811d02750c2646b80a4852b002c290851f07b509262f683190ae649a2108c413010507c63df877123f907b627480c115ae0e4c52f41e780ba068c318805d03da112a0d1c63108ce20d4124416f8f4615c403041298ffe22b208dc5fd097204a425e410f8bea105c1fb40fd80ba153c11640d3876618d42fc848901a60fd49728501034603f408786170bb9043e2fc86bf088a1c4207ec5f90766144206cc4b30d8a1e82069c0d30f96036407e810f110e1b1400e8f9a821f12243a985f907ea18d42238465021d03f606984b3091217e434540e581d20c2c07240d981a612cc24485f90c6a215c06984b3091217e406c85bd111e1d4a06cc4890bf203641fa85210ea503661db84890bf218d41d9875311c603b42c986570bb9034e24485f90c6a0ecc07e83b701b2111c1fa87530a42034c2bb851111c5034e24480d909ce05bc08d80d30e39046e24480d909ce05bc3e5811b1f1a0074821411b876617e431a85dd0bde034c0f384890bf2036447e83f50ea6148431a844707f6114402e84e701fa05bc1db88d50f9607c4213830908ce22743508593056614ac14a92d9072208442da811b01d20b2c1bf87ad047e10f2184c3b708e216f43c641f18912034c0f387cb024a2222069c4890bf203641fa87530a4218d422383fb08a2139c07e816f11aa140446e81a3113a1e342be86a307ba186c30b83c701a5079e24485f901b20fd43a985210c6a111c1fd845109ce03f40b788d503ce140446e81a3113a1e342be86a30c3607c4069c0d30daa0b2c46f41e7891217e406c88fd07ea1d4c2908635088e0fec228805d01fa05bc1db87cb0856109c22081fd0c5a079c2f583090ac511061df87e323ea10f422084db06fa421226dc01d1f621f0444d444186fa408a21ec6f11de110ae24485f901b20fd41fd8635088e114407e816f11aa1f2c46981f106fe0efc92b837d0b163d4206cc0d90bf218d41d9926c87bb187c46c43c7839a18243a8438f88be2382069d0f71e2e43541e3824301a50d2622f80d283870b241a482c481b3070c02e816f0ea6165c2aa85730ade12242fc83f5087a017c31a80d90bce199433686b304ba204c39640d9871e1d4c24485f90c6a1c4418480d905910f1e87b845f1e2d0e3e31a85f90855034e06983be86ff408c00e8f7c834712242fc86350d36201c468837e81fb03f40b7c1a302de12ea12cc54b0cf905be2a5854507b903f6244863501fa111c3a985970ec215bc0b7807f0a3505be244863501fa111c3a985970ec215bc28d84890c6a111c3a985970bf223541c785db078d03f63a9844102de235424485f90c6a03f4827838f021e1c442d085ed04b103f62208451091217e431a87cb07ea070c28080fd021e01748a691811f2a461479c909904860c9411187bf0f6e1dc441587f30f7a3b1a220c16f091217e431e846709b64b9427c88dc82df1f2c0b7844111ce11943af48e782de110407584890bf218d442bc4470d171d4c2cb888e888312242fc863507ea1d4c29084fb113a19f422343dd81da13d425c41a3891217e431a83f50ea613ec25b83f1088d05be0b781a30882235424485f907ea1d4c345810f07b9068e24485f90c6a068c223854507ea1d4c29088e283471d4c2448a5909f6068c1f884ba8f7b0494388837f10ad05be24485f90f9605bc1fa8753021e1d7e00e8f94821f17e41c7810f0b421d7a3c6c7110bb70dfc373869b07261afa0b7c8e7091218d43e585db0896111c02e85330f1a42647ca9185229a3ce40b7832504861ef23c6c4890c6a111c22587530b2e017446a85ed0f19239e3e5801d1f55136e26d906c91c703b42388597088d181630283be91c32c3c0d5430b862e0c2a46fc7ad048208fc7a848dda5ca140407642218442236e12182411e25235600081c2882f105c07648d38bbe0ecc0ee48d18c6a164c3a9447588ea1eda3a8d2d704c60ae434d438f8912250a0fdc37706de0e4c1c787510469) (q (ReplayFast.packedGroup 6 0x13ec27a80ed0a7a17f410d83b502fe177c191842d0c42133c46a86d886873e1400e902c82ff05fc1a143238646187c35b838a8647177c33586250646251a0bfc3250a7a17f410d84290c76154c30a861703ca09a422e8299055a022419987bf02fe484488085051f0106be45681af0bfa1d041ed8429076a14443a887dc8fdb41dc00e8fb68fbb17f43ee86f51f66007483947dd9f2e007482841af823613d42fe83eb115a10a437283db164213ec3a880ed04aa133c36881af0c5e1f748c587ed17451026204821d04aa19aa204c32304ba0ab445342558ae6095425d43db8cbe046c27d8429093e10a42fe83eb05e60bbc08d84fb09ea086c1da83f501da08742f083f91232133c31d85730db210241ed842d11ab0794019866a91a7005c73848d1a0fe00747df48c9802e39ba460d02b002e3a9a1a1cf7921be438413b8342917722ec3609077002e3bb245dd075002e3baa3f6cf9708fa4622363c7ed0a8e1b1a456c11b09f613d442a48a58d823e62451c2db1329158e27f85fd0ac5224e2148362910f3a1c00a8f6e90e73e243608f8690c340ec42bc6c12071215642480ec90a313fc2fa85629093151c48c4841925e250c27d849e9077008444a4497876229e424b884b00ae0a3404c8237007625d241ac1390589207601390e6874700847be40dd81ba0e8a2bdc45715e110967f384251fe507761d881dc880b01543a740dda5fa037420243a3880a15ec1d144b5896a0f0a409c873024907c611f81f102cd20463df87ab10a9201e35a82668fe704e4052886505891f7e00c8ebc83af49143ae81d68f5b1a6454587ac82a7054c2b047cb803239fa3e0c02320a91ef600c8ece8f63008c83447ad90da1fd43ff92230eba21523c4c02320911d7e8af86911e6111d623a81668eb3115c036474f875e492a3a6c4790fbd1cb623e842e871b115c1c6472389fe0cfa38cc1ef238d1c462f483d48de3006476c40e3800e038a374c01f1de11b2e248878881ef106407b46a78d864362350c01f1f5119f612386ec8ce708fc39681b48caf08fc209460d847a13e602b828d0d4d137606182cc88cf175c53688108187154414480c30dca1a1c23385fd0bf6137485090b908f21d4484d84010a923c3226ec2890186119c2fd85fd0aa21b9434386c1214642ec3a88479213a10042a48f0e8187030c32b86a101871a1c3a887110aa20a242fc86e509f207bc34385d10cfa42f485c84dd0cde13fc29984b9066a0fcc25f86cb07f6030c1e082cb0fc21f8c16386d3103a1fe4430831d0e36183421986730e3119f6360867d0aa219bc27f853309720cd41f984bf07f60f043f187f910da3c3a372c68721661b048584699847e115c3cd4687851217dc23386870511173607886f3252617343aa423b80ae023c11d82c68b9b03c437984ed0e4e1732343c0270bea196e85086c121450dce1b983328a33006c74541979312225c4aa815d032d0e1e2f6827085131ba432d82890a321a1c1c390aa8d0f196c14485190e460e1e26883868cb70a2416682110b1518f611f81b48bc70a044fe42898dd20a22255c2070b1a106c09285e10d0e189a1eec84b0e9e0f743be42f995e21f8c3fc8ab285130b343a6851905f20a243af43878e821aea144c551217a42c484d9087076a14641c390b50bc60a2485c86a507ae3dcc332889702ba046a1ebc45508fa1b94418883b0c8e1c1433d43878a32046c27d84f50bce0dee32d852a85f31bc428c87590e9a0be41eb428986f618dc1c384ab0512048c1ee836b0d310f5e28c83b50e820fac08d815d07ae1994360863d202d19960cb828700ae262415d885100090f5e2a885190cca1b0484b86f5216d0dee31b837a85f30f5c37840498c660a1c02b82f90b6601221ebc3d70eb214621ebc5190aa21d3433283d70bce0ed40ee8551023613ec29584bf0d8242ec7ba847d0d3e3c3a1ebc6c107ad1e8639483328f1b0b8426a86528ec313ec27a80ec8e9b1d3428c87590a321d7e8508741004a40523acc6c121461d0401290168e9b1c9428c87590bc20d8c80a865502a21d7c1778969002e3a4c103858d08361d3409247598de214643ac876106c61b0480b80171d2a007410389891ee91d8632a863b0cbf19541cb811b0cbe22ea3acc4f90a320d8c3ac85508ebf1bcc07885730f751d66360901707ae18f600e8f7487af18f41d883d70eb21aac22b8f0e8eb31eac3df88c9058e0c74111823f1e1d178e84d90b50dea42522bac6c52175134e2f6855c884b0904209c1ef0eb248d2072d2452461003e072800e87af42dc4a49096801f003c2699271097211ec27b84fd0aae08742ba83d711261092072c0e509a649c410e84b909f6155a041c4d10106285c1ea85971181084620985e309a208444a1885907a91d4e1d785e915411d462688a1724d209242e6472da47a48d22c5c58b142d1c4684d86f18d82427228cc5190dd312cc166468b88ae1aaa28cc68b211a42ac32b851921191aee25d847b09711ace1da89488d171a2c360908e8d171a2c350c6c1004e428a345c2cd0ae21b0433ec023202d199636090888c5f090422a862e8caf009c8504643848e06d2317c7dd151a1e6a2bfc241058a0b2416588a48a3315c426ec0232029041e08186e9020d0d362e381a7117909fe09c82c6847709fc11d408f80820cb404742fd801e) (ReplayFast.packedGroup 6 0x46c1cb84fb01da096448c406b80d6063c0398089003e2292039c01f0886063c039806b018e068c00e9117018e034c8469039064a19bc33085330f7e3cac3ca878d24763f8a0d1c54f0616017425d84bd08a212fc27a81a3222e4504120879a8887007c0c7806b2291063e035818f01121b0400f87a6831f1b0400e8493003e01cc03580c701a6451c81d84ff0ae219bc25c80fd097e063c42084431e5a0fcc11f83fb12762c341e0449380d61b0400f911887af1e5c2cd85828257153c02e848080e701ac039801f22490226063863902be063c2d5407380d61b0400f912680d7031c06985fd02360fac3a084fb11d6237407c849307ae007483e9081209209dc19280890f7e1dc43ca878d1f923c1c11f814d025601cc03543d7812617f406983b1217242543b4827707ae42d4120870708be3c32249c0f90bfa1d0400e86c10762124c3b4c6311215124e069907f209641dc35c84930d4a1da4120808104c2278a07cc5fd07d60bbc186827d01f123762fe874111ba007482a48dd8bfa1d0400e817e886f237c8e040c7818e221c21b84ff0236031c46e801f2265237621b84ff02362372470d0f50d8243ca443c8871f49237e36091c2886f031c21b8fa5003a41a246ec0c70d82007c89a48d18d8245fa21bc0c7086e221e3608fa6886f031c00e86c120d5063e0008571045a152c27f818f0a4a0962049c24d0616153c08d8093097613ec21b83f1074918b6099862c90ef441c36091088dbb0b1449882c68cc31b8c92c91448b7f005c765450580220c1a256d28b05be17bc163836f05f60e644ac8864873b0ec42fc86610739127e2ed866e87af42c435290b4873b0e7494582df0bde14a44ad82c686f7464436091928507073c49181d0818f0a0c1bd80c71ede13fc3378533142e3e6425c84bf12d63bca1bdc283018e0d1c27f866f142e14cc3608f9b097212fc4b58ef4818f008c063436b80463dba1a3c6c11ee10c3e3608f848507007c063410f8b8a16fc27a810e818f141424f85fd02360fac27a82f305de2c8406382df0df20764163932b042e0d3405340c7893e17f42b885050b160a0c214836b018e0c3c1eb849306f6232436088d11ee20d1c816437b893e17f42b882830a0a162c214836b02361e34063830f07ae1ae41f584ad017e030c0b2837a87af4154840907d20f21a941eb8f6e86f710a423684930d8223447e590570dba3c221b5c11b09ea13ec2f388ad06f50c3e24f85050b1621dc00e830f0d823ee41b58f98861f3eec7c28f9b061e3e4a43bc505093e17f414186b9018e162c3c6811b07d612b421480bf01860594236801d10ee3ee47cc8fbd1eca3bcc36ec6a508aa1b7243bc42908da21dc44386c11f763bd435284590db9221e3608fbe802b005444348d38d823a22464c6c1209521de3608f668dab005c76045118d82144235fc6c11cf11abe00b86ae8a23005c76640158d820052249c6c120f50e6e46486c111a50dae7c8862f1f050d1e120887685cf13ac42680a48507127c28283b10bfa14441f5811b09ea2c8417782f306d60a0c1cd82db0d7e0b1c1a785290daa174c26783468507256405282830da20b9c26784929103220405248d9a2e6235636091708f1b135427684f50f191f1631b815e8f1b1e3430c82e10f89019e27f84b90cde2c54007802900cd127e24f84ff097212fc3378533114e13441c548a792d61eea452c01d2071222e3608eb88f771a74795469786621eea282c6970b9e14121cec5f5118a133c265839d0b85197e32f91188deb115c3c2417d876200240be80048d2f1804063434789261a5a10bc1ff042d0a2e1a3828a8b9b1e342e6430f8bfa1bd2041c5ed0105080e187820284a31744128468585661a12033c4ff00cd0926268824890cf0abc44543bb88b20eea2f8c5f110cd09562de8254914318cc11d42d185a20b1a13ec28504f904ce2f58132854f17f415348558c62228217fc52705fd0da62cb83688e7f036439f43ed876a0fb2420c3b5000919e631c867881e31e3407841f785ee07da3f6c8490c2f1d842e144978c6e125a25bc6c122810dde4528f9a82ff1b0482b40c782fe031c30b415fa606057c1bb8180818f17f43a087ed018e00743608fb4818f1b0483a40bf876a0cc402d8461017e050455084b7018e0c623eed16d0d8245aa3ddd30303f622d2255c0171d5505fe0bf84ab0a091e9e00e903a8cbf1b0488b44ab8852197c42084aa8dcb0d0c372872d8d823e0a372c01d0c4b1b0481544ab8bea10a41b183b50c4a1b94396861f0f4e3e4c42984ab11a51e9e2fa83b50d823e4442984ab11911cb62fa842906c60ed400e88a7074a11cc3d387bb097612fc3ee904b11a2415c429907b08aa47ec906872c8fbb2e8c3fa920b0fba47ec42a48a78bea00742148363076a0fec20d88a7002b005474448a78a7a1f7490b88558d8241e442990488fbb1b0482a46b79f261b047c84625823613ec1cb88548c431b048a8461f9ee21b047b745538d8241220bfc17f0aa6185e89f86c12279185686786c12199154e0bf850588520d8c24fc861003a21ca1edc32f02710e2e89383238d8244920d7d031002e3ab20bfc4290bfa1d0445686e5035e05fc812801d1efd05fe2fe8741068605fc32f811b09f610a424f417f8bfa0fac17982ef023613ec27a83f5128603b410e82550cbe))))) (q (q (q (ReplayFast.packedGroup 6 0xef62fa83b1016201ac30a86c11e5a3f948a182e5a3fe1dcc35442b585ca05fc0b9821104060ad41cdc5f50fd90ad615a817f02e6084410184fb07160dfe2fa801500ae0a1c153898911e6108215ac17f02e60844101806b05ca0e2a108c01500ae210425e84b90b8615bc2eb815f066a155c1f9836112960da2101c21103ce05fc0b9821103a602fc0618203072e05cc15a830b8d820dfa15ac6c1002a0ec402b80b109f605cc24b80231f9641dc83f8f0903de115c0a683cd20f6059445085e725c214ac4b884cf08d508460bf820304220ad40d14211828e18540b980930d82005424b84fb09ea44fc8a38f2d042217440768255099e0c62108c457076225243559143106219f20b9c01500ae122c31c84e702e60c340af854b0d0213a44b2821115ad02fe198815f116a175c44180be84070b9409d817f04060c2c25e84b90b860da458a83678bae057a185c20302fe0c2c15ac015076217f414382a7131219942af815d056a21ea101c2030483046c1c5420382fe0e2c0a3c015076217f415389890cca185c1798205028e05720f3c01903cd05fe0bf8019048205fc0f3c02311a505fe1b3817f002a05862fa85c30ec209541f582f303e6079a0a3c0550a8e0cac0b0814683e7178426782db0db1079e2fa83eb05de080c05282810ef505fe0bf82410d823aa400b902c82ff04ec0f3817f03e60d9e12081a386ce005c0d143678d823aea0f9c39b0bfa09044568367117607cc3608f090d5a41aa1cdc241115a005c1b3436b836e09fa1b3c78d0d7e030c1b381d90d823b720ecc5fd03b10d9e3608e6082ff05fc120851086870a04433877a84bf0054245879883cf079c3578241802a090412f82b10ec60494239834306ce21bc01190211dee40b481484570e5e09cc5df842e8687005409284730ec60ac41a182e50d820dac11f802320fe41ac139845713a90cf6360916284bf090412f833d072e05cc1a186c106d608fc1bf869908ae12fc2b684bb059614cc163831d0fa10dae0118f0882e705cc00a425f8482097c19e834306d60e5e360802320590dae11f836b08be18bc3cd86c1097e12e425d84f504b20dfe011906a86d71b04011907a86cf1b0486d43438d82008c825433d84820b96360802320ad097e38a826d04be182c31786c102763d32120c2e50bea0ac419e861704aa0d0c2ef806b0f760e2c049865f0482115c34c823f097e1d242b6406b8836049419e85f5002a0fac103858d0fb613bc0354343802a1d8c2fa83b10c760fe2172c01505ca0d0c0b9c0590c6205ca1a1c2e50686024c172834306ce0e2c32f86150623115c34c823f097e15b425c82cb0bce13d4188436785ca1a741a1c0150bfa046c1f5830112ba1af430b84fb05e61022172c2e506060c3e09d809286171b0489342e5876210a4181830b01620e2c1728457061e04a41a187730eba01bc0a5836723fa030c42d88b5063a088c32f43679fb218bc7e6430b88520c0c00a805501861e34185884b07f60d9c1728457077e1f8c92b876d23ea0dac1a180c723fa181409382231fb10dae889881121910d9e886912121823c847ed860f0ee22042185c429018611b413086b906160b9422b830f02521dcc1a191fd159e3f7c3528fe08687090c12390be861f444c3d690c8861710a4061846d04c244348908f211fb6236c22c814d02ca25e2181c0150bfa046c1f5895d0c2e0bcc12a8139099e22c2172cf1f1e4e18bc7884211802a015c3a781f18c721e8c0b7847083db47fc795413b83e204ea0b9c015091605cc0f6410f821e1b1c10842b1802a043c2fa848b100613ec1bf41f1909203f430b413b8276175c00a8059091607b6030854b04b213d41f9841903d904ee00a805909160b9440185d309f604ec2a284cf03e2112214cc0171ddd093631882e483e315f418c41d988ae1ab446381f0818f115c90a886c80d7022c029401580d6031c00a81d910a2127a00ac01511121f0c035401580d618b400a839b0c3d0056035862d003a00520f3c8c9209103de1f9854b01ed07662a7866e832b41ac0c7c6c120d1052689a86c1226503e62fe806387d60bcc2e382e700c6076431d8217069901ae03580c7078e0ef425e40938d8244d2044c3250dc501ae03581e71f06079c035809301f202241b540f98126079c03580c7032a03e42a7805d031e05247da8f91063a07bc1358ef281f3024c063806b03ce06540698fc11f7a3e447b9801900460c941b38e6f1ede1efc33787230f2a3bcc299923b1ec9024e0f3806b018e024c12680f91f0d024e0498f86849b01ac0f38fc11f223e1c7b9832503ce01ac2fe87411ede0fac17982ef023613ec7cc80c701a6093425d84bf002e39bc779858904d61f9c0f583c10ef60fec18182b10531093608d84f504b2031a0f3c06b061e1b0403580c703ce09347c9808900463dc2126c0d31f7e00640118e711ee213fc77a833d047e104c7db41e7818e01ac3608f89023613d427d81e7123203b20f3cf89023613d412c406b803e01aa0cac7cf110614342a7866f032901ae03581e7219a01ac0f382418d82433a0f3c06b0bfa1d041a186c10bfa1d04039c01d205501ae00f80c700d617d42b8801d00e621820d1c6c12075063e2fa857101a6153c185805d049a024c25d84bd09ea13ec0f3840707e218a495d80df0dfa0b1419782fa80e7) (q (ReplayFast.packedGroup 6 0x43f429d803d0e5e2712087c2f7035d03fe20283a2819f033c36180fe819f043c1ef81a309ba1d3436187fb0f260bdc78d80cf0ad606be0fb865d268e13641d340cf8a72033c91d41a3875e492c02a883a832f05140cb410f8d86043a0cbc2f7030a271c45f897c831703e487880f90f1d05f601080251ed105d601080271eed0586010801b1cc9051e2f6841d0df618a207bc8290d8603da09dc78721f1046e00d80251cf5043e012902a8217009c2c840ff804e433207cc0ff01f21b0c1d9810b249620a2085c059074503fe88580f901fd041608286c10d8643f2082d10b01ff1b1487d40f981f2136c00d8ea8817f11943bb8445017d03e636084db01ef006c75340f58bce132c16a86ff0dad039644e841081af006c74f40cfa2160c9484340c58d861b1488540bf81ea0aa205ec0a1014743bc36090ec8143009c30a40978bfe1772049c63100b2123c44e844a812344dc3609138810f22e47ab406b86020f72014c4570bfa00a2033c23f08ae05d2031c0150e4901360058415042a135c02680bd07420aec5268824808f015400a81c725ca025c0c3888e808b002c20a80150762048c1d2859f052a00142838091010e16dc07f80a2807f17e426940298c9e1ab200ac015008e13fc25c80290916109c05f82ff07e500a602384ff097200541d8802900d600a402385710bea13fc25c8067097900a602385710bae13fc25e84b90ade12fc08d8063002a0b0c0508029007e084419a8b150aa20fcc0c592d1249e041419f87c305ea011404d83cb052e0b1c15982cb089e031406786c10125033e7ff90f5237e3d34348917e818b011c27f811b00c6052205fc04709fe0054245842b01ee109a031c04709fe10a425e84b906c6018c05f806780ce0da458a40bf80c6011c27f84b9002a0ec4035406380c6011c27f84bd097215bc2148363007e06bc061403f808e13fc00a83b125fa0d9408b803f0aed018e02385710bae13fc25c84bf097a14cc214836300c6074c00a82c3014204840338335162a08441f9818b06d20fec9278105067e1f0c17a810b008a4b4404d826907960a5c16382b30596113c05f896b241e0f0422a87e71eb2039478c40bf817e033c3c091f5018a464487091510ce63cea062c2030d8208848a940bf9fe23f3c2128ff480d7061402a80d70ded018e023806300d613fc25c84bf097a14cc453406380c6224c0234063808e13fc0318a170716011c27f85fd07561d5a035c563008d018e02384ff00520902023c047021e162c023c3b1008e17d42e180bf10a6018c0cb84ac80c7018c0628015017e015c009884080c7011c158806300d603e43d8913281f3011c158817d017e005403580570d2e030c1d885f510a6018c06280f90276008c8158fc91e0e0b9483c413ba19a3cac7f182e5228103e682a80232249031602385f50b861d8412a80f0817f02fc03180c50346008c05fc0c500c602fc00a8161008d031602382b100c605f403580c50f62011c2fa85c300c60ac40be876104aa01ac062812508e6178448c84cf0db214cc16584330f121fd49118023205618f478340c5a22e3cac86691330f5a4492049d16121e63d2c33991c0808f00543c6809301f2015c420801301f204ec02380c481f3024c09d806301f2011c05f801900463a1a07cc09300c603e405f814703470064743414780c6024c07c8023017d03e6049813b0f1a018c2fe88ad0512230407c8147209241a478381d91f91051e36a8147002e3b6a0a3c299064a14f43e880171cbd03e62df9054817f40e400b8eb8812704ec3c68063002a0ec43e18093092e08440a384fb017e03e43e087b10276030c27d8015092e008c81590751e0e420483e81ef08ae14f41e6920f20f212fc2f3852a81f3030c8929133219a3f8c795914908ae14f43c2896b0fea12fc3b584bb23fe47f42ab9141047a1c9c3eb894881271f0c07c88490c2e17e4031813b0606024c0119049205641d4783865720f903e609d806301860c0c04980f900c6008c82490751e0e42040f78173864a09aa07cc0232055024e88b912522664334795862f06224502031c1a303ce024c03181730422065c06280f90ec1065e00a83b1122e17f40db819680c7024c03185f50b861d842e780f9899e2312031c0f90126005403181b7061d03e600a809300c629ac00481b700aa03e41ce82df25162124163899506de0c742e482fb117a0e84189823d052e25b426581c50132027c43084ab04461efc3b887590d39018e04981a3054e097c0498047802a17f40238062854f0b7c256928b0bde0b1c294836f0f41031616f80c5095903e60d180f906fe1f2a0d7c5db097903e604980f902fa173c0d740f98126005407c82a70716097c46842a78c5a0024402911c81f3024c07c838b054e07762e382f305cd03e600a809301f20e2c0dbc5fd0b8e0fac47781b705e6220207cc1a301f23a3c00b901081f3024c0d18429061617ac0ee837f01f240c21bfc1a30a210c2e2889057207a414c77e82b58a7a0c9451b42038d82463a0d1c7c3012505fe29e83252475024e0bf81730422080c1cd80c3056a024c185801500ae0ec42fa885303ce17d41d880b1072e1b040118fcb20f60b947844093856a05fc0b9821104060e6c27d81a3077a0dfc04943bd80d6024a0d1c173018600541d885f510a6015c1de837f0345) (ReplayFast.packedGroup 6 0x13740828037021a18ac17b877d03d604640b988b882330ac48d2410d8e3a043429783250ef222e410f87bf242202cc39a410da34a459c8e991bb08f23d5c09a9293230a0c7422b83d2819f031401b8805000e033c29786c100363b92067c805000e4694086851c818b033c0e2822b018a011408c422b838a05860238160838b1b1401b81c50d8646d20e2c2e1004a0e0c39f410d85ee1862079c6c122b1033e023803705fa21e2023c0f3021a011c06781c50e3e07dc38e80470ef200a445c41f7a2ce3d5c01491ba838b0714067c037021a03cc02380cf018a0466362871d0d8609e48e2410d806e04640868534828b07dc402410d821a051428e41c5806e0154152851a82330a6c01b825f021b015405885d912ba0fac16c85ae819f01541528878815f1b0c7b140798d8245ea035c59900f100de01b804580ae0a1c079804500d6175c2fb80af046e16cc1968603056e029417785c1106e078a035c04501e6015c14388971312131c1798867014a0ca416383510469011602b828705ee21f444b89770bae0c542c34037819e1c5c38e803700d6033c39b80370bfa011c0678049021a018c3bc83eb05ee1cfc022853d0d820aa2022c045230a00a47ab4045808e0114467410d8bfa0714115873f12ba005c14b40cf8f1600dc0238295007a033c38e86c509ba085414c86c30a72043413c9194821b42042fe80451ec60464777823f029a043449a835712390a662fe8740852b00dc0e285fd0d861b1406c83eb05de0bcc1b5895d053109e60148f62819f00dc03580490f0d011e0238160806f00dc29a829b006f1c7401b80cf04f2137408282950ef10ac60129070852b0a5429e86c120060aa607c8f54852b009483882f705920e0c18e82cb099a3d5a13cc71d018a1b0c36280250e7e0bdc1c182c905960c742668f62819f033c14a42158d8a1b0c8e240cf80aa065c17b80cf04f24bf20a8c151042a09e20ecc01b004a3a2207cc23f082d00de15382a9006e0a5417b83830592070c16a80f906660e4c14781d885530aa429a829b05530f4414a4037806e0a9e14d853482a317dc1fc821502a10a6e36186c523690a5e77386c11dc900de01b8295804a1cfa12fc6c30d8a090600d8eee806f016440282f7030a00dc0cb422b87d608561798214844317dc2f142198d823f2210ac2ef06d507de2fd81f6840717b410141f780b2124414981f6840324f412e820100a508462e580a48407135c1ea41f7813211040f241e781fa1d0407040498ce2012408280150145075619888ae80ff01fc14d81be838b0ec497e819705ee06140ea84e4835f18c422641618bfa2014401848b00b20e941f582f702ba0d0c41f81c0808f0ec497e85fd1006122c1d2804707d6148401d82f700f2141a0a1c53d10da191491d411b80ae18e424580610f46116c44683f306d20f2440240a190ee0126024817d0092041402180a10f9e05d417b88bf0592070c19681c5014a08040b040a1a6060bdc0ba4049828610a408d8105008601240d780a1018602cc3fa920b004a407400d8e7b1dee115c578810b0fca4092050c04301e6015c34b40498086012405040db80ae0ed40028331066e0614137814101b6151c1a941638722058a0a1c1430141072633c854b0a8a024c07a88a08287050c4708105008619e408e830d03261b940e2c87d117e09f20a1c04302862382024c057009103ce143815f26060cdc43d85d705e603cc4c4411b823605d408d8105008605f40c6c8b704e20bdc1649303031a2a0c45f810309ee136c08f411b8236010c02b874f1131046e02180570e9e012408d41a38a9e12020c0c05f076a252411685450a9602dc049416387420bc441a41438c72017c46b8143050e230c0c085b30c060adc06088e50149050e46b828705ee230c454887c822f007c8624049822e208c1438049011e21f418a8976822f0bdc143889710fa175c4bb831507ed010e021887681af111c265811709ee1bec29840b789960d12021c163038a035c08283df016e028417b81a30cc60bdc0e182c90852050c199888306e21fbc4388a83008613f424d809a816f072406b80b7004e079c00d8e9683cf1d042fb81e70036395a0f3c47907be115c4eb801b0759076610c8870839302dc43790e0838f009481040d781ae07160d780250c4906de25d8649097906be012902c81c3153c25d84bd0a3e142c2cf80e081af035c47040dd876a03720d1c2f707060b242e583da81af035c0b1c16300423e120b1c0210e59035e06b8105014201643a082f7070608b416486630b960b5409c8545091e0f64441896481b70b1c06d814081af035c08280b702c622640c5c74105ee03f43e78a83117e040c27b8143023d058e1da8059000a043c009889902870bdc1c182c903860b4c2f88332821f0ed42a780dd81ba12ea07cc2f700b220142e58037031220d2067c185006f040c0848117006e072428140b7819e136c05b80f881ff000439e843d013903e600d8ea4819f02dc87c8787016f02dc06790d509b602dc00d8e98819f1a9c05bc0cf09b602da067c0b701f2033c44c811b0e8217dc3a840cf819e226207bc22b0a16168c0a140cf8236065c0b040b7831603e407b80cf016e009c86240b7816e009481140b781fe0f7c08783a31fa6137478b814d05ee43ec1d783830592070c05b816306ea))) (q (ReplayFast.packedGroup 6 0xb8e2f782e30416072a083c54b020d0dde1d98a7886d31cec231424f86ca093c16f85ef25160b1c1968329014a219437e80a712d90d9616f82c7251617bc29480a70a1e171437c4363804e008c8314271804e09c21abc02715750d5636080191dc90d4e386860686a31b0473b43118622000c004834780320b9a188c00300120c4400c8296868b009c55e40af8d8a02ba1a1c2df066d0cfe0de88bc85af007c180420985ae26520dec1bd04122654052433d802a0c9e36090a0849f093c10488bc86231f0c0138310862f00547fe83158d823fea188c01500320912032c06502850c3e4598f48860714f406342e982521dcc3074283804e1f7a129c63514fd025e31d8096848b3b5c3608ed4839b0024106861302f106fe20f81be826f0ad477f400d8bde0034129882f12b20a0a025c1cd0c121e74025400d876a00343798303026e0912141c4d505d21b62122c2450de60c0c141825b13010a0e00682e905060c0a185c0270f790bee92b921105f50c0e26a87b285f7115c176c49510d90a2e00f8e6c84e709cc3ea427180323b5a135c02700462002115c2ed0fe9085e0dd85a50681046e00a811a840b07f410b41f380520fa20f3c747051506de00a81b683ab1cac0f941c5872217c20c6c01512cd05d605081c4822f00a4862400f8352003a014c02900e501ee121807a81b301cc06c81171efa00540ba8f7a822f225406cc0d9031a01cc08b418d80e6007c448418b8bda21fa0bec1ab10ba145209dc0bf076a17b426892690bba111412884c9142d041e24684e681b301cc00a8021003e430a039c0d9001e01cc7be80151ef602842fd874102f90366039800f0042007408382f70276439c06c85f907d504ee00780730042007408380150e8217ec0e24107a046005480f4073801e225400784b301b21b0c01a807281b3003c033c0490275003e06c8107001e019c0c6818b06ee075444387ad0ced07567d287ad1de506360338107031a075435b418d80ce0c3c30f418b802a079a083c107061e019c06c87cf0c3e0bdc45f82c9038609f418e887d03d609ac36d410781b2019c18787cf020e187c17b8a83117e040c16481c309ee09f443e86b70b9a0cb4102811e820f187c08386b6801f019c06c830b001e136c17d400f81b2019c115800f068e0bdc13882c9027a49a2007c18b0456019c06c800f0c3d062e115818d0436019c06c818b0c3d08ae06c8025002a136c115418d861e019c06c8015031a3e2c26d8302831b019c06c818d0c3d0c3e012830b81b2019c00a830186023e82181c01b1cd10c063608fa285ff142c169c44708de080a159c33d22c109f61b8827d06650a46389832680cf0084033427786ce1d4a033c0d900ce17ec3a08015003a04fa0f1c015027f418c040c6c120c1019e09f827703c6020406c8015236200548ac80671e8d04fe13b808101b2005400e8291027e11f48d84291802a0754830413f81b204fc21480150f9e030c5d187f52446418417b88bf0566043213bc0d904ee007400a829084ef036400a80fd003a036400a827703aa0c0a13bc081003a078c06c80150f9e0c0c17b88bf059209f408687ab24221b042798f4883c7036400e827703c60bfc169801506010bfe00a818d20c109de00e80d9002a09dc148c29105ee0e0c16482cb063a1b048ad84cd1e91003e3e7800e85230054181400f87a2136c17b8a83117e040c27b800f023d09de06c801504ee036400e8015031a0c0a0f1c01522f504fe00a91b481fb1b048d9408181b2005400e808101130a448cf4081802a020404480fd0e824182044c08103c60b4c00a91b520c242841c1832505fd020600a808101fa1d041814081802a0c2c09f808105ee0b240e1831d06660dc4438810d03d61ea413591f51e923d140448f0a827f0c2c09f41e3802a041c8304081802a417c83183d70f9e404c19287c70102078a0c5c4db03150c2e00a810706071b04831427189b60bdc45b8a83117e040c13884f7023d0b4e00a915885231b048d042778d8245f20f1c2770e5e27d4508845d250904fe00a830281b30364158802101b2078c00e906f027e1d020f1c0d905a617f406c801d07d60bdc39c41078c721ebc083413f8bfa468a01ac2f7052200d441a40d981b20b62083c2f7061a0e0c083813f062a078a166c63902be0b3206cc02105b2036414d413f83aa0bdc02f88d7020e04fc0f140d9803a17f406c83ea86071b048ad4301a0c222bc1c1831d05ff0b2c2668f4685fb473436091ce820f0bdc13e8317020d0bee00d8e6e85cf1b0c3628eee85cb0ac416cc6c30d8a3f02169c6c123490b0e43c851a81b30bdc06c42b384fa0b220d1c0252035017602e863103450aa62f682a8833b14240ce851485633ec43608fae85530ecc2fd92b4854b006c74342998d8246b214ac015052d0a1e7a686c11e9509e622b84551e31097e2fb81f6846f117c12385bb0cce1bb2115c01d002e39aa10fc53d01f107de1da83f8838b012487541738c42454a070c10f01c105862f684d124d2285c21d831907aa25641aa852107321c0c3494119804a4122086c383081621f2067c5890719031623c885e808f005c76a4037809243e2014c037008e0314067810d0232011438e81610ef222e401486c105fa460a0b0c1f705fa461208cc0c50e3d04360b080cf808a1c7402380c5019e) (q (ReplayFast.packedGroup 6 0x47fc769403382a2134425c81470976165c00a850b05aa0e1c26d811f0fde0ebc0ec825905b6205c29983070a0a1ddc2f682c10202050404180c30aae0f240ee861b0c2209542ee803303ea10e418a828306370c6c0a4428380760a0a18ac02700360ea472c8eb7056a3aaa0fac0150c7615641bf81f480670b5416d801501a21acc3358559127a00cc04c81f583ea06b2154c31506a1054626884bb097217b436c86d704aa13220a3c50509a212ec25c801500e608841e8815108f60aa40a3435189b60e1c1a881d883d317dc0f4431583b20e1c00a801b06290d363608fe2861300840d64147817e04ec12c85d7028d076618484db03b200548318345802e3b5a184c3090eee1d3c28280e907a2233409d875086130c243bb801522621d3c1a0c01b1d750c6e8958f231fba1a0c8614309802a136c138430182c6023a17fc45723fa2a9437a42d980363962168d1191022433a0c3c54d030e1e92151c0b32426226a14ac2430dd90a2605090c284af171c17b83830b420b22091c35d0a5a048a10bd28b040a0bcc1a64201817e020a0eec4d1142e49a43688255091106b6100887300e606b40ee928a840300540138300838317b450b877709a20e1c18c875106b64c0c1988482835b029c0d68872814f01cc2e781a50bde4a2c16f863f05e60b1c99586d706661ca405341ad80761ada0d2d28b05be26542e782f306ca08141a6416f85ee4a2a08dc5010b8e046c27181fd10fa20f4168411b8b8e07f408d84e305ba0a5208ec6a50486117c347411b83fa2062087c14500e5041e29384de81d3065c03940e589d621342e3830881a30ed416740a9818603a4144407780be014e240807704b20474223852500a5024e013801f1f3e00547d6408d86820dd410b408b8f5e046a030c05702de122c03087af08b615541f9859d01520702024c057011a043c146807d0922041c07f80990546010407282f10cc50106020808f04ae06940684041918601040d640398092432a017c02900e6016424085450a96024c2928447025621040a283b3086a00bc2e8831b11e6080401c808b03c9080604a81db00a500be2ee85f70402210c017805284032534334835904010a563e9854084e717ac2e381a709c50116022807284a7015404c4217842e1b9c1a04105802a007c0828fb083af17b4026801903ad093600c855b03af00541738ee68377009c29a40e981d2009c2fc85350bf20e340744169a48a29b427c40e981d21b1407485fb00c504963628062821f0a340ad849100fa05a434440e98bf60242073c021003a40ca04bc44d0eca112a043c40f0899018e3619148807f06ec403869a807700ec082803b012e007c00a82b08077025c073803f010e00ec36286c301d2034c245812500c608fc8ef841323b103a636186c500c6204492b9211238a115c25a886c8077025c01f8087012e039c00a80e909160494031823f021e09341fa83fb00b22014408803b24ae02641df826908be1c6423a40e9812e039c074823f021e0054408868b0ef1043e00a85f50bf2145c209873681d3018c04b4087868e03a201fc09701ce00fc1a3810f010e041600f82d8810f002c03483b125fa018c11f83110d8a1b0c26e81d70ffe17b4404845107124712031c015015d00fe04b80e704a60054161803f002a156c03186a104e607bc23a86e880c7005409a800b0ab60ec403492fd00c6021c14a81052396400410f91b6810f005411f8086852b07bc20988f5064a474a129c0e9012d043e00a82c2807f03a400a803f0585041600a8f390ab63d3a074c0190529039e04b8311002a041204bc027054e025c013825305ae0edc07380590e1e001c18881d3108203a4009810f061e08fc40887710cb60bfc3608ffd029a47f42dd8451235e03ec3188a53043a035c2ff42ff9ff60bfc0a685330b76120431891ac81d3008c040836281cf0c3c3d68088800f186407480e709da001c47b42e19ec21b147a940f19ec21b047af40e9a5260b8407884d50de6160407442ad8f161c5a107cfab0d8a3eea0dfc6c1231906261d981be815f02bc0434097812e009c16b4097812e083c161410983860b2408489c703120cca107c097041e0ab4034834700d20d12156c2ad071b009c14d42ffa36a03e485042d38d0e42c2156c135068a101401391971ff23d048d2821f213d083e04b820f0622009c278420f8622207204bc097041d087602c80930a8a2152107c027040503d642480f4840701e48be40f581ba153405b80ec812f49a41c68097027602fc2eb863502c2051c12c409784360bfc50b92690b2e1ddc2f684d109b604d41da81d3012e03d42ab808308f617140ea821d0ab215cc0b186d1023e184421687ef07f20ccc052863b059219ac0ae82ad013903d62cb87770bda134409a831103a621243fb844709ee148c16980f50936080c368865906b6128c42d820f12aa0abc45a892b0135025e50b92690b2e17b426883b50bfe025c12483190bba194421f871085ff04d426d8a1724d2165c2f684d1076a0e5c16782ff0aae15cc36c82cb0032009c72d8ecf1dae0eec769439789b604d43a8806b06ad0e3626d801907190bfe50b92690b2e212403582fe871b0c440138e9c80d7101406e818500d6151c36784f701d9094e18881d3017906fe2f08252809b269420a8069037e01321bfc1a50139) (ReplayFast.packedGroup 6 0x1e44034876b0b7645f2098c299235d04ae09580910f5e0c9a095c0910f5e428a092c091024a04047d141258d8a024408081ad1f39040600f800481cb1c0425140cb803e06b2061c015018602447fe40c3802a1b047fd8091804e0012022c005004e0c5c1564005808a000c0008005008a13ac2e3884d014a0a141968265037208d2022c045000901de7568e591d16050c7394005824a0244071800500cb005408040058036032c002814100ae1d3c1c58005800e0194002863702d901961da802110e6001427c823d00ee030c239812b01ca3ad448b802500c90396002802110e613e411e828d00ae01dc0a4840301ca3c92095c077029200844398057000a0a3427c823d08021eec072c4770ff9030e03b81490036030c75a84010a923962061c025076a0084439800509f208f403b8149122e019420085490f75025e36080e280cb05247928fdf206a115c046877323fa03d4061401181c600cc191400580220014198930300b6008443981fb01b622d2008c343000b004400287c30a3100161da8005076a01dc0a48021003621cc071800d122e0b640328e728023005403b82890186025c0718033224601dc0a48f29011a1dcc0084097802a0a2403b80c30292038c05987f50ed600460038025069a008443986c110ae01dc0a48163114207b48a040058042006c4398057122e00140088eac80930124365407781ca025c00a815100ee0a2433c863902560c3402f8131028e052c299831d01c61d3c1a684530d823cac8929141029a48ec0add2210b7501de0a8814b012e18e403b804980920dda0a8c7c30297051c04b81310b5600cc009830d0652093a0a3c007012f025c07280908263025c0728131012101fe2f4807e8263005407280e3039221cc0108100824f132c36b8523097102f600a80bc81cb03940224097824a12cc072802880ff1ebc02f863900fe119411780870ade1c9c04b890f04750456791845f2255038e071803f0f86433a046c4570ffe1f9c176403f82a2449c03180152262023401f8f2c81c7018c00a83412261023608a8f2d02c20544893808d08a2038c8a18631089606bc8a486c3227215140128021207621cc05b848e822b058402c80ca81c7117c04640cb804221ca046c01b1d760094010903b10e6201400490cf011a091c11f9143223245240c08192807f052422b801b1d7600fc3f187f9085e00c4559802507c621cc8a3903b024e02343069118807f052400d8ebb07be0edc2bd913f004a008481d8873028e00fc11f9118811b0edc06584bf011a1dbc3b687930f521f8c0d881b5077e051c0f582cb07f605244868fe5026212ec16385330a9e0c7491d908e811b032c25f83b700de052c0468115036a3f943d5813123fa495c84781470976153c0a440cb87864c943f182cb0eda01bc0a580cb01c63f92065c3c30fc61db499282cb24ae06a48fe908f058e0cc4168408d829612fc065808c828f449c22b8dc907861bac25f8513028e1eac3b8921100de01b4436842f0296159c2578585022a0f147f2880f098247f429f4147a24e1bac1fd8457078612fc0d8815b03d61dac48687f51fca21b45448130807f44c48938149028e100c75d83fb03523cb422b8057007e451c23c8ab30d3e1fd401284bf0ed6488c905903b02b608f412391430c660c0411c415b80de06d40a589a3011b04547f2403f80ae17cc146815b0c6e13e42d9808d04ce00fc1c986850932121a0a3c1a91e5a07642a4914708e617cc093911900ae0a3431b814709f1049e37587e323ea031c2998457047e088c302831d024e052c533908e83b311e42a48f2c8237002408d41bd841606f2026c5ed0099011e1ef804681cf007c07341cd835a0b920d0d2930c3206840038028838308342f285f30772189c35a81cc83271b0c89c416182c244c20b6c5f303ed058600a806282a300cc031c0632271051e2d9803e828300cc756413b910a447c00a8025223504c689c84c1224d047e89881018d8244ba074c117002a430a040c017207d01ae171832f067e000a023c357027500ce023803302a20b5416d84d1097217b418c82490a1e02fc45081c0808f00cc268815105b612e428284db03b217b400a806b0632092428780bf023e03a408080810d82011a080c4d1097200cc035824903b2054416d85ed0632143c05f811f0a0a136c07480250d820a92035c1010262005401081ad070e02fc08f84db03b201ac1ab813d804a215a09dc025127104c601984d102a20b6c25c85ed12b20c62080c033020202fc0b0813a8203040408fc0330ea1040626884bb070e054416d88170eee216c25c811f059222d40808140823f0544165850503b2005418e808f8d82028c18784cd22b101d643a850a8067134425d815105b60b2c29984b90a0a17b400a814700661714223852307aa1b4422880750a1e04ec23482010cb205d413b84a303d6023c081822b0861040e0a4803b22a9023e0a884d109760e1c16d88170eee00cc22385c50bda12e429186d10a1e080442d813907aa196425182af0b2e005403a813b08d2126c183844101320c22041c027029100ce0a382a902a20b5426884bb0a6612e42cb850509b607641c380150a16047c12c87ef027200cc1648103063a05b409e81931256030c21c808f02ea020c013801b1115020e18d81310f221dac00c830b1cb6)))) (q (q (ReplayFast.packedGroup 6 0xd8405d81b681a3069403980d100aa0b0406f81870a8e03643be81e50ba2175c06d8253056e0afc334803308d5036e00a849a81b3069403980d10582061c1758089002a077c15e82bb04a62ccc24d40d1817e015416485cb0a6e0aec21082530176063205fc08907060bdc0cb8185113e070c1084089865e4aa2007c00f00ba0222007c00f01130054044400f802a012402d800f002a085c051400f802a003c02c80bf0e1e087406880b7027d0346318800f00b212040d480bf0e1e201400a804901d60684009802f01fe112c274826908a2027c187823f1196059a061d35b0169027600a811e80ff000404e404d809a01fa060d19b233204748ce409385020a3c0524077802a3fbc17d8ff680d7152c10e4017909202dc00b80ec80d303d406c401789fa153425e400d801a001c00b85ef25161f0c16f8127010201a429486f90af203b2034c00d000e005c3e1816f0622052403482df058e0c742f7812700664a2c17a8163002a0344071806b00ee024c00d8f228127012400a801b221e3f7489582e9211502061b084fd0d9d01ae2f980030bde08240de806b014a0ae4211862680d30c44019816f0f8602040324017801a00cc01a8017071600cc00b8049007605ca032c049002a452c01d911a802f01240068035002a12cc00b810300a600ec03480e880a7012400a805a802f009c00b8049001a00d432f4017800e003401a803b0292005c26e80530f5a1eea029c03b006a00cc1da804900a60b3c00a87431e220c0c17d82d080a700ec0608fcd21920ba47884017804203d40d6400d801a024c01d801700a6038c09e803b00c9005e01d80150f8606940619033002e3aba061c1a50185011e00a80470122002453540938126012400a805b004e035e024865e819700cc02481728127014c188800d0092069481787c30955014e2fd80730526131c315800d076a4bf4019800705e60dac4ae8012801b024c029800d040a1df2006c053001a030e3e180468103006c756400d80a60c4400a800d2066005c3e18eae801b030c04980530066012400a83ed0ad2003406b80cb01023af206bd013002e3a42065c0cb20ba04dc83140cb868a0c9400b8e751d8a050c72d40c38126014c1888015029241642b480171d9d024e02480a7002a0242029c01500a601cc048c0e704d621ca041c025205d014e01980490106014c0b9803b027640c2029c05301a2024425f8083000e137401980490126052401d8feb0ebe434a049c049002a024c06080c308aa483c026853d22b5030e024801522ae009c88940c180761eb43178f268127012413c83c3241e1f8c29e876d1e3a3f5c86d860f2209024600a86ba8117005423d818c810f0d840c8408380a60054315877d04420a4c17986bb040e09fc34080c1013606340b5833480a7001c26e8033009200540b2805307da17ec3be826108da07ac041808701160fbc7fb8f3f2336053422f89788117022c02480251e024194820906706fa16b2045c015038e4392043c015010e022c04880251fa243a41748f1481233f0c77b82e9204d022e024801503464342043c049002a021c0458129248a06c447683ef004a3bea045c049002a455c0129044810f00543d6862f1e8600947824083809200540419179229645dc86e840d1e6d020e04180252099020e012901d207a414c2068efc80a700cc0298049002a040c030807f8092005425980e9221e446c034c7ad1e45018602480150076016e079915a80a7020c026c049004e042c012902f20621eb477c4049800a009c026803300b6005409f801500fe014c00a8049000a018416582c504060bc40f7830f011a01a40b482d680c30054029800506220124214806109ba01fc0f781b30f564914908808722fa02347a440878d8245ec37a830e80ff46ac36091a880d301242148015000a014c003831100c213740e985ff018601a435986c10a7a1a0c8d64061800a00541da836708c21f14550806101b60b5a030c05300b60014024801520be417482d81ef079a3bfa026c033000a014c02484290622005402684dd00c2001c0b180c300d21b0429e801f035a22848d68683061d01a60248015000a014c00380c322fa007c18781ad011a053445087730b7646ba030c05b03c5013602d8015027e001400c8015009a091202dc0230009014e0028311002a0244051404d81ae0cc402d88490fd6037a024c005004e00540448007000a0c440208049019501060268053039201a4026805300820e641d08391000a018402f86390766074c2f3815f12920b5441a87f300fe17fc18987270d1a021c26f81070222039203fc39907420da496f4069809a02fc03f40618c720054030880480a704040028311006601a402f863900a501a600985aa809b0014188812500d20364092804d00d301a40f8404d8116013400280190515013631c812502be0054026808b008a04ac04982e10d8a464c1e791da8127024c002412b8aea42a2045c12501160054166408b824a04ac098806980d2022a098c125002a040608082e4825704940958045020207c431c80150d8a083c7ca8ef10caa053411b8fa8825700140228125002a075c0f881011f363eec7d883cf1de9049604882a7008a0244002831102ea049409581310cf20c34299831d02821b047a38033029a48ec0ad917a82833d240a6923b04e2) (q (ReplayFast.packedGroup 6 0x1bc0d5829f02aa131401080ab1019007600e8039001e000c012907a80a300948334039805e003c090800300920f4417b81c30592475c067833304fa10044b181c50fde21c4384900b019205344c886e1135100be0078241000e003c001801d005e477401ac0490e820bdc12b85fb0afe010a017c00f004a420200ec00f000e00ec0714007804e003c02480e3000e026c8b64007801e012401380e3000645cc2d687e30eda001c0128fed209605340b785bb0069003e0138025009200742a9801d001e115c37a87f524162bc402486c10fba0f4488b401d801e115c37a87f524162bc401287fb0f260ad43d6817f008e000c7e390270b6216d2007c027005e007400786c1007100d60508035217d00e6024911722c20f4417b838322d60b2c20084852516023a017c02f003b003c01d801d00721b044088003220605bc8a04039803a0c943ca925700a210041e084bf0071014600e803b001e011e3608046809b000c25b4039897614cc91d8038808f000c8a083d123a900e600186c1000e402200ec3250966090c22f86070f7e1edc3ae877124ae20ac0cf806d00de47f42d68509077e0f0c939864b095e159c1ff84bf055612e425d84c509c214cc406880b25661d9c422881507021ed423f81770e661652007c00f003a01240138082805f000c02488d4803b0c9401d84b3005e090c22f86070f7e1edc3b892571056290c8fe806f0a120f0c1df864b0ace144c262880d000e1d9c7e2801d070100be01d8003002f009481b400f804a001c0c782190092029c02c83b70e1e06dc2998553029a03e4097808f047a081445e4003801e01dc003800307da085c050802f008e137402680170f5a00e419284cd05960e0c01281948073001c00183ed001e085c0508077009a005c3d6802f008e006c0128edd00ba41aa00bc00700060fb40078217014200bc02384dd002e01dc035801b00a239840128039119a3c22035c02f050d0176466803880a30c9405984790d8214f43fa925324460094134810d1e0d01360198731000e000c10b802f008e137400b83ed001e02840198077047e0134466802520ae0a8c826404d800e000c0078217008e00cc01c80750b51011e00380030112036401780070172000a01cca53000e000c12f802f0092029c1f68033002a033c06a80bb12d2022c35d82f303c2077c265808700fe0142017c0070006085c02480a70bce00cc318805d100a016424080cf002601ac01780b7024e03fc16d8092802f00e400b800700060fb40078217014201dc02388110ee210dc03b800700060fb40078217014208fc0198049014e179c318805d00b21204387802f011a01ac22880b700da027c2744047800e000c1f680f08073001c001821707da003c050807700721eb40784039800e000c1f6803306f5005e0038003042e0fb400780750036009474240038122003403b803b000600e40a480e3002e1eb43cf401780ee00ec0084003808e024400787c300064a2c16f88bd00020b1c026808106120dbc024800d0efe179c00b84210666057494d8b150979013616f8047117a4b8436e4047801e012402680032516096c423836f034e0ccc0b18046809b01dc01d8091029200cc0268091001a01dc01d823d01c6003c00b8039029213743cf821f05463f82048c01501a202f402c8090817b039403b803b017a0174068863101c6003c240853301b50396068804900ba033c16f86dc81b7009477c8fc501f2403a068c0b704b212f448c849c8117022c19a40cf87220e641998906811b18c4024808d00e600bc250408f821e028203bc08f07da01dc06b408f80ee036c04780968177033c0248015058a070c16485cb07d6097405d833306e2175c1cf86cd0d7600bc4b240cf8bd60232047c00f004206b401280db0066012404780590e1e087405b88c8811f003c01081ad011e034406780bf01a9033e0078025019e036a06ac04904ae0bdc3a083830386172c084825d09fa0e7c366825501a9036e007804901a2032c04780db22ea45ac2008021004a06b482482f7017e3ccc3318109212a13f4181821d22c1036e0248077222d034603b804901a2445c068800f00920f4408c40d18d8201dc007804901c6026e1e880252095023e03b80490cbe085c0d08075011e026c067c0491191026e012800e811f01240478ec080eb01cc0cb8074811f006c007408d84e6046c0fe828f10e101de013800e80c3012402d400f80c2003a03ac073009200541c182f70102042405b816305b60b241b98074801f0274007842901a2023410b84dd034200cc007842901a2085c16282c700920bcc199834b069e0e0c18e80150bce003435d85290da605d425f84cf0bee023c0f2826900ee456c7978fe90286452a03bc015001e10a411287bf061e01dc067821f22f9023e30e84a8811b0b6c165809d01a2003c2148049002a00cc10b800d09ba05d404d81eb03664914187808d22fa452c192808e8137026c02480a705aa024c10b85e70066005406d887d0bae1aec26786cd08d619b204dc049014e0b540498217002a4a9c49e825d01b621f443882b90d76021c366894d013621640c640db80e60794410809281a3022406880d987420bbc41a40d1801e10a405cc8a3034a01cc05f805501120054052809301a20b1c05d88ab012a063405c854d084201cc3be849a8177) (ReplayFast.packedGroup 6 0x260038009035a05140064009809201c40534007800e003c16482c503d2004c00782c50012000c07180d70d820b7c050857f2281003e00180330092004401d800902e6129400788d88023000c00480110036005c00d801d000e1804023401b8036007600880e28037004401986c1001244940078f2a8027009c0044011800e000c024801100e600cc12f81a1003a004a004c01b000e164c004401b80120044039801b003b001c103858d009e0bcc1778221014a0f4400180490bc2097c0d0813903aa25a4093863b010a1c3c076401b8012001c008807300060124019825f0342004e31d8013100900462e780068013012400a805b00760272003c0330022001c02480a6800f001c00a800901fa46c2004c007002a006c8be801b002200240038003002a0124012802b005a016407091ab235e1c3c067811d0486117c00e8963097e1bb42a288330bb60944922875d0d2a028a016c007002a4682015c003002a0bec22b883123560a548d74025802a3d2200dc015002200240038003076a0f5c00d846d004a4bf402a80bf0056151c01684bf09721ae4264802f061e000c00a8031233646648cf86a508be1cbc6054031802a1eb44b680a2805f005403c402d8012001c3608003002a46a48bd91ad023a3d1a015c015097612f406f81b70a3e03dc19585bd0dbd00960048007002a009429984bb097e01e40038003002a0cf429e80c11e7d00960018015067a0c9436091ad1e8e28dc8cf401b802a038403c86c1000600548d4801b235900760db822d0e81006e00a86a5064e006c121830e8037226c18787b708be0f82008c0090076001c001801500920194894912d22561a9479181150486047432584bf106220cc25d82fb0eba040c071889b0a9e422a004c049002a016c003c0330022001c00e8009004a006c76540258d8200aa00ec0110056007400380a1000606fc2bf86c105ee009482a402b80220074003802d014200ac001918f004a00d482b402b8b52000c17b838305920b2c18e858f005500b6008800902de001c2d4402b80363b22004c5c70006012400481fd0f92095c099804b05ba25a2008c007002200ec00ec0cb000f0074003802d00360094017802b0ba900be016803b0f7500ae01a82f700564a2c72b402d80923ccc024826c80570bdc2bf401d800e000c3204007876e000c0248007001e00740158073014200b426e80bf005e46f43d69168805f003c1db8003009200bc8b7838505f2457a017c00f00061eb4028402d80060054070802d216d00ae0078007000600ac85b8003005b1b0485a402b834a0076013800f0006450c026800f88be007425f83c30fc61fe4007802d085221b401880c50a6600340038049005500b60078007009200b400e800f076e00bc02482b2805f133c2658003004206b42478059107100ae7c78025208e0374849401d801e001c00e84bb0a66031c017401d80561c6c200840307f6003c22f80490072193411e824706da007421480431d7e435c18884e32221010e00180490086003431d404380920ed4021401d88be1c6c01c86470d461934123823d0976001c02483b5003a0174021c5dd04be17cc021831102f23aaa02ec007003a000c3aa85d70c461b241634039897614cc0038831242221b401784ba8057003c0159211000e12ec299886d005f0124016c02d212a1b0484b402d8092153c159402b80921eac0158671005a0b2c3218229008500b632986d88057003c20080490fba12ec024800707f6100c200802b0a9e12e42cb87ab002a178436886d90a460b2c28586430d62012403483110226003488a402b9d1a424484981c1031202a200ec04922ba153c848400f88be001c121800f003a01bc3b888310a2a15943df81ab0c0e0d7c19d807b02e1007600784bf08be001c259819b0ace00740ce817d0a2a20b44188833173a1dc492b875d14860efc303829f07fe0ff419c835f004a008401380b507c60f943ba935b26aa08c43e6817b04f612ec299802b052219ea015c74b0cea1f6440d401d8ace090c22f801d02b208cc261886b00364d6c01583bf06921f8c010876d0702290a015c23310d621149ad8863101e4d5422f801b04860ff420081e7005a0a7452187710ed61efc41887f5004200941f183e50c0e192c42f835f0056150c0bd86750fe100b6121802d0f6e008441583810c9500b601681aa803b090c22f802f1486007432588330eba0d4a017c7710f7e0d4a00ec7470ace066c22f82ab0962007428483bf07fe1c3430387b90eba2e74012802107c60f9405a81570eea4d6c385870526aa206c33f859504ea05ea00ec7e323ea0d4a007c24308be0f0c34787e30eda47d440f8a4300de181c28a82ab09621c34119886b26b6008400d80b4800f003c003801d0486117c00d802f07861a3c3f1876d103e290c0378515055612c41198021018621aa017c007005e007400d845f0486003c25984bf097612e429984e100720e3c30283bf06920a843f087e30fd21db440f83e71486145401084a7016a0e5411940398036117c12183ff07fa100401c8833109e145432592730aca01743b787710f061e4c3df81ab0c0e0a84190831f0ac21c840a6886310d21d6c0968199004200949aa92b7271e060c03586ef060a053c066406b849603bc066405da3fa054c037403984861dcc3ae8a4323fa))) (q (ReplayFast.packedGroup 4 0x6c0018005004e003c188802f092e019c0018005004e003c012802b005a00bc02b83b10162011401183110062130401985330a721374198826f0e7d00ce001896b015d00c60018005004e003c012802b005a00bc02b83b101620114011831100621eac3b880af0e7e058c34588a106ce0bf48ff84dc8063000c0028027001e0094015802d005e125c02b83b1016201140118311006241c47ab91d300660d9c2fa84dd239605340f7823708ce0c048e740338006115c1d8868b1062252417e82470c861bb401a85170fea204a018c003000a009c0078025005600b4017849700ae0ec40588045062200c401984570d161b044a491d1239a091c32182cb10621bb417f833705a500d63b5920b134616ea019c003015d00c60018005004e003c0128057076202c4022802d00560c442eb836709ba22e417f8903028500be0018100805b000c0158779042a00ae0128005001a017c413801c804b0b9c004401d81a6010200dc015002f0064002401580061c72009c003007e00463628744801f0a6c0018534801b0e3400181ba8013000c14b4007800606940144003800e009c001400780a600ec001c009000621cc0108015001244bc00480968007000c013801500c200ec001c033000e0024006814901f6000c03e854508e1003600384290019) (q (ReplayFast.packedGroup 3 0xbcc0d34007800e0d642f78528800f001c00485c701261e7453d826311de17440e78001012a02642d388f2801b000c005831100c6000c00583110021002e0028003022e00a4448400580760012004c21b000b000c00d800d002a002400583470009002e00283b1001629e43628104801300540068005026a0074188801709ba0d9c230855d000a00640044017802a00340c58003003e015c3a78005026a01141888037024200f40e980230426009400b8ee31dbe3b9c72e81f30a7a05341e689731dc218cc2dc402580061bc2011c0570e9e0014126800306a9007e002801f00060ac2006c015001a001200dc2c3002a) (ReplayFast.packedGroup 2 0x1400180130001000e00380030051001e0d480018002001c0e68021001d001e005800d0bde171c2e7821705be081445e812301590006005800d25160b7c2e3800103fe089a000c2f7000e1f0c00483790bde072c0e881db03f2000410489550c05002600387c30bde072c0e881db00021082003c5c7000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41509 : (runProg 6 (evenMask 217) (s41509,get4 s41509 0) p41509).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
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
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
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
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 60] [63] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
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
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h57 h70 h73 h89 h104 h122 h123 h125
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s41509 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3675,Z7272,(R u65 Z20 65)⟩,⟨Z1021,Z5259,Z1021,Z1021⟩,⟨Z1821,Z5808,Z1821,Z1821⟩,⟨Z2628,(R Z6568 u125 125),Z2628,Z2628⟩⟩,⟨⟨(R u3 Z318 3),Z4172,(R (R Z7397 u123 123) u125 125),(R u3 Z318 3)⟩,⟨Z1180,Z5396,Z1180,Z1180⟩,⟨Z1996,Z5982,Z1996,Z1996⟩,⟨Z2819,Z6770,Z2819,Z2819⟩⟩,⟨⟨Z557,Z4871,Z7557,Z557⟩,⟨(R u32 Z1420 32),Z5534,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2233,Z6146,Z2233,Z2233⟩,⟨Z3098,(R Z6924 u70 70),Z3098,Z3098⟩⟩,⟨⟨Z748,Z5101,Z7749,Z748⟩,⟨(R u32 Z1628 32),Z5707,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2390 112),(R Z6344 u123 123),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3415,Z7090,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3761,Z7312,(R u3 (R u1 Z101 1) 3)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5288,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R Z1865 u104 104),Z5830,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2674,Z6612,Z2674,Z2674⟩⟩,⟨⟨Z354,Z4745,(R Z7459 u123 123),Z354⟩,⟨(R u32 Z1210 32),Z5423,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2028 u104 104),(R Z6028 u125 125),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2839,Z6799,Z2839,Z2839⟩⟩,⟨⟨Z618,Z4921,Z7592,Z618⟩,⟨Z1480,Z5560,Z1480,Z1480⟩,⟨(R u112 Z2273 112),Z6198,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3181 u58 58),(R Z6961 u70 70),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5145,(R Z7775 u125 125),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1652 96),Z5733,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2433 112),(R Z6398 u125 125),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3462,(R Z7143 u123 123),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z183,Z3827,Z7335,Z183⟩,⟨Z1102,Z5329,Z1102,Z1102⟩,⟨Z1911,Z5856,Z1911,Z1911⟩,⟨Z2749,(R Z6670 u125 125),Z2749,Z2749⟩⟩,⟨⟨(R (R Z405 u70 70) u104 104),Z4780,Z7491,(R (R Z405 u70 70) u104 104)⟩,⟨(R u89 Z1281 89),Z5468,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2145,(R Z6064 u70 70),Z2145,Z2145⟩,⟨(R u57 (R u49 Z2904 49) 57),(R Z6827 u123 123),(R u57 (R u49 Z2904 49) 57),(R u57 (R u49 Z2904 49) 57)⟩⟩,⟨⟨(R Z665 u73 73),Z5024,(R Z7625 u123 123),(R Z665 u73 73)⟩,⟨(R u32 Z1532 32),Z5585,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2319,Z6266,Z2319,Z2319⟩,⟨(R Z3262 u123 123),(R Z7002 u70 70),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨Z925,Z5184,(R Z7813 u123 123),Z925⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5756,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2475 112),Z6436,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3525,(R (R Z7172 u123 123) u125 125),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R Z244 u70 70),Z3869,(R Z7368 u123 123),(R Z244 u70 70)⟩,⟨(R Z1144 u70 70),Z5371,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1950,(R Z5879 u70 70),Z1950,Z1950⟩,⟨Z2779,(R (R Z6730 u70 70) u125 125),Z2779,Z2779⟩⟩,⟨⟨Z505,Z4820,(R Z7529 u123 123),Z505⟩,⟨(R u122 (R u89 Z1343 89) 122),Z5493,(R u122 (R u89 Z1343 89) 122),(R u122 (R u89 Z1343 89) 122)⟩,⟨Z2189,Z6110,Z2189,Z2189⟩,⟨(R u57 Z3003 57),Z6864,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z707,Z5066,(R Z7665 u123 123),Z707⟩,⟨(R u32 Z1575 32),Z5677,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2351 48),Z6302,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3333,(R (R Z7033 u70 70) u125 125),Z3333,Z3333⟩⟩,⟨⟨Z980,Z5217,Z980,Z980⟩,⟨Z1770,Z5780,Z1770,Z1770⟩,⟨(R u122 (R u113 Z2550 113) 122),Z6480,(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩,⟨Z3633,Z7223,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3710,(R Z7285 u123 123),(R u65 Z64 65)⟩,⟨Z1028,Z5263,Z1028,Z1028⟩,⟨Z1839,Z5812,Z1839,Z1839⟩,⟨Z2648,Z6576,Z2648,Z2648⟩⟩,⟨⟨Z335,Z4536,(R Z7410 u125 125),Z335⟩,⟨Z1187,Z5407,Z1187,Z1187⟩,⟨Z2015,Z5996,Z2015,Z2015⟩,⟨Z2827,(R Z6778 u125 125),Z2827,Z2827⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4878,(R Z7563 u125 125),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1431 32),Z5539,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2239 u123 123),Z6154,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3109,(R (R Z6931 u70 70) u125 125),Z3109,Z3109⟩⟩,⟨⟨Z767,Z5111,Z7755,Z767⟩,⟨(R u32 Z1636 32),Z5713,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2405 48),Z6352,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3434,(R Z7106 u125 125),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z141,Z3794,Z7316,Z141⟩,⟨Z1071,Z5298,Z1071,Z1071⟩,⟨Z1871,Z5834,Z1871,Z1871⟩,⟨Z2678,(R Z6626 u125 125),Z2678,Z2678⟩⟩,⟨⟨Z360,Z4757,Z7470,Z360⟩,⟨(R u32 Z1219 32),Z5429,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2044 48),(R Z6036 u70 70),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2847,(R Z6805 u125 125),Z2847,Z2847⟩⟩,⟨⟨Z634,Z4932,Z7599,Z634⟩,⟨(R u89 Z1497 89),Z5564,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u112 Z2280 112),Z6216,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u122 Z3202 122),(R Z6967 u70 70),(R u122 Z3202 122),(R u122 Z3202 122)⟩⟩,⟨⟨Z883,Z5154,(R Z7785 u123 123),Z883⟩,⟨(R u96 Z1656 96),Z5741,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2456 48),Z6410,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3491,Z7152,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z187,Z3831,(R Z7341 u123 123),Z187⟩,⟨Z1117,Z5336,Z1117,Z1117⟩,⟨Z1919,Z5861,Z1919,Z1919⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z6686 u125 125),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z475,Z4796,Z7496,Z475⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5472,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2164,(R Z6072 u70 70),Z2164,Z2164⟩,⟨(R u122 Z2985 122),Z6843,(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨(R Z670 u73 73),Z5046,(R (R Z7632 u123 123) u125 125),(R Z670 u73 73)⟩,⟨(R u96 Z1546 96),Z5621,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2330,Z6274,Z2330,Z2330⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7008 u70 70) u125 125),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z930 u81 81),Z5191,(R Z7821 u123 123),(R Z930 u81 81)⟩,⟨Z1751,Z5760,Z1751,Z1751⟩,⟨(R u112 Z2480 112),(R Z6447 u125 125),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3536,(R Z7186 u123 123),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z267,Z3876,(R Z7375 u123 123),Z267⟩,⟨Z1148,Z5376,Z1148,Z1148⟩,⟨(R Z1971 u104 104),(R Z5951 u125 125),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2783,Z6736,Z2783,Z2783⟩⟩,⟨⟨(R Z510 u73 73),Z4839,Z7534,(R Z510 u73 73)⟩,⟨(R u122 Z1353 122),Z5501,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨Z2203,Z6118,Z2203,Z2203⟩,⟨(R u57 Z3011 57),Z6869,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z721 u70 70),Z5070,Z7673,(R Z721 u70 70)⟩,⟨(R u32 Z1580 32),Z5692,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2362 48),Z6314,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3341,Z7054,Z3341,Z3341⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5225,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1796,Z5784,Z1796,Z1796⟩,⟨(R u113 Z2554 113),(R Z6492 u125 125),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3644,Z7229,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3735,Z7297,(R u65 Z71 65)⟩,⟨Z1037,Z5267,Z1037,Z1037⟩,⟨Z1846,Z5816,Z1846,Z1846⟩,⟨Z2662,Z6586,Z2662,Z2662⟩⟩,⟨⟨Z342,Z4632,Z7428,Z342⟩,⟨Z1192,Z5411,Z1192,Z1192⟩,⟨Z2019,Z6006,Z2019,Z2019⟩,⟨Z2831,Z6784,Z2831,Z2831⟩⟩,⟨⟨Z590,Z4900,Z7572,Z590⟩,⟨(R u96 Z1445 96),Z5545,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2249 48),(R Z6166 u125 125),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u57 Z3117 57),(R Z6946 u70 70),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z773,Z5128,(R Z7764 u123 123),Z773⟩,⟨(R u96 Z1644 96),Z5721,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2410 48),Z6372,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3441,(R Z7116 u123 123),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z159,Z3816,Z7322,Z159⟩,⟨Z1082,Z5306,Z1082,Z1082⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5848,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2713 113),Z6640,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z375,Z4768,(R Z7477 u123 123),Z375⟩,⟨(R u96 Z1235 96),Z5455,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2050 48),(R Z6044 u70 70),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2867,Z6810,Z2867,Z2867⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4955,(R Z7604 u125 125),(R (R Z644 u5 5) u9 9)⟩,⟨(R u89 Z1509 89),Z5574,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨Z2292,Z6242,Z2292,Z2292⟩,⟨Z3223,(R Z6974 u70 70),Z3223,Z3223⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5161,(R Z7792 u123 123),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5745,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2462 48),Z6418,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3510,(R Z7157 u125 125),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3859,Z7356,(R Z191 u67 67)⟩,⟨Z1125,Z5357,Z1125,Z1125⟩,⟨Z1924,Z5865,Z1924,Z1924⟩,⟨Z2768,(R Z6700 u125 125),Z2768,Z2768⟩⟩,⟨⟨Z497,Z4804,Z7503,Z497⟩,⟨(R u89 Z1335 89),Z5478,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u122 Z2170 122),(R Z6084 u70 70),(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u122 (R Z2993 u121 121) 122),Z6849,(R u122 (R Z2993 u121 121) 122),(R u122 (R Z2993 u121 121) 122)⟩⟩,⟨⟨Z678,Z5057,(R Z7650 u123 123),Z678⟩,⟨(R u96 Z1556 96),Z5649,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2342 u125 125),(R Z6286 u123 123),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7017 u70 70),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z934 u81 81),Z5202,(R Z7828 u123 123),(R Z934 u81 81)⟩,⟨Z1757,Z5766,Z1757,Z1757⟩,⟨(R u113 Z2506 113),Z6458,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3614,Z7206,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z300,Z3880,(R Z7382 u125 125),Z300⟩,⟨Z1160,Z5380,Z1160,Z1160⟩,⟨(R (R Z1976 u70 70) u104 104),Z5966,(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨Z2787,(R Z6747 u125 125),Z2787,Z2787⟩⟩,⟨⟨Z519,Z4851,Z7539,Z519⟩,⟨(R u89 Z1389 89),Z5505,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2208,Z6130,Z2208,Z2208⟩,⟨(R Z3073 u58 58),(R Z6894 u70 70),(R Z3073 u58 58),(R Z3073 u58 58)⟩⟩,⟨⟨Z736,Z5079,(R Z7680 u123 123),Z736⟩,⟨(R u96 Z1600 96),Z5696,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2376 112),Z6324,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3378,(R Z7067 u125 125),Z3378,Z3378⟩⟩,⟨⟨Z999,Z5231,Z999,Z999⟩,⟨Z1812,Z5788,Z1812,Z1812⟩,⟨(R u113 Z2558 113),Z6540,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3656,Z7251,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z3757,Z7307,(R u3 (R u1 Z91 1) 3)⟩,⟨Z1041,Z5277,Z1041,Z1041⟩,⟨Z1853,Z5826,Z1853,Z1853⟩,⟨Z2670,(R Z6598 u125 125),Z2670,Z2670⟩⟩,⟨⟨(R Z349 u67 67),Z4716,Z7446,(R Z349 u67 67)⟩,⟨Z1198,Z5416,Z1198,Z1198⟩,⟨Z2023,Z6016,Z2023,Z2023⟩,⟨Z2835,Z6794,Z2835,Z2835⟩⟩,⟨⟨Z612,Z4904,(R Z7577 u125 125),Z612⟩,⟨(R u96 Z1452 96),Z5551,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2259 48),Z6178,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3129 u53 53),(R Z6954 u70 70),(R Z3129 u53 53),(R Z3129 u53 53)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5139,Z7770,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1648 96),Z5727,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2429 112),Z6384,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3452,(R Z7135 u123 123),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z179,Z3823,(R Z7330 u123 123),Z179⟩,⟨(R Z1093 u81 81),Z5311,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1901,Z5852,Z1901,Z1901⟩,⟨(R u113 Z2726 113),(R Z6652 u125 125),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z385,Z4775,(R Z7484 u123 123),Z385⟩,⟨(R u96 Z1242 96),Z5460,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2133 u73 73) u121 121),(R Z6052 u70 70),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R Z2887 u104 104),(R Z6816 u123 123),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z654,Z4992,(R Z7617 u125 125),Z654⟩,⟨(R u32 Z1522 32),Z5581,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2313,Z6254,Z2313,Z2313⟩,⟨Z3235,(R Z6994 u70 70),Z3235,Z3235⟩⟩,⟨⟨Z921,Z5173,(R Z7801 u123 123),Z921⟩,⟨Z1723,Z5749,Z1723,Z1723⟩,⟨(R u48 Z2468 48),Z6426,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3519,(R Z7165 u123 123),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3863,Z7362,(R u65 Z233 65)⟩,⟨Z1134,Z5363,Z1134,Z1134⟩,⟨Z1934,Z5869,Z1934,Z1934⟩,⟨Z2774,(R Z6718 u70 70),Z2774,Z2774⟩⟩,⟨⟨Z501,Z4812,(R Z7510 u123 123),Z501⟩,⟨(R u89 Z1339 89),Z5483,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨Z2177,(R (R Z6098 u70 70) u125 125),Z2177,Z2177⟩,⟨(R u122 (R Z2997 u121 121) 122),Z6856,(R u122 (R Z2997 u121 121) 122),(R u122 (R Z2997 u121 121) 122)⟩⟩,⟨⟨Z694,Z5062,(R Z7658 u123 123),Z694⟩,⟨(R u96 Z1560 96),Z5668,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R Z2346 u125 125),Z6294,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3322,(R Z7022 u70 70),Z3322,Z3322⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5208,(R (R Z7842 u123 123) u125 125),(R (R Z958 u17 17) u51 51)⟩,⟨Z1761,Z5776,Z1761,Z1761⟩,⟨(R u113 Z2513 113),Z6468,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3618,Z7215,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z308,Z3884,(R Z7390 u123 123),Z308⟩,⟨Z1167,Z5389,Z1167,Z1167⟩,⟨Z1989,Z5974,Z1989,Z1989⟩,⟨Z2807,(R Z6763 u125 125),Z2807,Z2807⟩⟩,⟨⟨Z531,Z4863,Z7548,Z531⟩,⟨Z1403,Z5524,Z1403,Z1403⟩,⟨Z2224,Z6138,Z2224,Z2224⟩,⟨(R Z3078 u58 58),(R Z6919 u70 70),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z740,Z5093,Z7736,Z740⟩,⟨(R u96 Z1604 96),Z5703,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2386 112),Z6332,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3394,Z7085,Z3394,Z3394⟩⟩,⟨⟨Z1016,Z5242,Z1016,Z1016⟩,⟨(R Z1817 u67 67),Z5798,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u113 Z2613 113),Z6552,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3665,Z7258,Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3677,(R Z7276 u123 123),(R u65 Z30 65)⟩,⟨Z1022,Z5260,Z1022,Z1022⟩,⟨Z1822,Z5809,Z1822,Z1822⟩,⟨Z2645,Z6570,Z2645,Z2645⟩⟩,⟨⟨Z320,Z4212,Z7403,Z320⟩,⟨Z1181,Z5404,Z1181,Z1181⟩,⟨Z1997,Z5990,Z1997,Z1997⟩,⟨Z2821,Z6772,Z2821,Z2821⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4874,(R Z7559 u123 123),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1425 32),Z5536,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2236 u123 123),Z6148,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R Z3103 u123 123),(R Z6925 u70 70),(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨Z749,Z5106,(R Z7752 u123 123),Z749⟩,⟨(R u32 Z1629 32),Z5708,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2402 48),(R Z6346 u125 125),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3417,(R Z7093 u123 123),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z3762,Z7313,(R u3 (R u1 Z102 1) 3)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5290,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R Z1866 u104 104),Z5831,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2675,Z6616,Z2675,Z2675⟩⟩,⟨⟨Z356,Z4750,(R Z7460 u125 125),Z356⟩,⟨(R u32 Z1215 32),Z5426,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2035 48),(R Z6030 u70 70),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2840,Z6800,Z2840,Z2840⟩⟩,⟨⟨Z621,Z4926,Z7593,Z621⟩,⟨Z1482,Z5561,Z1482,Z1482⟩,⟨(R u112 Z2274 112),Z6200,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3182,(R Z6962 u70 70),Z3182,Z3182⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5146,(R Z7780 u123 123),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1653 96),Z5738,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2434 112),(R Z6400 u125 125),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3464,(R Z7144 u125 125),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z184,Z3828,Z7336,Z184⟩,⟨Z1105,Z5330,Z1105,Z1105⟩,⟨Z1912,Z5857,Z1912,Z1912⟩,⟨Z2750,(R Z6672 u125 125),Z2750,Z2750⟩⟩,⟨⟨Z459,Z4782,Z7492,Z459⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5469,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2151,(R Z6066 u70 70),Z2151,Z2151⟩,⟨(R u57 (R u49 Z2907 49) 57),(R Z6828 u125 125),(R u57 (R u49 Z2907 49) 57),(R u57 (R u49 Z2907 49) 57)⟩⟩,⟨⟨(R Z666 u73 73),Z5028,(R Z7626 u125 125),(R Z666 u73 73)⟩,⟨(R u32 Z1533 32),Z5586,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2320,Z6268,Z2320,Z2320⟩,⟨Z3264,(R Z7004 u70 70),Z3264,Z3264⟩⟩,⟨⟨Z926,Z5185,(R Z7814 u125 125),Z926⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5757,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2476 112),(R Z6442 u123 123),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3528,Z7174,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z261,Z3873,(R Z7369 u125 125),Z261⟩,⟨(R Z1145 u70 70),Z5372,(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1955,Z5922,Z1955,Z1955⟩,⟨Z2780,Z6732,Z2780,Z2780⟩⟩,⟨⟨(R Z506 u73 73),Z4821,(R Z7530 u125 125),(R Z506 u73 73)⟩,⟨(R u122 Z1348 122),Z5494,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨Z2193,Z6112,Z2193,Z2193⟩,⟨Z3005,Z6865,Z3005,Z3005⟩⟩,⟨⟨(R Z718 u70 70),Z5067,(R Z7666 u125 125),(R Z718 u70 70)⟩,⟨(R u32 Z1576 32),Z5679,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2352 48),Z6304,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3335,(R (R (R Z7036 u70 70) u123 123) u125 125),Z3335,Z3335⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5218,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u3 Z1772 3),Z5781,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R u113 Z2551 113),(R Z6486 u123 123),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3635,(R Z7225 u123 123),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3712,(R Z7286 u125 125),(R u65 Z65 65)⟩,⟨Z1030,Z5264,Z1030,Z1030⟩,⟨Z1840,Z5813,Z1840,Z1840⟩,⟨(R (R Z2650 u50 50) u51 51),Z6578,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z336,Z4572,Z7414,Z336⟩,⟨Z1188,Z5408,Z1188,Z1188⟩,⟨Z2016,Z5998,Z2016,Z2016⟩,⟨Z2828,Z6780,Z2828,Z2828⟩⟩,⟨⟨Z565,Z4882,(R (R Z7566 u123 123) u125 125),Z565⟩,⟨(R u32 Z1432 32),Z5540,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2240 u123 123),Z6156,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u57 Z3111 57),(R Z6937 u70 70),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z768,Z5114,(R Z7758 u125 125),Z768⟩,⟨(R u32 Z1638 32),Z5714,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2407 48),Z6356,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3436,Z7109,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u3 Z146 3),Z3810,(R Z7318 u123 123),(R u3 Z146 3)⟩,⟨Z1076,Z5303,Z1076,Z1076⟩,⟨Z1873,Z5835,Z1873,Z1873⟩,⟨Z2679,(R Z6628 u125 125),Z2679,Z2679⟩⟩,⟨⟨Z365,Z4760,(R Z7472 u123 123),Z365⟩,⟨(R u32 Z1221 32),Z5430,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2045 48),(R Z6038 u70 70),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2864,Z6806,Z2864,Z2864⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4940,Z7600,(R (R Z639 u5 5) u9 9)⟩,⟨(R u89 Z1498 89),Z5565,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u112 Z2281 112),(R Z6230 u125 125),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u122 Z3203 122),(R (R Z6969 u70 70) u123 123),(R u122 Z3203 122),(R u122 Z3203 122)⟩⟩,⟨⟨Z894,Z5156,(R Z7786 u125 125),Z894⟩,⟨(R u96 Z1657 96),Z5742,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2457 48),Z6412,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3495,Z7153,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3832,(R Z7342 u125 125),(R Z188 u67 67)⟩,⟨Z1119,Z5337,Z1119,Z1119⟩,⟨Z1920,Z5862,Z1920,Z1920⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6688 u125 125),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z478,Z4798,Z7497,Z478⟩,⟨Z1307,Z5473,Z1307,Z1307⟩,⟨(R u122 Z2165 122),(R Z6076 u70 70),(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨(R u122 Z2988 122),(R Z6846 u123 123),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z671,Z5053,Z7643,Z671⟩,⟨(R u96 Z1547 96),Z5624,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2332,Z6276,Z2332,Z2332⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7014 u70 70) u123 123),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z931 u81 81),Z5192,(R Z7822 u125 125),(R Z931 u81 81)⟩,⟨Z1753,Z5762,Z1753,Z1753⟩,⟨(R u112 Z2482 112),(R Z6448 u125 125),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3566,(R Z7187 u125 125),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3877,(R Z7376 u125 125),(R (R Z268 u2 2) u5 5)⟩,⟨Z1149,Z5377,Z1149,Z1149⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z5956 u70 70),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨Z2784,Z6739,Z2784,Z2784⟩⟩,⟨⟨Z512,Z4846,Z7535,Z512⟩,⟨Z1360,Z5502,Z1360,Z1360⟩,⟨Z2204,Z6120,Z2204,Z2204⟩,⟨(R u57 Z3012 57),(R Z6872 u123 123),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z723 u70 70),Z5071,(R Z7676 u123 123),(R Z723 u70 70)⟩,⟨(R u32 Z1581 32),Z5693,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2363 48),Z6316,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3372,Z7055,Z3372,Z3372⟩⟩,⟨⟨Z989,Z5227,Z989,Z989⟩,⟨Z1797,Z5785,Z1797,Z1797⟩,⟨(R u113 Z2555 113),Z6534,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3652,Z7230,Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u70 70),Z3750,Z7298,(R Z87 u70 70)⟩,⟨Z1038,Z5269,Z1038,Z1038⟩,⟨Z1847,Z5823,Z1847,Z1847⟩,⟨Z2663,Z6588,Z2663,Z2663⟩⟩,⟨⟨Z346,Z4676,Z7430,Z346⟩,⟨Z1193,Z5413,Z1193,Z1193⟩,⟨Z2020,Z6008,Z2020,Z2020⟩,⟨Z2832,(R Z6791 u123 123),Z2832,Z2832⟩⟩,⟨⟨Z591,Z4901,Z7573,Z591⟩,⟨(R u96 Z1446 96),Z5547,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2253 48),(R Z6168 u125 125),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u57 Z3118 57),(R Z6949 u70 70),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z774,Z5133,(R Z7765 u125 125),Z774⟩,⟨(R u96 Z1645 96),Z5723,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2411 48),Z6376,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3446,(R Z7117 u125 125),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z160,Z3817,Z7323,Z160⟩,⟨Z1083,Z5307,Z1083,Z1083⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5849,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2714 113),(R Z6646 u123 123),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z377,Z4769,(R Z7478 u125 125),Z377⟩,⟨(R u96 Z1236 96),Z5456,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2083,(R Z6046 u70 70),Z2083,Z2083⟩,⟨Z2870,Z6811,Z2870,Z2870⟩⟩,⟨⟨Z647,Z4957,(R Z7610 u123 123),Z647⟩,⟨(R Z1516 u125 125),Z5576,(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨Z2295,Z6244,Z2295,Z2295⟩,⟨Z3225,(R (R Z6980 u70 70) u123 123),Z3225,Z3225⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5164,(R Z7793 u125 125),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5746,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2465 48),Z6420,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3512,Z7158,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3860,Z7357,(R Z192 u67 67)⟩,⟨Z1126,Z5359,Z1126,Z1126⟩,⟨Z1927,Z5866,Z1927,Z1927⟩,⟨Z2769,(R (R Z6710 u123 123) u125 125),Z2769,Z2769⟩⟩,⟨⟨Z498,Z4805,Z7504,Z498⟩,⟨(R u89 Z1336 89),Z5479,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨Z2171,(R Z6086 u70 70),Z2171,Z2171⟩,⟨(R u122 (R Z2994 u121 121) 122),Z6851,(R u122 (R Z2994 u121 121) 122),(R u122 (R Z2994 u121 121) 122)⟩⟩,⟨⟨Z679,Z5058,(R Z7651 u125 125),Z679⟩,⟨(R u96 Z1557 96),Z5652,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2343,(R Z6288 u123 123),Z2343,Z2343⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7018 u70 70),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z936,Z5203,(R Z7829 u125 125),Z936⟩,⟨Z1758,Z5767,Z1758,Z1758⟩,⟨(R u113 Z2507 113),Z6460,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3615,Z7208,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u3 Z305 3),Z3881,Z7383,(R u3 Z305 3)⟩,⟨Z1161,Z5381,Z1161,Z1161⟩,⟨Z1977,Z5968,Z1977,Z1977⟩,⟨Z2795,Z6751,Z2795,Z2795⟩⟩,⟨⟨(R u3 Z520 3),Z4854,(R Z7544 u123 123),(R u3 Z520 3)⟩,⟨(R u89 Z1397 89),Z5506,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2209,Z6132,Z2209,Z2209⟩,⟨(R Z3074 u58 58),(R (R Z6899 u70 70) u123 123),(R Z3074 u58 58),(R Z3074 u58 58)⟩⟩,⟨⟨Z737,Z5083,(R Z7681 u125 125),Z737⟩,⟨(R u96 Z1601 96),Z5697,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2377 112),Z6326,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3380,(R Z7080 u123 123),Z3380,Z3380⟩⟩,⟨⟨Z1005,Z5233,Z1005,Z1005⟩,⟨(R Z1813 u67 67),Z5791,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u113 Z2602 113),Z6546,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3658,Z7252,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z3758,Z7308,(R u3 (R u1 Z92 1) 3)⟩,⟨Z1042,Z5280,Z1042,Z1042⟩,⟨Z1854,Z5827,Z1854,Z1854⟩,⟨Z2671,(R Z6600 u125 125),Z2671,Z2671⟩⟩,⟨⟨(R Z351 u67 67),Z4720,(R Z7451 u123 123),(R Z351 u67 67)⟩,⟨Z1199,Z5417,Z1199,Z1199⟩,⟨(R Z2024 u104 104),(R Z6022 u123 123),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2836,Z6796,Z2836,Z2836⟩⟩,⟨⟨Z614,Z4910,Z7588,Z614⟩,⟨(R u96 Z1456 96),Z5555,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2260 48),Z6180,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3158,(R (R Z6957 u70 70) u123 123),Z3158,Z3158⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5141,Z7771,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1649 96),Z5728,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2430 112),Z6386,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3454,(R Z7136 u125 125),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z180,Z3824,(R Z7331 u125 125),Z180⟩,⟨(R Z1094 u81 81),Z5312,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1905,Z5853,Z1905,Z1905⟩,⟨(R Z2731 u125 125),Z6656,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4776,(R Z7485 u125 125),(R (R Z401 u70 70) u104 104)⟩,⟨(R u96 Z1244 96),Z5462,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2134 u73 73) u121 121),(R Z6054 u70 70),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨(R Z2890 u104 104),(R Z6817 u125 125),(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨Z659,Z5001,Z7618,Z659⟩,⟨(R u32 Z1523 32),Z5582,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2314,Z6258,Z2314,Z2314⟩,⟨(R (R Z3258 u123 123) u125 125),(R (R Z6999 u70 70) u123 123),(R (R Z3258 u123 123) u125 125),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨Z922,Z5177,(R Z7802 u125 125),Z922⟩,⟨(R (R Z1733 u33 33) u50 50),Z5750,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2471 48),Z6428,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3521,(R Z7166 u125 125),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3864,Z7364,(R u65 Z237 65)⟩,⟨Z1139,Z5368,Z1139,Z1139⟩,⟨Z1936,Z5870,Z1936,Z1936⟩,⟨Z2775,(R Z6722 u70 70),Z2775,Z2775⟩⟩,⟨⟨Z502,Z4816,(R Z7511 u125 125),Z502⟩,⟨(R u122 (R u89 Z1340 89) 122),Z5484,(R u122 (R u89 Z1340 89) 122),(R u122 (R u89 Z1340 89) 122)⟩,⟨(R u122 Z2179 122),(R (R Z6100 u70 70) u125 125),(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u122 Z2998 122),(R Z6861 u123 123),(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨Z695,Z5063,(R Z7659 u125 125),Z695⟩,⟨(R u96 Z1561 96),Z5669,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R Z2347 u125 125),Z6296,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3326,(R (R Z7029 u70 70) u123 123),Z3326,Z3326⟩⟩,⟨⟨Z967,Z5211,(R Z7845 u125 125),Z967⟩,⟨Z1762,Z5777,Z1762,Z1762⟩,⟨(R u113 Z2516 113),Z6472,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3619,Z7217,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z309,Z3885,(R Z7391 u125 125),Z309⟩,⟨Z1173,Z5391,Z1173,Z1173⟩,⟨Z1990,Z5976,Z1990,Z1990⟩,⟨(R (R Z2808 u51 51) u53 53),Z6765,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z544,Z4865,(R Z7550 u123 123),Z544⟩,⟨(R Z1411 u123 123),Z5526,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨Z2226,Z6140,Z2226,Z2226⟩,⟨(R u122 Z3092 122),(R Z6920 u70 70),(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨Z745,Z5097,(R Z7739 u123 123),Z745⟩,⟨(R u96 Z1605 96),Z5704,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2387 112),Z6334,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3395,Z7086,Z3395,Z3395⟩⟩,⟨⟨Z1017,Z5252,Z1017,Z1017⟩,⟨Z1818,Z5803,Z1818,Z1818⟩,⟨(R u113 Z2614 113),Z6556,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3666,(R Z7263 u123 123),Z3666,Z3666⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),Z3680,(R Z7277 u125 125),(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81)⟩,⟨Z1023,Z5261,Z1023,Z1023⟩,⟨Z1828,Z5810,Z1828,Z1828⟩,⟨Z2646,Z6572,Z2646,Z2646⟩⟩,⟨⟨Z329,Z4236,Z7404,Z329⟩,⟨Z1185,Z5405,Z1185,Z1185⟩,⟨Z2002,Z5992,Z2002,Z2002⟩,⟨Z2822,Z6775,Z2822,Z2822⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4875,(R Z7560 u125 125),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1426 32),Z5537,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2237,Z6150,Z2237,Z2237⟩,⟨(R u57 Z3106 57),(R Z6927 u70 70),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z761,Z5107,(R Z7753 u125 125),Z761⟩,⟨(R u32 Z1632 32),Z5711,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2403 48),(R Z6348 u125 125),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3432,(R Z7094 u125 125),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z3763,Z7314,(R u3 (R u1 Z103 1) 3)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5291,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R Z1869 u104 104),Z5832,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2676,(R Z6622 u123 123),Z2676,Z2676⟩⟩,⟨⟨Z357,Z4751,(R Z7466 u123 123),Z357⟩,⟨(R u32 Z1216 32),Z5427,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2038 48),(R Z6032 u70 70),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2841,Z6802,Z2841,Z2841⟩⟩,⟨⟨Z622,Z4928,(R Z7595 u123 123),Z622⟩,⟨Z1486,Z5562,Z1486,Z1486⟩,⟨(R u112 Z2275 112),Z6208,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3184 u58 58),(R Z6965 u70 70),(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5147,(R Z7781 u125 125),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1654 96),Z5739,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2435 112),Z6402,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3488,(R Z7150 u123 123),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z185,Z3829,Z7338,Z185⟩,⟨Z1112,Z5332,Z1112,Z1112⟩,⟨Z1913,Z5858,Z1913,Z1913⟩,⟨Z2754,Z6676,Z2754,Z2754⟩⟩,⟨⟨Z471,Z4784,Z7494,Z471⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5470,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R Z2159 u58 58),(R Z6068 u70 70),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u57 (R u49 Z2910 49) 57),Z6839,(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨(R Z667 u73 73),Z5030,(R Z7628 u123 123),(R Z667 u73 73)⟩,⟨(R u32 Z1534 32),Z5597,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2326,Z6270,Z2326,Z2326⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7005 u70 70),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z927,Z5186,(R (R Z7817 u123 123) u125 125),Z927⟩,⟨Z1749,Z5758,Z1749,Z1749⟩,⟨(R u112 Z2477 112),(R Z6444 u123 123),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3531,Z7175,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z262,Z3874,Z7371,Z262⟩,⟨(R Z1146 u70 70),Z5373,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1956,Z5930,Z1956,Z1956⟩,⟨Z2781,Z6734,Z2781,Z2781⟩⟩,⟨⟨(R Z507 u73 73),Z4822,Z7531,(R Z507 u73 73)⟩,⟨Z1350,Z5496,Z1350,Z1350⟩,⟨Z2201,Z6114,Z2201,Z2201⟩,⟨Z3006,(R Z6867 u123 123),Z3006,Z3006⟩⟩,⟨⟨(R Z719 u70 70),Z5068,(R Z7671 u123 123),(R Z719 u70 70)⟩,⟨(R u32 Z1577 32),Z5681,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2360 48),Z6310,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3337,(R Z7051 u123 123),Z3337,Z3337⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5221,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R u3 Z1774 3),Z5782,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u113 Z2552 113),(R Z6488 u123 123),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3639,(R Z7226 u125 125),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3715,(R (R Z7292 u123 123) u125 125),(R u65 Z69 65)⟩,⟨Z1031,Z5265,Z1031,Z1031⟩,⟨Z1843,Z5814,Z1843,Z1843⟩,⟨(R (R Z2651 u50 50) u51 51),Z6580,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z340,Z4620,(R Z7421 u123 123),Z340⟩,⟨Z1190,Z5409,Z1190,Z1190⟩,⟨Z2017,Z6000,Z2017,Z2017⟩,⟨Z2829,Z6781,Z2829,Z2829⟩⟩,⟨⟨Z567,Z4897,Z7568,Z567⟩,⟨(R u96 Z1440 96),Z5541,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2241 u123 123),(R Z6162 u123 123),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u57 Z3112 57),(R (R Z6944 u70 70) u123 123),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z771,Z5116,(R Z7761 u123 123),Z771⟩,⟨(R u32 Z1642 32),Z5717,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2408 48),Z6366,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3437,Z7111,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u3 Z148 3),Z3811,(R Z7319 u125 125),(R u3 Z148 3)⟩,⟨Z1077,Z5304,Z1077,Z1077⟩,⟨(R (R Z1892 u33 33) u53 53),Z5836,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2680,Z6632,Z2680,Z2680⟩⟩,⟨⟨Z366,Z4763,(R Z7473 u125 125),Z366⟩,⟨(R u96 Z1229 96),Z5453,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2047 48),(R Z6040 u70 70),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2865,Z6808,Z2865,Z2865⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4946,Z7601,(R (R Z640 u5 5) u9 9)⟩,⟨(R u89 Z1503 89),Z5572,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u112 Z2285 112),Z6234,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3208 u125 125),(R (R Z6970 u70 70) u125 125),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5157,(R Z7789 u123 123),(R (R Z904 u2 2) u17 17)⟩,⟨(R u96 Z1658 96),Z5743,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2458 48),Z6414,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3496,Z7154,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3854,Z7354,(R Z189 u67 67)⟩,⟨Z1121,Z5339,Z1121,Z1121⟩,⟨Z1922,Z5863,Z1922,Z1922⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6696 u123 123),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4799,(R Z7499 u123 123),(R (R Z480 u2 2) u9 9)⟩,⟨(R (R Z1330 u25 25) u58 58),Z5476,(R (R Z1330 u25 25) u58 58),(R (R Z1330 u25 25) u58 58)⟩,⟨Z2167,(R Z6078 u70 70),Z2167,Z2167⟩,⟨(R u122 Z2991 122),(R Z6847 u125 125),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z676,Z5055,Z7645,Z676⟩,⟨(R u96 Z1548 96),Z5631,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2334,Z6278,Z2334,Z2334⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7015 u70 70) u125 125),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z932 u81 81),Z5196,(R Z7825 u123 123),(R Z932 u81 81)⟩,⟨Z1755,Z5764,Z1755,Z1755⟩,⟨(R u112 Z2483 112),Z6454,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3589,Z7202,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3878,Z7378,(R (R Z270 u2 2) u5 5)⟩,⟨Z1152,Z5378,Z1152,Z1152⟩,⟨(R (R Z1973 u70 70) u104 104),Z5958,(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨Z2785,Z6744,Z2785,Z2785⟩⟩,⟨⟨(R u3 Z517 3),Z4848,(R Z7537 u123 123),(R u3 Z517 3)⟩,⟨Z1380,Z5503,Z1380,Z1380⟩,⟨Z2205,Z6122,Z2205,Z2205⟩,⟨Z3018,(R Z6873 u125 125),Z3018,Z3018⟩⟩,⟨⟨Z724,Z5072,(R Z7677 u125 125),Z724⟩,⟨(R u32 Z1582 32),Z5694,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2364 48),Z6318,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3375,Z7059,Z3375,Z3375⟩⟩,⟨⟨Z992,Z5229,Z992,Z992⟩,⟨Z1799,Z5786,Z1799,Z1799⟩,⟨(R u122 (R u113 Z2556 113) 122),Z6536,(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩,⟨Z3653,(R Z7237 u125 125),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z3755,(R Z7305 u123 123),(R u3 (R u1 Z89 1) 3)⟩,⟨Z1039,Z5272,Z1039,Z1039⟩,⟨Z1848,Z5824,Z1848,Z1848⟩,⟨Z2664,(R Z6594 u123 123),Z2664,Z2664⟩⟩,⟨⟨(R Z347 u67 67),Z4692,(R Z7432 u123 123),(R Z347 u67 67)⟩,⟨Z1195,Z5414,Z1195,Z1195⟩,⟨Z2021,Z6012,Z2021,Z2021⟩,⟨Z2833,(R Z6792 u125 125),Z2833,Z2833⟩⟩,⟨⟨Z593,Z4902,Z7574,Z593⟩,⟨(R u96 Z1450 96),Z5548,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2254 48),Z6170,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3121,(R Z6950 u70 70),Z3121,Z3121⟩⟩,⟨⟨Z775,Z5137,(R (R Z7768 u123 123) u125 125),Z775⟩,⟨(R u96 Z1646 96),Z5724,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2427,Z6378,Z2427,Z2427⟩,⟨Z3447,Z7130,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z161,Z3818,Z7326,Z161⟩,⟨(R Z1089 u81 81),Z5308,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1899,Z5850,Z1899,Z1899⟩,⟨(R u113 Z2719 113),(R Z6648 u123 123),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z378,Z4773,(R Z7481 u123 123),Z378⟩,⟨(R u96 Z1238 96),Z5458,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u57 Z2089 57),(R Z6048 u70 70),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2873,Z6812,Z2873,Z2873⟩⟩,⟨⟨Z652,Z4961,(R Z7611 u125 125),Z652⟩,⟨(R u32 Z1520 32),Z5577,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2310,Z6246,Z2310,Z2310⟩,⟨Z3228,(R (R Z6981 u70 70) u125 125),Z3228,Z3228⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5167,(R (R Z7796 u123 123) u125 125),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5747,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2466 48),Z6422,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3514,(R Z7161 u123 123),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3861,(R Z7360 u123 123),(R u65 Z231 65)⟩,⟨Z1128,Z5360,Z1128,Z1128⟩,⟨Z1930,Z5867,Z1930,Z1930⟩,⟨Z2770,(R (R Z6712 u123 123) u125 125),Z2770,Z2770⟩⟩,⟨⟨Z499,Z4808,Z7505,Z499⟩,⟨(R u122 (R u89 Z1337 89) 122),Z5480,(R u122 (R u89 Z1337 89) 122),(R u122 (R u89 Z1337 89) 122)⟩,⟨(R u122 Z2172 122),(R Z6088 u70 70),(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u122 (R Z2995 u121 121) 122),(R Z6854 u123 123),(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨Z680,Z5059,Z7652,Z680⟩,⟨(R u96 Z1558 96),Z5658,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2344 u125 125),(R Z6290 u125 125),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3318,(R (R Z7020 u70 70) u123 123),Z3318,Z3318⟩⟩,⟨⟨Z941,Z5204,(R Z7835 u123 123),Z941⟩,⟨Z1759,Z5774,Z1759,Z1759⟩,⟨(R u113 Z2509 113),Z6462,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3616,(R Z7213 u123 123),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u3 Z306 3),Z3882,(R Z7386 u123 123),(R u3 Z306 3)⟩,⟨Z1163,Z5386,Z1163,Z1163⟩,⟨Z1978,Z5970,Z1978,Z1978⟩,⟨Z2796,Z6755,Z2796,Z2796⟩⟩,⟨⟨Z522,Z4860,(R Z7545 u125 125),Z522⟩,⟨(R u89 Z1398 89),Z5507,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2217,Z6134,Z2217,Z2217⟩,⟨(R Z3075 u58 58),(R (R Z6900 u70 70) u125 125),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z738,Z5087,(R (R Z7687 u123 123) u125 125),Z738⟩,⟨(R u96 Z1602 96),Z5701,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2378 112),Z6328,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3392,(R Z7081 u125 125),Z3392,Z3392⟩⟩,⟨⟨Z1014,Z5234,Z1014,Z1014⟩,⟨(R Z1814 u67 67),Z5792,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u113 Z2604 113),Z6548,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3661,Z7253,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z3759,Z7310,(R u3 (R u1 Z99 1) 3)⟩,⟨Z1044,Z5286,Z1044,Z1044⟩,⟨Z1858,Z5828,Z1858,Z1858⟩,⟨Z2672,Z6604,Z2672,Z2672⟩⟩,⟨⟨(R Z352 u67 67),Z4724,(R Z7452 u125 125),(R Z352 u67 67)⟩,⟨(R u32 Z1203 32),Z5420,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z2025 u104 104),(R Z6024 u123 123),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2837,Z6797,Z2837,Z2837⟩⟩,⟨⟨Z616,Z4916,Z7589,Z616⟩,⟨Z1466,Z5557,Z1466,Z1466⟩,⟨(R u48 Z2261 48),Z6184,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3179 u58 58),(R (R Z6958 u70 70) u125 125),(R Z3179 u58 58),(R Z3179 u58 58)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5143,Z7772,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1650 96),Z5730,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2431 112),Z6388,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3456,Z7138,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z181,Z3825,Z7333,Z181⟩,⟨Z1095,Z5317,Z1095,Z1095⟩,⟨Z1906,Z5854,Z1906,Z1906⟩,⟨Z2734,Z6660,Z2734,Z2734⟩⟩,⟨⟨(R (R Z403 u70 70) u104 104),Z4778,(R (R Z7488 u123 123) u125 125),(R (R Z403 u70 70) u104 104)⟩,⟨(R u96 Z1245 96),Z5463,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2135 u73 73) u121 121),(R Z6056 u70 70),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨(R Z2891 u104 104),Z6820,(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨Z660,Z5007,(R Z7621 u123 123),Z660⟩,⟨(R u32 Z1530 32),Z5583,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2315,Z6260,Z2315,Z2315⟩,⟨(R (R Z3260 u123 123) u125 125),(R (R Z7000 u70 70) u125 125),(R (R Z3260 u123 123) u125 125),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨Z923,Z5178,Z7803,Z923⟩,⟨(R (R Z1734 u2 2) u33 33),Z5751,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2472 112),Z6432,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3522,(R Z7168 u123 123),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3866,Z7365,(R u65 Z238 65)⟩,⟨(R Z1142 u70 70),Z5369,(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1941,Z5871,Z1941,Z1941⟩,⟨Z2776,(R Z6724 u70 70),Z2776,Z2776⟩⟩,⟨⟨Z503,Z4817,Z7522,Z503⟩,⟨(R u89 Z1341 89),Z5486,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R u122 Z2182 122),Z6106,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u57 Z3000 57),(R Z6862 u125 125),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z697,Z5064,Z7661,Z697⟩,⟨(R u32 Z1573 32),Z5671,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2349 48),Z6298,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3328,(R (R Z7030 u70 70) u125 125),Z3328,Z3328⟩⟩,⟨⟨Z969,Z5213,(R (R Z7848 u123 123) u125 125),Z969⟩,⟨Z1763,Z5778,Z1763,Z1763⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),Z6476,(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩,⟨Z3620,Z7218,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z310,Z3886,(R Z7393 u123 123),Z310⟩,⟨Z1175,Z5393,Z1175,Z1175⟩,⟨Z1993,Z5978,Z1993,Z1993⟩,⟨(R (R Z2810 u51 51) u53 53),Z6766,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z545,Z4867,(R Z7551 u125 125),Z545⟩,⟨(R u32 Z1414 32),Z5528,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2228,Z6142,Z2228,Z2228⟩,⟨(R u122 Z3093 122),(R Z6922 u70 70),(R u122 Z3093 122),(R u122 Z3093 122)⟩⟩,⟨⟨Z746,Z5098,(R Z7740 u125 125),Z746⟩,⟨(R u96 Z1606 96),Z5705,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2388 112),Z6336,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3397,Z7088,Z3397,Z3397⟩⟩,⟨⟨Z1018,Z5255,Z1018,Z1018⟩,⟨Z1819,Z5805,Z1819,Z1819⟩,⟨(R u113 Z2617 113),(R Z6564 u123 123),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3668,(R Z7264 u125 125),Z3668,Z3668⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z63 65),Z3708,Z7278,(R u65 Z63 65)⟩,⟨Z1025,Z5262,Z1025,Z1025⟩,⟨Z1834,Z5811,Z1834,Z1834⟩,⟨Z2647,Z6574,Z2647,Z2647⟩⟩,⟨⟨Z330,Z4512,(R Z7409 u123 123),Z330⟩,⟨Z1186,Z5406,Z1186,Z1186⟩,⟨Z2014,Z5994,Z2014,Z2014⟩,⟨Z2823,(R Z6777 u123 123),Z2823,Z2823⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4877,(R Z7562 u123 123),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1430 32),Z5538,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2238 u123 123),Z6152,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3108,(R (R Z6930 u70 70) u123 123),Z3108,Z3108⟩⟩,⟨⟨Z765,Z5110,Z7754,Z765⟩,⟨(R u32 Z1633 32),Z5712,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2404 48),Z6350,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3433,(R Z7105 u123 123),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z3764,Z7315,(R u3 (R u1 Z104 1) 3)⟩,⟨Z1070,Z5293,Z1070,Z1070⟩,⟨(R Z1870 u104 104),Z5833,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2677,(R Z6624 u123 123),Z2677,Z2677⟩⟩,⟨⟨Z359,Z4754,(R Z7467 u125 125),Z359⟩,⟨(R u32 Z1218 32),Z5428,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2039 48),(R Z6034 u70 70),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2843,(R Z6804 u123 123),Z2843,Z2843⟩⟩,⟨⟨Z628,Z4931,(R Z7596 u125 125),Z628⟩,⟨(R Z1489 u25 25),Z5563,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u112 Z2279 112),Z6212,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u122 Z3201 122),(R Z6966 u70 70),(R u122 Z3201 122),(R u122 Z3201 122)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5152,Z7782,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1655 96),Z5740,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2436 112),Z6404,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3489,(R Z7151 u125 125),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z186,Z3830,Z7339,Z186⟩,⟨Z1114,Z5334,Z1114,Z1114⟩,⟨Z1918,Z5859,Z1918,Z1918⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z6684 u123 123),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z472,Z4789,Z7495,Z472⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5471,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R Z2162 u58 58),(R Z6070 u70 70),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u122 Z2984 122),Z6841,(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨(R Z669 u73 73),Z5035,(R Z7629 u125 125),(R Z669 u73 73)⟩,⟨(R u32 Z1535 32),Z5603,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2328,Z6272,Z2328,Z2328⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7007 u70 70) u123 123),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z929,Z5189,Z7818,Z929⟩,⟨Z1750,Z5759,Z1750,Z1750⟩,⟨(R u112 Z2479 112),(R Z6446 u125 125),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3533,Z7183,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z263,Z3875,Z7372,Z263⟩,⟨(R Z1147 u70 70),Z5374,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1958,Z5938,Z1958,Z1958⟩,⟨Z2782,Z6735,Z2782,Z2782⟩⟩,⟨⟨(R Z508 u73 73),Z4825,Z7532,(R Z508 u73 73)⟩,⟨(R u122 Z1351 122),Z5499,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨Z2202,Z6116,Z2202,Z2202⟩,⟨Z3009,(R Z6868 u125 125),Z3009,Z3009⟩⟩,⟨⟨Z720,Z5069,(R Z7672 u125 125),Z720⟩,⟨(R u32 Z1578 32),Z5684,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2361 48),Z6312,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3339,(R Z7052 u125 125),Z3339,Z3339⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5224,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5783,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u122 (R u113 Z2553 113) 122),(R Z6490 u125 125),(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩,⟨Z3641,Z7228,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3733,Z7294,(R u65 Z70 65)⟩,⟨Z1036,Z5266,Z1036,Z1036⟩,⟨Z1844,Z5815,Z1844,Z1844⟩,⟨Z2661,Z6584,Z2661,Z2661⟩⟩,⟨⟨Z341,Z4628,(R Z7422 u125 125),Z341⟩,⟨Z1191,Z5410,Z1191,Z1191⟩,⟨Z2018,Z6004,Z2018,Z2018⟩,⟨Z2830,Z6783,Z2830,Z2830⟩⟩,⟨⟨Z588,Z4899,Z7569,Z588⟩,⟨(R u96 Z1444 96),Z5543,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2248 48),(R Z6164 u123 123),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3115,(R (R Z6945 u70 70) u125 125),Z3115,Z3115⟩⟩,⟨⟨Z772,Z5122,(R Z7762 u125 125),Z772⟩,⟨(R u96 Z1643 96),Z5720,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2409 48),Z6368,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3439,Z7114,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z158,Z3813,Z7320,Z158⟩,⟨Z1078,Z5305,Z1078,Z1078⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5837,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2708 113),Z6636,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z372,Z4767,Z7474,Z372⟩,⟨(R u96 Z1232 96),Z5454,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2048 48),(R Z6042 u70 70),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2866,Z6809,Z2866,Z2866⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4948,(R Z7603 u123 123),(R (R Z643 u5 5) u9 9)⟩,⟨(R u89 Z1504 89),Z5573,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u112 Z2286 112),Z6238,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3222,(R Z6973 u70 70),Z3222,Z3222⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5160,(R Z7790 u125 125),(R (R Z905 u17 17) u50 50)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5744,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2461 48),Z6416,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3500,(R Z7156 u123 123),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3857,Z7355,(R Z190 u67 67)⟩,⟨Z1122,Z5353,Z1122,Z1122⟩,⟨Z1923,Z5864,Z1923,Z1923⟩,⟨Z2763,(R Z6698 u125 125),Z2763,Z2763⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4802,(R Z7500 u125 125),(R (R Z483 u2 2) u9 9)⟩,⟨(R Z1333 u58 58),Z5477,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u122 Z2168 122),(R Z6080 u70 70),(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u122 Z2992 122),Z6848,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z677,Z5056,Z7647,Z677⟩,⟨(R u96 Z1549 96),Z5648,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2339,Z6280,Z2339,Z2339⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7016 u70 70),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z933 u81 81),Z5197,(R Z7826 u125 125),(R Z933 u81 81)⟩,⟨Z1756,Z5765,Z1756,Z1756⟩,⟨(R u112 (R Z2487 u104 104) 112),Z6456,(R u112 (R Z2487 u104 104) 112),(R u112 (R Z2487 u104 104) 112)⟩,⟨Z3613,Z7205,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3879,(R Z7381 u123 123),(R (R Z272 u2 2) u5 5)⟩,⟨Z1159,Z5379,Z1159,Z1159⟩,⟨(R (R Z1974 u70 70) u104 104),Z5964,(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨Z2786,(R Z6746 u123 123),Z2786,Z2786⟩⟩,⟨⟨Z518,Z4850,(R Z7538 u125 125),Z518⟩,⟨(R u89 Z1388 89),Z5504,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2207,Z6124,Z2207,Z2207⟩,⟨(R Z3024 u51 51),(R (R Z6883 u123 123) u125 125),(R Z3024 u51 51),(R Z3024 u51 51)⟩⟩,⟨⟨Z735,Z5077,Z7678,Z735⟩,⟨(R u96 Z1599 96),Z5695,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2375 112),Z6320,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3376,(R Z7066 u123 123),Z3376,Z3376⟩⟩,⟨⟨Z993,Z5230,Z993,Z993⟩,⟨Z1808,Z5787,Z1808,Z1808⟩,⟨(R u122 (R u113 Z2557 113) 122),Z6538,(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩,⟨Z3654,Z7248,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z3756,(R Z7306 u125 125),(R u3 (R u1 Z90 1) 3)⟩,⟨Z1040,Z5274,Z1040,Z1040⟩,⟨Z1852,Z5825,Z1852,Z1852⟩,⟨Z2666,(R Z6596 u123 123),Z2666,Z2666⟩⟩,⟨⟨(R Z348 u67 67),Z4708,(R Z7433 u125 125),(R Z348 u67 67)⟩,⟨Z1196,Z5415,Z1196,Z1196⟩,⟨Z2022,Z6014,Z2022,Z2022⟩,⟨Z2834,Z6793,Z2834,Z2834⟩⟩,⟨⟨Z600,Z4903,(R Z7576 u123 123),Z600⟩,⟨(R u96 Z1451 96),Z5550,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2255 48),Z6176,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u57 Z3124 57),(R Z6952 u70 70),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z777,Z5138,Z7769,Z777⟩,⟨(R u96 Z1647 96),Z5726,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2428 112),Z6380,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3449,Z7131,Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z178,Z3820,Z7327,Z178⟩,⟨(R Z1091 u81 81),Z5309,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1900,Z5851,Z1900,Z1900⟩,⟨(R u113 Z2720 113),(R Z6650 u125 125),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z379,Z4774,(R Z7482 u125 125),Z379⟩,⟨(R u96 Z1241 96),Z5459,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2110,(R Z6050 u70 70),Z2110,Z2110⟩,⟨Z2879,Z6813,Z2879,Z2879⟩⟩,⟨⟨Z653,Z4971,(R Z7616 u123 123),Z653⟩,⟨(R u32 Z1521 32),Z5580,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2312,Z6248,Z2312,Z2312⟩,⟨Z3234,(R Z6992 u70 70),Z3234,Z3234⟩⟩,⟨⟨Z920,Z5171,Z7797,Z920⟩,⟨Z1712,Z5748,Z1712,Z1712⟩,⟨(R u48 Z2467 48),Z6424,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3517,(R Z7162 u125 125),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3862,(R Z7361 u125 125),(R u65 Z232 65)⟩,⟨Z1130,Z5362,Z1130,Z1130⟩,⟨Z1931,Z5868,Z1931,Z1931⟩,⟨Z2772,(R Z6717 u70 70),Z2772,Z2772⟩⟩,⟨⟨Z500,Z4811,Z7506,Z500⟩,⟨(R u89 Z1338 89),Z5482,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u122 Z2176 122),(R (R Z6096 u70 70) u123 123),(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨(R u122 (R Z2996 u121 121) 122),(R Z6855 u125 125),(R u122 (R Z2996 u121 121) 122),(R u122 (R Z2996 u121 121) 122)⟩⟩,⟨⟨Z689,Z5060,Z7655,Z689⟩,⟨(R u96 Z1559 96),Z5659,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R Z2345 u125 125),(R Z6292 u125 125),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3320,(R (R Z7021 u70 70) u125 125),Z3320,Z3320⟩⟩,⟨⟨(R u3 Z942 3),Z5205,(R Z7836 u125 125),(R u3 Z942 3)⟩,⟨Z1760,Z5775,Z1760,Z1760⟩,⟨(R u113 Z2511 113),Z6464,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3617,(R Z7214 u125 125),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u3 Z307 3),Z3883,(R Z7387 u125 125),(R u3 Z307 3)⟩,⟨Z1164,Z5388,Z1164,Z1164⟩,⟨Z1988,Z5972,Z1988,Z1988⟩,⟨Z2797,(R Z6762 u123 123),Z2797,Z2797⟩⟩,⟨⟨(R u3 Z529 3),Z4862,Z7547,(R u3 Z529 3)⟩,⟨(R u89 Z1400 89),Z5508,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2219,Z6136,Z2219,Z2219⟩,⟨Z3077,(R Z6918 u70 70),Z3077,Z3077⟩⟩,⟨⟨Z739,Z5091,Z7733,Z739⟩,⟨(R u96 Z1603 96),Z5702,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2385 112),Z6330,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3393,Z7082,Z3393,Z3393⟩⟩,⟨⟨Z1015,Z5236,Z1015,Z1015⟩,⟨(R Z1815 u67 67),Z5794,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u113 Z2605 113),Z6550,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3663,Z7257,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3760,Z7311,(R u3 (R u1 Z100 1) 3)⟩,⟨(R (R Z1064 u17 17) u53 53),Z5287,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1860,Z5829,Z1860,Z1860⟩,⟨Z2673,Z6608,Z2673,Z2673⟩⟩,⟨⟨Z353,Z4732,Z7454,Z353⟩,⟨(R u32 Z1209 32),Z5422,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2027 u104 104),(R Z6026 u125 125),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2838,Z6798,Z2838,Z2838⟩⟩,⟨⟨Z617,Z4920,Z7590,Z617⟩,⟨Z1474,Z5558,Z1474,Z1474⟩,⟨(R u112 Z2269 112),Z6196,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3180 u58 58),(R Z6959 u70 70),(R Z3180 u58 58),(R Z3180 u58 58)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5144,(R Z7774 u123 123),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1651 96),Z5731,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2432 112),(R Z6396 u123 123),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3460,Z7141,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z182,Z3826,Z7334,Z182⟩,⟨Z1101,Z5318,Z1101,Z1101⟩,⟨Z1907,Z5855,Z1907,Z1907⟩,⟨Z2748,(R Z6668 u123 123),Z2748,Z2748⟩⟩,⟨⟨(R Z404 u104 104),Z4779,Z7489,(R Z404 u104 104)⟩,⟨(R u96 Z1247 96),Z5464,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2136,(R Z6062 u70 70),Z2136,Z2136⟩,⟨(R Z2892 u104 104),Z6823,(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨Z664,Z5020,(R Z7622 u125 125),Z664⟩,⟨(R u32 Z1531 32),Z5584,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2318,Z6262,Z2318,Z2318⟩,⟨(R Z3261 u125 125),(R Z7001 u70 70),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z924,Z5183,(R Z7811 u125 125),Z924⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5752,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2473 112),Z6434,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3524,(R Z7169 u125 125),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3868,Z7366,(R u65 Z239 65)⟩,⟨Z1143,Z5370,Z1143,Z1143⟩,⟨Z1943,Z5872,Z1943,Z1943⟩,⟨Z2778,(R (R Z6729 u70 70) u123 123),Z2778,Z2778⟩⟩,⟨⟨Z504,Z4818,Z7527,Z504⟩,⟨(R u122 (R u89 Z1342 89) 122),Z5487,(R u122 (R u89 Z1342 89) 122),(R u122 (R u89 Z1342 89) 122)⟩,⟨Z2184,Z6108,Z2184,Z2184⟩,⟨(R u57 Z3002 57),Z6863,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z703,Z5065,Z7662,Z703⟩,⟨(R u32 Z1574 32),Z5675,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2350 48),Z6300,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3331,(R (R Z7032 u70 70) u123 123),Z3331,Z3331⟩⟩,⟨⟨Z971,Z5214,(R (R Z7851 u123 123) u125 125),Z971⟩,⟨Z1765,Z5779,Z1765,Z1765⟩,⟨(R u113 Z2549 113),Z6478,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3632,Z7221,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u3 Z317 3),Z4032,(R Z7394 u125 125),(R u3 Z317 3)⟩,⟨Z1177,Z5394,Z1177,Z1177⟩,⟨Z1994,Z5980,Z1994,Z1994⟩,⟨(R (R Z2813 u51 51) u53 53),Z6769,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z548,Z4868,Z7552,Z548⟩,⟨(R u32 Z1419 32),Z5529,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2230,Z6144,Z2230,Z2230⟩,⟨(R u122 Z3094 122),(R Z6923 u70 70),(R u122 Z3094 122),(R u122 Z3094 122)⟩⟩,⟨⟨Z747,Z5100,(R Z7747 u125 125),Z747⟩,⟨(R u96 Z1607 96),Z5706,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2389 112),(R Z6342 u123 123),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3399,Z7089,Z3399,Z3399⟩⟩,⟨⟨Z1019,Z5258,Z1019,Z1019⟩,⟨Z1820,Z5807,Z1820,Z1820⟩,⟨(R Z2626 u123 123),(R Z6566 u125 125),(R Z2626 u123 123),(R Z2626 u123 123)⟩,⟨Z3670,(R Z7271 u125 125),Z3670,Z3670⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41509 ok41509)
