import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s9979 : Store4 := (node (node (node (node (node (lf 1171593) (lf 15369543845) (lf 111063962533938) (lf 1171593)) (node (lf 1384489) (lf 3277079) (lf 1384489) (lf 1384489)) (node (lf 9445588753034933305504) (lf 76974941159432) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 117112149942421) (lf 1126015365093998674) (lf 117112149942421) (lf 117112149942421))) (node (node (lf 112161729937549) (lf 16846282987) (lf 1126027458379579442) (lf 112161729937549)) (node (lf 1062952877965025420) (lf 3195205) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 57729259986953) (lf 1125974681821003784) (lf 57729259986953) (lf 57729259986953)) (node (lf 14564384981) (lf 1125982378402398230) (lf 14564384981) (lf 14564384981))) (node (node (lf 13745439023113) (lf 1007667) (lf 1062964974337228882) (lf 13745439023113)) (node (lf 65424633258023) (lf 3187075) (lf 65424633258023) (lf 65424633258023)) (node (lf 121509793849485) (lf 108861046964274) (lf 121509793849485) (lf 121509793849485)) (node (lf 138003407855819) (lf 1126029659550466156) (lf 138003407855819) (lf 138003407855819))) (node (node (lf 1319071) (lf 1144052860663447738) (lf 1319071) (lf 1319071)) (node (lf 16980091061) (lf 129753177866348) (lf 16980091061) (lf 16980091061)) (node (lf 14027448521) (lf 81373390323732) (lf 14027448521) (lf 14027448521)) (node (lf 1827033) (lf 111061814886438) (lf 1827033) (lf 1827033)))) (node (node (node (lf 1368207) (lf 1071984270166769830) (lf 1071965570347876402) (lf 1368207)) (node (lf 57727112224777) (lf 3195173) (lf 57727112224777) (lf 57727112224777)) (node (lf 117111747322053) (lf 909808497716264968) (lf 117111747322053) (lf 117111747322053)) (node (lf 14564368533) (lf 81371779710996) (lf 14564368533) (lf 14564368533))) (node (node (lf 927837191354318991) (lf 8855504637150434525356) (lf 945866985576218692) (lf 927837191354318991)) (node (lf 7583703057) (lf 3162439) (lf 7583703057) (lf 7583703057)) (node (lf 7969930299079227113608) (lf 111059802177544) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 14564368585) (lf 1071939182606008342) (lf 14564368585) (lf 14564368585))) (node (node (lf 981886983952629915) (lf 138555109966004) (lf 1044950570190569554) (lf 981886983952629915)) (node (lf 101167352037526) (lf 9371909859828724056118) (lf 101167352037526) (lf 101167352037526)) (node (lf 1695823) (lf 137448349712434) (lf 1695823) (lf 1695823)) (node (lf 9224371956933029675162) (lf 891802890870865956) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 1351717) (lf 1153061709118423230) (lf 1351717) (lf 1351717)) (node (lf 17114325179) (lf 13557309490) (lf 17114325179) (lf 17114325179)) (node (lf 16174948497) (lf 111061815640102) (lf 16174948497) (lf 16174948497)) (node (lf 1810593) (lf 891803993603883046) (lf 1810593) (lf 1810593)))) (node (node (node (lf 1188989886728896521) (lf 136904835670185) (lf 127556905664562) (lf 1188989886728896521)) (node (lf 385069) (lf 3227943) (lf 385069) (lf 385069)) (node (lf 1630279) (lf 1125984578365767688) (lf 1630279) (lf 1630279)) (node (lf 1761367) (lf 111060607483924) (lf 1761367) (lf 1761367))) (node (node (lf 7674638256168252850312) (lf 9372026984762366017742) (lf 945863681806843972) (lf 7674638256168252850312)) (node (lf 16174686353) (lf 3318163) (lf 16174686353) (lf 16174686353)) (node (lf 128657491853515) (lf 1125974681821560840) (lf 128657491853515) (lf 128657491853515)) (node (lf 121510733439179) (lf 108861986488370) (lf 121510733439179) (lf 121510733439179))) (node (node (lf 8117414157133615939724) (lf 66528440148023) (lf 1126029657402949740) (lf 8117414157133615939724)) (node (lf 16711622825) (lf 141301338177618) (lf 16711622825) (lf 16711622825)) (node (lf 131405532717255) (lf 945864782794866758) (lf 131405532717255) (lf 131405532717255)) (node (lf 14832803997) (lf 1125990074983792676) (lf 14832803997) (lf 14832803997))) (node (node (lf 125905692598437) (lf 2105593) (lf 125905692598437) (lf 125905692598437)) (node (lf 1564849) (lf 17247944754) (lf 1564849) (lf 1564849)) (node (lf 14363033811) (lf 115458251046962) (lf 14363033811) (lf 14363033811)) (node (lf 15705358564) (lf 891820483057057842) (lf 15705358564) (lf 15705358564)))) (node (node (node (lf 110512261243017) (lf 9150666052578913616040) (lf 1071972167417741362) (lf 110512261243017)) (node (lf 97318390243469) (lf 3244331) (lf 97318390243469) (lf 97318390243469)) (node (lf 127008023109831) (lf 111059801620488) (lf 127008023109831) (lf 127008023109831)) (node (lf 118211661586583) (lf 891795194289471510) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 1252047979033067543) (lf 1007735) (lf 111063962927174) (lf 1252047979033067543)) (node (lf 12685058213) (lf 3244397) (lf 12685058213) (lf 12685058213)) (node (lf 114912724082829) (lf 945838394515800086) (lf 114912724082829) (lf 114912724082829)) (node (lf 122610245066955) (lf 137449289236530) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 122606218076303) (lf 1153058409375531192) (lf 122606218076303) (lf 122606218076303)) (node (lf 137451705696443) (lf 107762945310788) (lf 137451705696443) (lf 137451705696443)) (node (lf 131405532717199) (lf 1062964970176479314) (lf 131405532717199) (lf 131405532717199)) (node (lf 14967070927) (lf 891802894092255268) (lf 14967070927) (lf 14967070927))) (node (node (lf 1368103) (lf 3178761) (lf 1368103) (lf 1368103)) (node (lf 1548449) (lf 137452510781562) (lf 1548449) (lf 1548449)) (node (lf 46734814781461) (lf 1126007668512604228) (lf 46734814781461) (lf 46734814781461)) (node (lf 15906676933) (lf 1062957271447273522) (lf 15906676933) (lf 15906676933))))) (node (node (node (node (lf 1237129) (lf 16040927463) (lf 945864778902454322) (lf 1237129)) (node (lf 22542605918217) (lf 3293463) (lf 22542605918217) (lf 22542605918217)) (node (lf 1613893) (lf 76974941716488) (lf 1613893) (lf 1613893)) (node (lf 14295916693) (lf 137448483930230) (lf 14295916693) (lf 14295916693))) (node (node (lf 112161730035853) (lf 16040943819) (lf 130849803452466) (lf 112161730035853)) (node (lf 1433647) (lf 3227973) (lf 1433647) (lf 1433647)) (node (lf 57729259970569) (lf 909834885995724808) (lf 57729259970569) (lf 57729259970569)) (node (lf 14564384969) (lf 909834886935248918) (lf 14564384969) (lf 14564384969))) (node (node (lf 7969822190145161576584) (lf 679987) (lf 115462277873746) (lf 7969822190145161576584)) (node (lf 65424633258007) (lf 3219847) (lf 65424633258007) (lf 65424633258007)) (node (lf 130305886871693) (lf 13557137458) (lf 130305886871693) (lf 130305886871693)) (node (lf 120410684874907) (lf 137449289236598) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 1319069) (lf 1135045110511911098) (lf 1319069) (lf 1319069)) (node (lf 12684992669) (lf 10805788790) (lf 12684992669) (lf 12684992669)) (node (lf 14027448465) (lf 82472901951510) (lf 14027448465) (lf 14027448465)) (node (lf 1827025) (lf 945847186716246054) (lf 1827025) (lf 1827025)))) (node (node (node (lf 1630351) (lf 1621357445551554600) (lf 108859570569266) (lf 1630351)) (node (lf 128104984289445) (lf 3309861) (lf 128104984289445) (lf 128104984289445)) (node (lf 125358017413317) (lf 675614714251886600) (lf 125358017413317) (lf 125358017413317)) (node (lf 14832804037) (lf 909834886801031188) (lf 14832804037) (lf 14832804037))) (node (node (lf 1187857) (lf 1957999) (lf 111063828709444) (lf 1187857)) (node (lf 11879686313) (lf 3211591) (lf 11879686313) (lf 11879686313)) (node (lf 120410416455883) (lf 1126010966644834312) (lf 120410416455883) (lf 120410416455883)) (node (lf 16711885013) (lf 1125982378402955286) (lf 16711885013) (lf 16711885013))) (node (node (lf 119859250954395) (lf 136354744402100) (lf 1071972167954841682) (lf 119859250954395)) (node (lf 104465886920854) (lf 88521021915144) (lf 104465886920854) (lf 104465886920854)) (node (lf 131405666967755) (lf 111063828889668) (lf 131405666967755) (lf 131405666967755)) (node (lf 14832853205) (lf 111061680668708) (lf 14832853205) (lf 14832853205))) (node (node (lf 160531650773029) (lf 1153061708313116862) (lf 160531650773029) (lf 160531650773029)) (node (lf 17114325167) (lf 13557047346) (lf 17114325167) (lf 17114325167)) (node (lf 1728595) (lf 107761669537842) (lf 1728595) (lf 1728595)) (node (lf 9445732885817342951584) (lf 111061815443494) (lf 9445732885817342951584) (lf 9445732885817342951584)))) (node (node (node (lf 1188989886728962057) (lf 9150666052579048063176) (lf 13556957234) (lf 1188989886728962057)) (node (lf 163831125229612) (lf 3260711) (lf 163831125229612) (lf 163831125229612)) (node (lf 179225630408775) (lf 738665109035188232) (lf 179225630408775) (lf 179225630408775)) (node (lf 47834326425623) (lf 84672462077974) (lf 47834326425623) (lf 47834326425623))) (node (node (lf 98966516727957) (lf 8855513644349823500462) (lf 9224434994127162933316) (lf 98966516727957)) (node (lf 1482805) (lf 3178857) (lf 1482805) (lf 1482805)) (node (lf 128657491869899) (lf 9530605618) (lf 128657491869899) (lf 128657491869899)) (node (lf 138003542139091) (lf 13557252146) (lf 138003542139091) (lf 138003542139091))) (node (node (lf 8117414157133615890572) (lf 7986667575) (lf 1126030756914577518) (lf 8117414157133615890572)) (node (lf 16711622809) (lf 10805788814) (lf 16711622809) (lf 16711622809)) (node (lf 113813078204559) (lf 108861047357510) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980353229) (lf 909834887874773028) (lf 16980353229) (lf 16980353229))) (node (node (lf 125355869667493) (lf 2105585) (lf 125355869667493) (lf 125355869667493)) (node (lf 1564833) (lf 141304022384690) (lf 1564833) (lf 1564833)) (node (lf 14631469267) (lf 127552879132722) (lf 14631469267) (lf 14631469267)) (node (lf 1908965) (lf 111063828299826) (lf 1908965) (lf 1908965)))) (node (node (node (lf 112711552966797) (lf 16040960235) (lf 115456640434226) (lf 112711552966797)) (node (lf 103915460010125) (lf 3350935) (lf 103915460010125) (lf 103915460010125)) (node (lf 1035945575865450695) (lf 945830694041829384) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 972895731106496662) (lf 945838390623223830) (lf 972895731106496662) (lf 972895731106496662))) (node (node (lf 1252047979033116695) (lf 974931) (lf 1126010970805583942) (lf 1252047979033116695)) (node (lf 12148056213) (lf 3244399) (lf 12148056213) (lf 12148056213)) (node (lf 121509793849541) (lf 10335911986) (lf 121509793849541) (lf 121509793849541)) (node (lf 138003676356819) (lf 108861986881606) (lf 138003676356819) (lf 138003676356819))) (node (node (lf 122608365592731) (lf 8389615675) (lf 122608365592731) (lf 122608365592731)) (node (lf 1126004373065261210) (lf 108862456938566) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8781650092566125265038) (lf 1071972169431236690) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 14967038159) (lf 111061681225764) (lf 14967038159) (lf 14967038159))) (node (node (lf 161631296618535) (lf 3293449) (lf 161631296618535) (lf 161631296618535)) (node (lf 2105533) (lf 115459526410322) (lf 2105533) (lf 2105533)) (node (lf 14564368595) (lf 13557153910) (lf 14564368595) (lf 14564368595)) (node (lf 15906676901) (lf 1071964470836232242) (lf 15906676901) (lf 15906676901))))) (node (node (node (node (lf 1630345) (lf 15638257863) (lf 1044943972181000242) (lf 1630345)) (node (lf 57727112241189) (lf 3326231) (lf 57727112241189) (lf 57727112241189)) (node (lf 178125984563269) (lf 78074452787208) (lf 178125984563269) (lf 178125984563269)) (node (lf 14564368581) (lf 882786895388885012) (lf 14564368581) (lf 14564368581))) (node (node (lf 13892722831) (lf 16846250187) (lf 1126030756914511922) (lf 13892722831)) (node (lf 7449468967) (lf 3293509) (lf 7449468967) (lf 7449468967)) (node (lf 128107132035269) (lf 7748515291257270468616) (lf 128107132035269) (lf 128107132035269)) (node (lf 16711885015) (lf 7748515298953851863062) (lf 16711885015) (lf 16711885015))) (node (node (lf 102265185861787) (lf 16711852213) (lf 127556905779304) (lf 102265185861787)) (node (lf 34638307581975) (lf 7896026214343152943150) (lf 34638307581975) (lf 34638307581975)) (node (lf 121509793800333) (lf 115458116829234) (lf 121509793800333) (lf 121509793800333)) (node (lf 138003407855771) (lf 747687701452734500) (lf 138003407855771) (lf 138003407855771))) (node (node (lf 1319065) (lf 16980599021) (lf 1319065) (lf 1319065)) (node (lf 16980091053) (lf 137449759260794) (lf 16980091053) (lf 16980091053)) (node (lf 14027432137) (lf 137449289400442) (lf 14027432137) (lf 14027432137)) (node (lf 1826977) (lf 91267384360998) (lf 1826977) (lf 1826977)))) (node (node (node (lf 1630359) (lf 1621361843598065704) (lf 1126008766681628722) (lf 1630359)) (node (lf 128105521160357) (lf 3162407) (lf 128105521160357) (lf 128105521160357)) (node (lf 125358554284229) (lf 909809597227909128) (lf 125358554284229) (lf 125358554284229)) (node (lf 121510330671253) (lf 9224254823753788719124) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 1225023082331373585) (lf 69826572574799) (lf 1126010970671366212) (lf 1225023082331373585)) (node (lf 11879653521) (lf 3293511) (lf 11879653521) (lf 11879653521)) (node (lf 119860593524939) (lf 8560235080896750436360) (lf 119860593524939) (lf 119860593524939)) (node (lf 14564368537) (lf 90170289209380) (lf 14564368537) (lf 14564368537))) (node (node (lf 119859250970779) (lf 138553767657652) (lf 1126015363751788626) (lf 119859250970779)) (node (lf 12416622761) (lf 10805788812) (lf 12416622761) (lf 12416622761)) (node (lf 114912858300559) (lf 945863683283238980) (lf 114912858300559) (lf 114912858300559)) (node (lf 14832853197) (lf 945846087204618276) (lf 14832853197) (lf 14832853197))) (node (node (lf 160532187643941) (lf 2105599) (lf 160532187643941) (lf 160532187643941)) (node (lf 96718788214909369626001440) (lf 17248632882) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 120410953392339) (lf 108861181182002) (lf 120410953392339) (lf 120410953392339)) (node (lf 1892581) (lf 945847189132427302) (lf 1892581) (lf 1892581)))) (node (node (node (lf 11342585993) (lf 9150634525732254580904) (lf 137452510462002) (lf 11342585993)) (node (lf 1417261) (lf 3309863) (lf 1417261) (lf 1417261)) (node (lf 179226167279687) (lf 882780298319118344) (lf 179226167279687) (lf 179226167279687)) (node (lf 65426780905495) (lf 7231862349700968775702) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 116560313385109) (lf 62129856946281) (lf 1126007667170394180) (lf 116560313385109)) (node (lf 29140480991253) (lf 3211625) (lf 29140480991253) (lf 29140480991253)) (node (lf 1679437) (lf 13557153932) (lf 1679437) (lf 1679437)) (node (lf 121510733439131) (lf 115459056353330) (lf 121510733439131) (lf 121510733439131))) (node (node (lf 1302559) (lf 16712016089) (lf 1302559) (lf 1302559)) (node (lf 138001528610971) (lf 115459526606930) (lf 138001528610971) (lf 138001528610971)) (node (lf 131406606491851) (lf 115462278053970) (lf 131406606491851) (lf 131406606491851)) (node (lf 14832738461) (lf 8781532974780047196196) (lf 14832738461) (lf 14832738461))) (node (node (lf 125356406538405) (lf 3350935) (lf 125356406538405) (lf 125356406538405)) (node (lf 2105535) (lf 115462278226002) (lf 2105535) (lf 2105535)) (node (lf 14631485651) (lf 9530425394) (lf 14631485651) (lf 14631485651)) (node (lf 15638241477) (lf 945863679390810162) (lf 15638241477) (lf 15638241477)))) (node (node (node (lf 94568470151309) (lf 16846266603) (lf 1126015363751493682) (lf 94568470151309)) (node (lf 130303739076749) (lf 3473729) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259987013) (lf 1044909887320375304) (lf 57729259987013) (lf 57729259987013)) (node (lf 999917878962077846) (lf 1044917583901769750) (lf 999917878962077846) (lf 999917878962077846))) (node (node (lf 14429659287) (lf 974899) (lf 945864781318471750) (lf 14429659287)) (node (lf 31339772698647) (lf 3285391) (lf 31339772698647) (lf 31339772698647)) (node (lf 130305886871749) (lf 137449289384058) (lf 130305886871749) (lf 130305886871749)) (node (lf 138003676356811) (lf 13557252214) (lf 138003676356811) (lf 138003676356811))) (node (node (lf 8191210140627843072142) (lf 139105067163867) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4094074925) (lf 13557309594) (lf 4094074925) (lf 4094074925)) (node (lf 7583965201) (lf 115458117124178) (lf 7583965201) (lf 7583965201)) (node (lf 17114587343) (lf 945846089620799524) (lf 17114587343) (lf 17114587343))) (node (node (lf 161631833489447) (lf 3326217) (lf 161631833489447) (lf 161631833489447)) (node (lf 1515681) (lf 1126015366369067090) (lf 1515681) (lf 1515681)) (node (lf 14832804051) (lf 137452510625914) (lf 14832804051) (lf 14832804051)) (node (lf 1876165) (lf 107760058925106) (lf 1876165) (lf 1876165))))) (node (node (node (node (lf 1237135) (lf 16040911047) (lf 1062958370958917682) (lf 1237135)) (node (lf 57727112241161) (lf 3178789) (lf 57727112241161) (lf 57727112241161)) (node (lf 178126521434181) (lf 1125977981296001032) (lf 178126521434181) (lf 178126521434181)) (node (lf 119311307415701) (lf 111060606926868) (lf 119311307415701) (lf 119311307415701))) (node (node (lf 13892837519) (lf 1639378441399271468) (lf 137447141720114) (lf 13892837519)) (node (lf 3288702993) (lf 3342661) (lf 3288702993) (lf 3288702993)) (node (lf 128107668906181) (lf 909835985507368968) (lf 128107668906181) (lf 128107668906181)) (node (lf 14564384921) (lf 111060741701654) (lf 14564384921) (lf 14564384921))) (node (node (lf 119857371906203) (lf 138555109966036) (lf 137452510462070) (lf 119857371906203)) (node (lf 65424633159703) (lf 8855401025763917086774) (lf 65424633159703) (lf 65424633159703)) (node (lf 8707854109071898083468) (lf 9396207666) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 138003407790235) (lf 882795691481907236) (lf 138003407790235) (lf 138003407790235))) (node (node (lf 1319057) (lf 9445872513899808129212) (lf 1319057) (lf 1319057)) (node (lf 12819325087) (lf 13556400161) (lf 12819325087) (lf 12819325087)) (node (lf 16174948557) (lf 90169483345956) (lf 16174948557) (lf 16174948557)) (node (lf 1810649) (lf 1125991174495420454) (lf 1810649) (lf 1810649)))) (node (node (node (lf 1630375) (lf 136904835915945) (lf 115462277578802) (lf 1630375)) (node (lf 8560118009301034123400) (lf 3211559) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 125358554316997) (lf 84671522553864) (lf 125358554316997) (lf 125358554316997)) (node (lf 14295802005) (lf 945866982354993172) (lf 14295802005) (lf 14295802005))) (node (node (lf 79724190736521) (lf 1648379043718479918) (lf 8707809066472044118084) (lf 79724190736521)) (node (lf 16174686377) (lf 3342663) (lf 16174686377) (lf 16174686377)) (node (lf 128656686547147) (lf 945830696458010632) (lf 128656686547147) (lf 128656686547147)) (node (lf 16711884953) (lf 1125990077131866148) (lf 16711884953) (lf 16711884953))) (node (node (lf 86322065875085) (lf 8121147447) (lf 1126027458379694184) (lf 86322065875085)) (node (lf 12416524441) (lf 115459526590546) (lf 12416524441) (lf 12416524441)) (node (lf 122609439695047) (lf 1126007668378386500) (lf 122609439695047) (lf 122609439695047)) (node (lf 14832804045) (lf 90167872733220) (lf 14832804045) (lf 14832804045))) (node (node (lf 99517413531813) (lf 2105597) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564857) (lf 10805493810) (lf 1564857) (lf 1564857)) (node (lf 119861130461395) (lf 13557153842) (lf 119861130461395) (lf 119861130461395)) (node (lf 1925351) (lf 1125991174495977510) (lf 1925351) (lf 1925351)))) (node (node (node (lf 11342651529) (lf 9150666052579047833768) (lf 1044950569250865202) (lf 11342651529)) (node (lf 7315234853) (lf 3326247) (lf 7315234853) (lf 7315234853)) (node (lf 179226167328839) (lf 891787497708077064) (lf 179226167328839) (lf 179226167328839)) (node (lf 119311441748167) (lf 882787994900512790) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 1237015) (lf 9445818464107209818288) (lf 945866985710436422) (lf 1237015)) (node (lf 12416622757) (lf 3342697) (lf 12416622757) (lf 12416622757)) (node (lf 114912724082885) (lf 111060607664148) (lf 114912724082885) (lf 114912724082885)) (node (lf 138003542139083) (lf 10335731762) (lf 138003542139083) (lf 138003542139083))) (node (node (lf 105014032031887) (lf 16711884985) (lf 105014032031887) (lf 105014032031887)) (node (lf 104466222637210) (lf 10805788722) (lf 104466222637210) (lf 104466222637210)) (node (lf 122609439694991) (lf 1044950571666964562) (lf 122609439694991) (lf 122609439694991)) (node (lf 14967070935) (lf 909835987386417188) (lf 14967070935) (lf 14967070935))) (node (node (lf 125356406571173) (lf 3482023) (lf 125356406571173) (lf 125356406571173)) (node (lf 1548473) (lf 17248632950) (lf 1548473) (lf 1548473)) (node (lf 1744981) (lf 137448483930162) (lf 1744981) (lf 1744981)) (node (lf 1941733) (lf 1044942872669356082) (lf 1941733) (lf 1941733)))) (node (node (node (lf 112160656195725) (lf 15906726091) (lf 127551268519986) (lf 112160656195725)) (node (lf 1062952877965025444) (lf 3178821) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 40136939708425) (lf 74774709944328) (lf 40136939708425) (lf 40136939708425)) (node (lf 999917328870719638) (lf 82471291338774) (lf 999917328870719638) (lf 999917328870719638))) (node (node (lf 1253401) (lf 1007699) (lf 1126008766682021958) (lf 1253401)) (node (lf 30239992635415) (lf 3252619) (lf 30239992635415) (lf 30239992635415)) (node (lf 112713566560397) (lf 107761535320114) (lf 112713566560397) (lf 112713566560397)) (node (lf 138003676356763) (lf 115459056648274) (lf 138003676356763) (lf 138003676356763))) (node (node (lf 270353) (lf 1144052860663447770) (lf 270353) (lf 270353)) (node (lf 12685107357) (lf 115459526705234) (lf 12685107357) (lf 12685107357)) (node (lf 14027448525) (lf 137448349712502) (lf 14027448525) (lf 14027448525)) (node (lf 1827037) (lf 1125990074984349732) (lf 1827037) (lf 1827037))) (node (node (lf 161631833538599) (lf 3457297) (lf 161631833538599) (lf 161631833538599)) (node (lf 1450145) (lf 141304022384758) (lf 1450145) (lf 1450145)) (node (lf 14295916741) (lf 115458251341906) (lf 14295916741) (lf 14295916741)) (node (lf 1876133) (lf 1126007667169984562) (lf 1876133) (lf 1876133))))))
set_option maxRecDepth 524288 in
private def p9979 : Prog := (q (q (ReplayFast.packedGroup 6 0x76e0b881fd01b107260f781c9026106860d081da81b30364086410f853a092a06cc10f01b205ca1bbc13f02150ba610281f285b302ec03a41d587ba0dda0a5c22503a90396111814a814302ac07280a084d7099412f4215810a01aa0f4c22503e5058e11282e8815f089416c40ad842a02bc11b403182c602b401840a384ca09ac05140db844a0af2024c0f303d203e406d804880d711b403542f185e20f821f6c23d04860fb2172c24305c9108e11d84228843089409943eb84860b8a197c23d065d0f9617b840e87bb08f4120845287870e0c11e824107850f6e2108239083d0f6620a8239082509ae12f80e904d5074e0e9814687730f3c11c83d087430e7c11c83a087230f9c11c83e487070edc11c83b886ef108c11c842485b70b6c201437584860bf611e843c85f708f41d3422f848608ba17cc24305ef08f422142f5879608f41ed41a38246068a02fc1eb00be05f40b742f1847a0faa177c23d07210bb60e3818a85d3071c09842e584760f92171c23b08250b7e12182de85c308ec1ba42df84760eda16dc23b08150b5e043807a81eb08d407a428d856a0214061c28d050e0b5a01dc195018600ea16cc1c702650b5e05a806c85ab08f41df4283823e0a0a169c23d08910b361e682cb847a0f72160c23d08610aee0bd816e856b02fc17b428385820a0a155c243054708ec1fe429984860a4611d83ce84fb09f4147c23d04820e0a13ec37704720dd213bc371045f08f41bf41e18476090c1ba4179823e05e413b40f5845e078407a408982f202240208123044e09f4009428584760f6213bc107053e09c60c9811484b709cc14541418272050210cc11f0229076e09980a903b5072e0e581cf0261052e0a58139025d07560e080650393027c0994141828207aa024c1c9009107360ea812e8367057c10c40b7843e02da032c2250399010e032804281c707ec0d9401b81c6006a128c2510419089e09181068433058415a41e185760a420d9c09d00e5067e0ac80928317087c0a18130809301840318049030b0b8c11e82d6825708940f840ed84ee03b207fc269044209aa00dc01b00a503f60c2818b03d502de09e8130815304c40af8132814708741328262813f057c0d98175051e05ca049c223026500a6014823b04860bba033c11f01060862014c19f00ce018c0f080b7015200a4142809f0146025404e801f026a0004005809305be071c09540938382070c17282d905c20aac08282a3053209c4049825b044d02de07e80f901fe03cc05b81c30599027e033806301f203fc142809f0286007a155c2db023e0b2a142c06700c600720f0c19f05aa070c169419f80c20b7403182f5084e0be412082e88257070c17e823905f500a6033806100c600a4095801e8337047c20e409b833e07840cd40998132026c08041d784460564097415b82c607640ad40218286027401041d584020a14098810b035207640e5816103d503660eb80d880a70754029427d84fa0a9a141c11f0209068e0208012822f07040ba40d983460bb2022c0d9008900ee01d811705060aba147c1a103b7076c0f54251851e0aac08a825100f906960d282588443088410181f2839b070409841b3839a073c0b9405f80be06ca176c05f08e90a4e02f829283d7017c0f5410180be0402013c027008d017e17682f1044a017a226c135029204ba213c1c5008d10760ca80c702b90ade0c784708047013c0114261838604c207dc13f025d03d6042807a81af09d415b405f81f603d4130805f01ad0bde042807c85a308740fb81f0859f087c0a1812e8587047408282c1853e044a15fc1a90342046a15cc1c502e50846108824a81df05dc0b840cb838a05d205bc2d1059e0402046c08d016e01d2064c0cb01de03220ddc1fd05ed06ce0d981bb03d50ad60fe810a8567059c11b42b1810601aa14ec1af006905160a2810e8537022403542858402043a025c04f0095010e067804285070a6c142427d853609f213dc2b1050509ce158827a84e30afc15c426f85860ad2136c2c1056503b614e80ec80bf089423b402d80be00b2018c06700610146031805080bb018402e423784e608da135c26d04d50966138825884d309b4134426784de099a058c067016108fe20e823f084e090c226423f847e090420d441d847608f411c841c85130aac144426184de09b4130447784de09b423b41f383e607c223cc08700f911de0e3825e85770afc15d42ff851e0a82179c45900fd0bc617882ff047a0bca178c23904820bc20b4c11d0209010e00b8042816305a4058803088eb05940e681ea80a7018c029429783f2042a149c1a303b605840f5415d852e01f2054c13f003d00b6054815d005909fe0ff82928463081c118427784ee09fa239c1f9021d11ae0ff824880eb07fc03a4219820a11ac0354217843207b410b447183fa0432237c115020e0a7e14f82a888db116c03e446b85160a9615882a488af0a3413cc2c104f10a5e14b8457022911a60c7803488cf072c0e6810e88cb07d4086446382fe05ca230c0650085117e0c18172857b07fc0f84293817601da140c293057a0a02156c2b10559117603d806d08b70a1c146427584ea0a5a22cc297022e115e13a82ae88ab04fc087428785820a1a14fc2c1053d0bde0bf810e85db0bdc11e82ec85570b0c1554299857e0a62147c2c3051d) (ReplayFast.packedGroup 6 0x19a051c243065d00ae015800507e500ae0a980e9014605c418d80830836066c011c0070735007e041804f0046007c04a802b021a0ac205bc153016e042c1978005071e02d4091844280b306fc02c804682e3002c20140ef85de0e1a03dc2ad054a03bc10c4013823e020c0e5807b0166004c14a4157800a05720a9c00101d1053e0058400825f000418c4127871e05fc15c40e981d200141b7410b800a041e171840e81fb0b841b840fb83c209da07ac3eb07c903be0c880ef020d03a6002803a801b0c9c006830c816f090c051c00505c5027e11e844481130c6402ac23d0651014e21c823d0801012e1b7803b847a0dea002c13d000a00ec165803b000a0f3201dc00500960224074803b038e058c00382ed027e02bc04f813502a605240008053085e0e941928097017e020c035405385fa0a0c197403b81d2071c0578163013e012c0a480bd000a028c01d834d016e0d6c1ab80f506b100ee05180e9038e02bc0b1809f0096054c0ab8089000a0d441a680fb03ea049c08580070292014c02a833900760d72051c0e9038e02bc0b1809f026a012c0a98149000a028c1a882c30506000419640a3820603a40e380a302c503a609e8089000a0b52044c04b000a02240578163038e027c07483f5027e0d12074c1c7015e058c04f8153080604d40a48283025d022609e80050769012e09e8277000b05c416f80af02c6052409a813f000a022402580bd000e03a41e383d503260e52074c00104860a0c1894089800a0b7c05781a30097090c1b3800582e20b7c0b1813f000a07841558163026a02bc0a48283000203f2002c17105be00140578153017a0bb40008243080e0c5c2048097035100160b882df02c604fc0d5800504860daa002c0af038e0894074814f000a012c17481b304860d8c1b0808906e506ce12183048357003407441a981060ac422d81d08347054c1424193814a064a051c225014607ca0c9c0bf03260bca082c11f0209065e14883cc81eb029407a412f80020c6a066c225019a04bc09981bd020103360ab8137020203320c2c13d06990606054834482e3090c0a8c23b068d051e0e084628233086414f810681ff08140f440e984860db2054c23d06b9017e0e080e9044a04cc0548119029e017a074c1970575028e11280a90266080c0518151028e098c12f81df01d203fa014c1fd005105b6120836482cf0c44120830e818303040638392803302ec15b801908d1041e08f810682cb05dc237406d84320a240364161844e0bfc16b415d82ba0eca0afc3af04720eb2043c2af04ea0aa4136808708f2093c1064151826202a40e9414d817e050622c807c827705cc0c28174814705940ee80a2826f05340b040e182be038412340d7846a035a070c0e104cd035e16b80d7026d037e0fe80de81f704ec07d40dd83860502049c093030208fa049c16702a2081c15f8093037205b406e416783020544103822302e2078c0b3812e82e305c40b9411b8372046a0b8c1b9036201840cb817082cf059c0d5418182a202bc005813d03c20dfc11e83b4826f021c105406d810601b205cc13704860b02022c0b9008905860ab806082bb08f41de4159847a10aa09bc2a307e9048e060805c815b02b4109411b83620182087c121010e09bc128405d8106017203fc039050201fa076c189021d03760a8811a81b3048c0c040c5837a036205ec159015d029e05283a880eb083c0f8401581c60054010404380ea043c0218034805b02fc0d1401d809e0072008c0870242064c138815d0552031405e8279050e09b4008829b00da082c053802d01ba03b207dc13700c1037e11280fb06ee11540b080de830f021402e4165843a09aa068c0bb04fe0b64068824a8067013c019411b8446081c08d8165025d057e0f6824a822b0534097411382260452084c303047a0c0207ec24304760c7a058c1830069027610d81fb059e050c04e802102b202c411440df844a03f408481bd0261014e026804701be014a024c18b059e07640a1804903f206cc23981a908ce0182086c25b0021042e085810d02be061a02ec46d00d9012e027804b0016017402341ab846606ac1184113832203bc0834105855a0a94089844d020906de120823d086906661d38199087106be0c182b8835b07040b940cd844a03320d5c0eb04d1039e093846481a7034c0d7846080bb039c02e4165839e059403040f9827e03e20a5c17f0295068618f823b0635060618a811d062d048e090812307e103de0c181708187030c03e40cd836e04c2014c1810051014607b80cd00a100a60148170831b116403d40d981ca06dc0304029805203620c3c029030d061601481a0829700a40ed41418052072202fc02900bd04f6014814a820300a40a040fd805203f204cc0290131027e014809e81f300a40e6406380520a4a030c02903d501160808029805206140308063008a011a079c28b056101160e181c70089012609e8296808b0124030806301f203cc022404983ca0122014c06100c600a402382dc814708740514187830e06340f540d181a202ac04741a7823a11ba0d2c259034a06ac0b84071834e06b40b8406f80de01c4126417d82fa05ca0f7c087024210720e8c0a500f5004e13982a50026041c01f81770069068e23c808708ae068a028c033006a074402841cb810611720d0c1cb0341)) (q (ReplayFast.packedGroup 6 0x9600e80230006090c11e8075047d008e00e8003003207fc03c8027041204ac00c8003002a08f412083dd08a210fc052809f0225007600e83730016007420f8119003a000c00c81ff00f2009c104812b07b5007600e800f01fa002c00ec01d01fa000c09e827c803b000400181ff00f200740118209025608fa011c023003a000c0eb8135047e02f416d80b9034205a4150810f076d007601180d90006006401381ff000601e4104812b004600740ea80a50786070c069817302ee0092013c01503fe088c072819f03e207040d8811b02f6042c03340238032000c04a80df047d008609b812c803b000c00c801507f20c541f883fb003a0fda00cc03d00420062001c003002e03ba00ec0a5013d000e001823d0039000e001800f020d007600180910825000e029800305f2000c11e8003029610ac1bd80010652090401184468007104c05b8035003a00c40a583f302ba104c03680d101aa0ae40e280cb063205ec026800300b6067200ec05301ea009c00e8001007500760a5802702b208f4044844506f600b400e402782960fcc013800106dd009e2098411004e0c62018c08d03fe0264039807701160112014c24305a5009601483f0804300041994015802a009401080e3059e002c0184043848208f408b403d806a090411e80a9027a0d7a01ac01900020cd200cc03500320cfc0a58100806b00d401e8043028e02a2021c24302960d5201ec035029608fa01ac019006a090c0c28241069d00d600c834a805f088c10182bc803300640178341001e0402017c02f001e02a2017c019047a0d4a00cc109003200d4011802e806b00d4017c02f048208f41af4035823e033a00cc23f0302006412183428033090c11d831f048602d419d4017802e07fc00c81830176010a014c31702c2101200cc183017603dc01e8034802f08fc0ff8079002e0062013c11d00de021c1298218802f060c16c80bb009e016400b8034804703440ae401981ea006403c8061004e09fc16c80bb010202ac05c80130126088416d8121023a008c11081e1017a000407680c500a1009e030802705b6002c07e40278176018416c827f045603d411281f100f20444104808f00520784013406181ea08f41218061089608bc03ac0bd077d01860308375001608ba030c22b01ea08940f88079022209fc16c80bb0412023c014822e804b018416780250041008e20d8371083a008a037c0e908f1013e0c1845f04fe0b6405d806f0496097403a402786e20ed41a280af038e013c013408f85b202ec13282d1041e11aa039c09900e50146028808e80c30184167802102b6062a014c22503e6083c12582490312033405040198052006205bc23b081d0066091800d016e01e400c40f9844a03e200cc125031e006402c41258402063c15b82d901760842091c029047d03a613a80e8822f003c21f40e9854e0abc074410182a20d12054c2430151031611280c5026204cc0aa810081c3087c07040cf835a033c08b4121883e046611d8416822b103411c840a8227000419840d1823e0342086c2410875042e12b81a481d3047408940e782720452070c1c30275035e08f80d382ea033c0b9405580aa0bd2068c0cb0572033e0c8816480ab02dc02a823904820f3a02ac13d00a902de14c82cc815b04a405640b5815e058c0a481350505027e09080d6813b0f1400283b8812b04fc0dd40918486003c17b4085801a08fa03fc00f047d017e1f683e2801f002c007827c807f00fc1d0400f80960894007805f057901b611c823d0829003e007827c80d30f64120823d088d003e09e800f01d20da2033c1ed01c1014606780508033006416c4061802a0272006c069001901660ff80d0806f016401b83e680b309041c8405587a208f41ef4041848208f4227403f848208f41d54039848200de11e83ee806706d40be402f869208e41a3402b864208e418f401187fa08e41ff400d801a0044002809f0055004607480050056004411e801d800e0e9a008c02b056a0a5413d80bf030e02cc10a8095051a00dc00880e9000a024404b815d003a032c15c819102ee00e401f802f035e0cda017c00100660c240938161071500761c7835508820074019826503ee00bc06982488057016402a802b0082018403381ef02960ff2033c04100b203a40a58001062901860208059001a052c1fb404180aa00ac00680e9000a0104042811d083a104a020c0410106066c20f4059801a004420b8055005603a4000831b03de106a02ac0e900160014200402b80560034002805900aa0e740ae81c501960ae40c88177034e118c1cb40598022008c074402b805603a2008c24300210106000831c8023010400680e9000a0b9c1758411025e00440a74055800e03a2020c0e90476001c1cf402b8016001c1cc401f832a031c020807e8027108c20c400d82ae004c0d78157002607142318157002603a400280cb057205dc0c88001003e003401580b500aa0c8c04180c3000e02fc1d14055832201b402a402b87160464184400d85de02d4065800d017e017402a400d801a048c0cc401f857205dc065819107e60c6400581190801004e0748157000a004c08580b703ea090c1aa804f00b2063c15b80e7028a04940304013800a054c05b802b0146004c12184288027055c07480050486002c21b811f06aa007c00981350122) (ReplayFast.packedGroup 5 0x208fc00e800305ca017c000c005002a0014000813d0051001601780370003002c00b8007005e0002001c00900310006006800f004a052c008800f001a00c4000800300aa090400280bf0866025c0358379047a020c0894001801e003400081c3000a000c0b580550482035c11e811300460c1a000c011001e00340028003003600040af824102ce0f0404b80128037003c006800502d90046007800d000a087c008814304c205b4006800f00620044120818b03620b3c09b80bf00060154024821f000a01c400d808300ba01f414a80c301660414058838c803708f4010401184820014070833c801f003409e8038801b003400d800d001e009c007800307ae003600882f1000601540068241005600341be4011803e0bc401880bf02960154041807d052a01ec008802c80630bec09e803e805f002400b402d87a60034216402b80020caa014c00905e1009e006810c804b001402140238002003400b838080430904089401f80060bc200ec003001a015200dc00f047a0fa200cc0fb002f09f400ac13d00950016001800480230904005c011001a01fc0058015001a045200ac00b00060f22005c011010a002c008800d04f9002e0058011002a003400b800d0705005e0e18001003d00560068068802701ec0794011800601e404e80030795002e008800b010900460058003032d002e0a58003078e003400840038026003c001800b01fe08fa009c017002a004c1174017802603f400ac003027a09f4009c01b00260dd400e801b0006008c0098001048608f405180b5077d004e00d82db0036002c01182210026001c05280170032000c005803101e2088400a822501ce08dc00e80790192026c0008021004a0e4c05a830a804b031c0ca82c505e60b1c075822d0591008e00d823e8043106c1c4831f02f20e7a00dc01d02060064005803101e2000c00a8017005e001c00d8021019a070403281e704aa05ec21082b302de05240318191042e0204011823d077606340a680a680470edc1d880c10281008600c80170006002c00e81030786006e00a8007000200bc01881ff01ba070c00d817302ea01dc0bd8245033a078c056401f81a6047c015401b8066070c02b804702e6006c0bd8020803b007400f8003027a008a00fc01f003b0064001801d047d007e00580030032025401783f107f602941fe836b002e000c00c8095070a001c0008397003e0c5200ec0f90171002e005801d045e000c09e800b051e0072011c003003202540db400b8016008c00e8003003201e40128225057a08240138028804b008c020801c8047002c0018079004a082406d8023047d)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9979 : (runProg 5 (evenMask 217) (s9979,get4 s9979 0) p9979).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H4 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h5 h9 h21 h50 h57 h67 h85 h89 h122 h123
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u3 := (R u5 (R u1 Z8 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u6 := (R u21 (R u5 (R u1 Z200 1) 5) 21)
  have u7 := (R u21 (R u5 (R u1 Z206 1) 5) 21)
  have u13 := (R u21 (R u5 (R u1 Z211 1) 5) 21)
  have u37 := (R u21 (R u5 (R u1 Z213 1) 5) 21)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u121 := (R u57 Z2893 57)
  have good : Claims4 f s9979 := ⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R u113 Z2558 113),(R (R Z7697 u37 37) u89 89),(R u67 (R u65 Z115 65) 67)⟩,⟨Z989,Z3427,Z989,Z989⟩,⟨(R u96 Z1658 96),(R (R Z6720 u6 6) u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2171,(R Z7157 u7 7),Z2171,Z2171⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u113 Z2718 113),(R Z7722 u89 89),(R (R Z296 u66 66) u69 69)⟩,⟨(R Z1145 u85 85),Z3633,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1828,(R Z6838 u89 89),Z1828,Z1828⟩,⟨(R u112 Z2269 112),(R Z7352 u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩⟩,⟨⟨Z567,(R u57 (R u49 Z2911 49) 57),(R Z7798 u37 37),Z567⟩,⟨Z1375,Z3866,Z1375,Z1375⟩,⟨Z1959,(R (R Z6983 u6 6) u89 89),Z1959,Z1959⟩,⟨Z2338,(R Z7482 u13 13),Z2338,Z2338⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z3153 u121 121),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1558 96),(R Z6330 u13 13),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2061 112),(R (R Z7042 u7 7) u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u112 Z2473 112),(R (R Z7580 u37 37) u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R Z2626 u123 123),(R Z7701 u89 89),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1005,Z3489,Z1005,Z1005⟩,⟨Z1749,(R Z6756 u37 37),Z1749,Z1749⟩,⟨(R u122 Z2178 122),(R (R Z7246 u89 89) u123 123),(R u122 Z2178 122),(R u122 Z2178 122)⟩⟩,⟨⟨(R Z350 u69 69),Z2783,(R Z7741 u37 37),(R Z350 u69 69)⟩,⟨(R u32 Z1221 32),Z3642,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1866,(R (R Z6861 u37 37) u123 123),Z1866,Z1866⟩,⟨(R u112 Z2279 112),(R Z7393 u123 123),(R u112 Z2279 112),(R u112 Z2279 112)⟩⟩,⟨⟨(R Z668 u69 69),(R u122 (R Z2994 u121 121) 122),(R Z7821 u123 123),(R Z668 u69 69)⟩,⟨(R (R Z1410 u89 89) u123 123),Z5697,(R (R Z1410 u89 89) u123 123),(R (R Z1410 u89 89) u123 123)⟩,⟨Z1977,(R (R Z6991 u6 6) u89 89),Z1977,Z1977⟩,⟨Z2344,(R Z7513 u89 89),Z2344,Z2344⟩⟩,⟨⟨Z883,(R Z3260 u123 123),Z883,Z883⟩,⟨(R u96 Z1602 96),(R (R Z6502 u37 37) u89 89),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2076 112),(R (R Z7099 u7 7) u37 37),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u112 Z2480 112),(R Z7603 u123 123),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z2674,(R (R Z7706 u37 37) u89 89),(R (R Z164 u2 2) u3 3)⟩,⟨(R u21 (R u5 Z1045 5) 21),Z3501,(R u21 (R u5 Z1045 5) 21),(R u21 (R u5 Z1045 5) 21)⟩,⟨Z1765,(R Z6792 u13 13),Z1765,Z1765⟩,⟨Z2189,(R (R Z7270 u37 37) u123 123),Z2189,Z2189⟩⟩,⟨⟨Z404,Z2834,(R Z7752 u123 123),Z404⟩,⟨(R u96 Z1247 96),Z3756,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z6883 u123 123),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2326,(R (R Z7435 u13 13) u89 89),Z2326,Z2326⟩⟩,⟨⟨Z721,Z3009,(R Z7848 u123 123),Z721⟩,⟨(R u96 Z1457 96),(R Z6076 u6 6),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2015,(R Z7002 u6 6),Z2015,Z2015⟩,⟨(R u112 Z2387 112),(R Z7521 u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨Z922,(R u112 (R u96 Z3309 96) 112),Z922,Z922⟩,⟨(R u96 Z1645 96),(R (R Z6528 u89 89) u123 123),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R Z7121 u7 7) u89 89),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R Z7688 u89 89),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩⟩⟩,⟨⟨⟨Z187,Z2680,(R Z7714 u89 89),Z187⟩,⟨Z1133,Z3521,Z1133,Z1133⟩,⟨Z1808,(R (R Z6831 u37 37) u89 89),Z1808,Z1808⟩,⟨Z2230,(R Z7344 u89 89),Z2230,Z2230⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R u57 (R u49 Z2904 49) 57),(R (R Z7774 u37 37) u123 123),(R (R Z536 u3 3) u9 9)⟩,⟨(R u122 Z1351 122),Z3813,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨Z1954,(R Z6925 u6 6),Z1954,Z1954⟩,⟨Z2332,(R (R Z7443 u13 13) u89 89),Z2332,Z2332⟩⟩,⟨⟨Z765,(R Z3103 u123 123),Z765,Z765⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z6310 u13 13),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2019,(R Z7017 u6 6),Z2019,Z2019⟩,⟨(R u112 Z2429 112),(R Z7537 u123 123),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z936,Z3351,Z936,Z936⟩,⟨(R u96 Z1650 96),(R Z6626 u37 37),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2145,(R Z7136 u7 7),Z2145,Z2145⟩,⟨(R u113 Z2554 113),(R Z7692 u89 89),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R u113 Z2602 113),(R Z7698 u89 89),(R u67 (R u65 Z116 65) 67)⟩,⟨Z992,Z3428,Z992,Z992⟩,⟨Z1712,(R (R Z6729 u6 6) u123 123),Z1712,Z1712⟩,⟨(R u122 Z2172 122),(R (R Z7172 u7 7) u123 123),(R u122 Z2172 122),(R u122 Z2172 122)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u113 Z2719 113),(R (R Z7728 u89 89) u123 123),(R (R Z298 u66 66) u69 69)⟩,⟨Z1148,Z3635,Z1148,Z1148⟩,⟨Z1834,(R Z6840 u37 37),Z1834,Z1834⟩,⟨(R u112 Z2273 112),(R Z7354 u37 37),(R u112 Z2273 112),(R u112 Z2273 112)⟩⟩,⟨⟨Z616,(R u57 (R u49 Z2913 49) 57),(R (R Z7801 u37 37) u123 123),Z616⟩,⟨Z1376,Z3868,Z1376,Z1376⟩,⟨Z1960,(R (R (R Z6984 u6 6) u37 37) u89 89),Z1960,Z1960⟩,⟨Z2339,(R (R Z7488 u13 13) u123 123),Z2339,Z2339⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z3156 u121 121),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1559 96),(R (R Z6342 u13 13) u123 123),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2065 112),(R (R Z7057 u7 7) u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u112 Z2474 112),(R Z7581 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R (R Z2651 u50 50) u51 51),(R (R Z7703 u89 89) u123 123),(R u67 (R u65 Z127 65) 67)⟩,⟨Z1028,Z3495,Z1028,Z1028⟩,⟨(R (R Z1761 u66 66) u97 97),(R Z6768 u89 89),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u122 Z2179 122),(R Z7249 u37 37),(R u122 Z2179 122),(R u122 Z2179 122)⟩⟩,⟨⟨Z353,Z2787,(R (R Z7746 u37 37) u123 123),Z353⟩,⟨(R u96 Z1238 96),Z3644,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1899,(R Z6862 u37 37),Z1899,Z1899⟩,⟨(R u112 Z2280 112),(R Z7397 u123 123),(R u112 Z2280 112),(R u112 Z2280 112)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R u122 (R Z2996 u121 121) 122),(R Z7828 u123 123),(R (R Z669 u69 69) u73 73)⟩,⟨(R (R Z1412 u89 89) u123 123),(R Z5970 u13 13),(R (R Z1412 u89 89) u123 123),(R (R Z1412 u89 89) u123 123)⟩,⟨Z2006,(R (R Z6993 u6 6) u37 37),Z2006,Z2006⟩,⟨(R u112 Z2375 112),(R (R Z7514 u37 37) u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z3262 u123 123),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1607 96),(R (R Z6503 u37 37) u89 89),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2083,(R (R Z7118 u7 7) u89 89),Z2083,Z2083⟩,⟨(R u112 Z2487 112),(R (R Z7610 u37 37) u123 123),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z2675,(R (R (R Z7710 u37 37) u89 89) u123 123),(R (R Z165 u2 2) u3 3)⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z3503,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6795 u89 89),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2204,(R (R Z7296 u13 13) u89 89),Z2204,Z2204⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z2836,Z7762,(R (R Z506 u66 66) u73 73)⟩,⟨Z1307,Z3793,Z1307,Z1307⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R (R Z6890 u6 6) u7 7) u89 89),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2327,(R (R (R Z7436 u13 13) u37 37) u89 89),Z2327,Z2327⟩⟩,⟨⟨Z723,(R u57 Z3015 57),(R Z7851 u123 123),Z723⟩,⟨(R u96 Z1458 96),(R (R Z6110 u7 7) u13 13),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2016,(R (R Z7007 u6 6) u123 123),Z2016,Z2016⟩,⟨(R u112 Z2388 112),(R Z7523 u37 37),(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),(R u112 (R u96 Z3310 96) 112),(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u96 Z1646 96),(R Z6532 u89 89),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R Z7122 u7 7) u89 89),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨(R u122 (R u113 Z2550 113) 122),(R (R Z7689 u37 37) u89 89),(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩⟩⟩,⟨⟨⟨Z293,(R u113 Z2708 113),(R (R Z7716 u89 89) u123 123),Z293⟩,⟨Z1138,Z3613,Z1138,Z1138⟩,⟨(R Z1812 u97 97),(R Z6832 u89 89),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R Z2239 u123 123),(R Z7346 u89 89),(R Z2239 u123 123),(R Z2239 u123 123)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R u57 (R u49 Z2907 49) 57),(R Z7775 u37 37),(R (R Z538 u3 3) u9 9)⟩,⟨(R u122 Z1353 122),Z3821,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨Z1955,(R (R (R Z6935 u6 6) u13 13) u89 89),Z1955,Z1955⟩,⟨Z2333,(R (R Z7459 u13 13) u123 123),Z2333,Z2333⟩⟩,⟨⟨Z766,(R u57 Z3112 57),Z766,Z766⟩,⟨(R Z1515 u89 89),(R Z6314 u13 13),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2028,(R Z7018 u6 6),Z2028,Z2028⟩,⟨(R u112 Z2432 112),(R (R Z7544 u37 37) u123 123),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z3357,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1651 96),(R Z6646 u123 123),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u122 Z2165 122),(R (R (R Z7150 u7 7) u37 37) u123 123),(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨(R u113 Z2555 113),(R Z7693 u89 89),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R u113 Z2604 113),(R Z7699 u89 89),(R u67 (R u65 Z118 65) 67)⟩,⟨Z993,Z3430,Z993,Z993⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z6737 u7 7) u89 89),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u122 Z2176 122),(R Z7238 u89 89),(R u122 Z2176 122),(R u122 Z2176 122)⟩⟩,⟨⟨(R u67 Z333 67),(R u113 Z2724 113),(R Z7729 u89 89),(R u67 Z333 67)⟩,⟨(R u21 Z1161 21),Z3639,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z1856,Z6841,Z1856,Z1856⟩,⟨(R u112 Z2274 112),Z7355,(R u112 Z2274 112),(R u112 Z2274 112)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R u122 Z2988 122),(R (R Z7806 u37 37) u123 123),(R (R Z665 u69 69) u73 73)⟩,⟨Z1377,Z5526,Z1377,Z1377⟩,⟨Z1968,(R (R Z6985 u6 6) u89 89),Z1968,Z1968⟩,⟨Z2340,(R Z7490 u89 89),Z2340,Z2340⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R u122 Z3189 122),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1560 96),(R Z6346 u13 13),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2067 112),(R (R Z7081 u7 7) u13 13),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u112 Z2476 112),(R (R Z7586 u89 89) u123 123),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R (R Z2652 u50 50) u51 51),(R Z7704 u89 89),(R u67 (R u65 Z129 65) 67)⟩,⟨Z1030,Z3498,Z1030,Z1030⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z6771 u37 37),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨Z2180,Z7256,Z2180,Z2180⟩⟩,⟨⟨(R (R Z377 u6 6) u7 7),Z2795,(R Z7747 u37 37),(R (R Z377 u6 6) u7 7)⟩,⟨(R u96 Z1244 96),Z3649,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z1919 u69 69) u97 97),Z6863,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u112 Z2281 112),(R (R Z7409 u13 13) u123 123),(R u112 Z2281 112),(R u112 Z2281 112)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R u122 (R Z2997 u121 121) 122),(R Z7832 u123 123),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1450 96),(R (R Z6042 u6 6) u13 13),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2007,(R Z6994 u6 6),Z2007,Z2007⟩,⟨(R u112 Z2376 112),(R Z7515 u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R u112 (R u96 Z3300 96) 112),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1642 32),(R (R Z6504 u37 37) u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2110,(R (R Z7119 u7 7) u89 89),Z2110,Z2110⟩,⟨(R u113 Z2506 113),(R Z7616 u123 123),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),Z2678,(R (R Z7711 u37 37) u89 89),(R u67 Z173 67)⟩,⟨Z1095,Z3505,Z1095,Z1095⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6829 u89 89),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2209,Z7310,Z2209,Z2209⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z2841,(R Z7768 u123 123),(R (R Z509 u66 66) u73 73)⟩,⟨Z1315,Z3794,Z1315,Z1315⟩,⟨Z1924,(R (R (R Z6893 u6 6) u7 7) u37 37),Z1924,Z1924⟩,⟨Z2328,(R (R Z7437 u13 13) u89 89),Z2328,Z2328⟩⟩,⟨⟨Z724,(R u122 Z3092 122),Z724,Z724⟩,⟨Z1508,(R Z6142 u7 7),Z1508,Z1508⟩,⟨Z2017,(R (R Z7009 u6 6) u37 37),Z2017,Z2017⟩,⟨(R u112 Z2389 112),Z7527,(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z3328,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u96 Z1647 96),(R Z6602 u37 37),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z7126 u7 7) u89 89) u123 123),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨(R u113 Z2551 113),(R Z7690 u89 89),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R u113 Z2712 113),(R Z7717 u89 89),(R (R Z294 u66 66) u69 69)⟩,⟨Z1140,Z3617,Z1140,Z1140⟩,⟨Z1821,(R Z6833 u89 89),Z1821,Z1821⟩,⟨(R Z2240 u123 123),(R Z7347 u89 89),(R Z2240 u123 123),(R Z2240 u123 123)⟩⟩,⟨⟨(R u67 Z547 67),(R u57 (R u49 Z2908 49) 57),(R Z7780 u123 123),(R u67 Z547 67)⟩,⟨Z1368,Z3823,Z1368,Z1368⟩,⟨Z1956,(R (R Z6945 u6 6) u13 13),Z1956,Z1956⟩,⟨Z2335,(R (R (R Z7466 u13 13) u37 37) u123 123),Z2335,Z2335⟩⟩,⟨⟨Z775,Z3139,Z775,Z775⟩,⟨(R u32 Z1530 32),(R (R Z6318 u13 13) u37 37),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2050 48),(R (R Z7020 u6 6) u123 123),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u112 Z2435 112),(R Z7550 u123 123),(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z3359,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1653 96),Z6650,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u122 Z2168 122),(R (R Z7151 u7 7) u37 37),(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u122 (R u113 Z2556 113) 122),(R (R Z7695 u89 89) u123 123),(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R u113 Z2613 113),(R Z7700 u89 89),(R u67 (R u65 Z125 65) 67)⟩,⟨Z999,Z3488,Z999,Z999⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6747 u7 7),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2177,(R (R Z7240 u37 37) u89 89),Z2177,Z2177⟩⟩,⟨⟨(R u67 Z344 67),(R (R Z2759 u50 50) u53 53),(R (R Z7732 u89 89) u123 123),(R u67 Z344 67)⟩,⟨(R u32 Z1215 32),Z3641,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1858,(R Z6848 u37 37),Z1858,Z1858⟩,⟨(R u112 Z2275 112),(R (R Z7375 u37 37) u123 123),(R u112 Z2275 112),(R u112 Z2275 112)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R u122 (R Z2993 u121 121) 122),(R (R Z7817 u37 37) u123 123),(R (R Z666 u69 69) u73 73)⟩,⟨Z1380,Z5694,Z1380,Z1380⟩,⟨Z1976,(R (R (R Z6990 u6 6) u89 89) u123 123),Z1976,Z1976⟩,⟨Z2341,(R Z7512 u89 89),Z2341,Z2341⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z3208,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1601 96),(R (R Z6501 u37 37) u89 89),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2070 112),(R (R Z7084 u7 7) u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u112 Z2477 112),(R Z7587 u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z2663,(R (R Z7705 u37 37) u89 89),(R u67 (R u65 Z130 65) 67)⟩,⟨Z1040,Z3500,Z1040,Z1040⟩,⟨(R (R Z1763 u66 66) u97 97),(R (R Z6782 u13 13) u89 89),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u122 Z2182 122),(R Z7265 u37 37),(R u122 Z2182 122),(R u122 Z2182 122)⟩⟩,⟨⟨Z380,(R (R Z2810 u51 51) u53 53),Z7749,Z380⟩,⟨(R u96 Z1245 96),Z3651,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z6867 u123 123),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u112 Z2287 112),(R Z7410 u13 13),(R u112 Z2287 112),(R u112 Z2287 112)⟩⟩,⟨⟨Z702,(R u57 Z3003 57),(R Z7842 u123 123),Z702⟩,⟨(R u96 Z1456 96),(R Z6074 u6 6),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2014,(R Z7000 u6 6),Z2014,Z2014⟩,⟨(R u112 Z2385 112),(R (R Z7520 u89 89) u123 123),(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨Z920,(R u112 (R u96 Z3306 96) 112),Z920,Z920⟩,⟨(R u96 Z1644 96),(R (R Z6526 u89 89) u123 123),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R (R Z7120 u7 7) u37 37) u89 89),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R u113 Z2511 113),(R Z7632 u123 123),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),Z2679,(R Z7712 u89 89),(R u67 Z175 67)⟩,⟨(R u21 Z1102 21),Z3506,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6830 u89 89),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2217,(R Z7343 u89 89),Z2217,Z2217⟩⟩,⟨⟨Z512,Z2890,(R Z7769 u37 37),Z512⟩,⟨(R u122 Z1348 122),Z3800,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨Z1951,(R (R Z6909 u6 6) u37 37),Z1951,Z1951⟩,⟨Z2329,(R (R (R Z7442 u13 13) u89 89) u123 123),Z2329,Z2329⟩⟩,⟨⟨Z764,(R u122 Z3094 122),Z764,Z764⟩,⟨(R (R Z1513 u85 85) u89 89),(R (R Z6306 u13 13) u89 89),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2018,(R Z7016 u6 6),Z2018,Z2018⟩,⟨(R u112 Z2428 112),(R Z7531 u37 37),(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z3335,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u96 Z1648 96),(R (R Z6624 u37 37) u123 123),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2136,(R (R Z7127 u7 7) u89 89),Z2136,Z2136⟩,⟨(R u122 (R u113 Z2553 113) 122),(R Z7691 u89 89),(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R u113 Z2713 113),(R (R Z7721 u89 89) u123 123),(R (R Z295 u66 66) u69 69)⟩,⟨(R Z1143 u85 85),Z3632,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1822,(R (R Z6837 u89 89) u123 123),Z1822,Z1822⟩,⟨(R Z2241 u123 123),(R (R Z7351 u89 89) u123 123),(R Z2241 u123 123),(R Z2241 u123 123)⟩⟩,⟨⟨Z565,(R u57 (R u49 Z2910 49) 57),(R Z7796 u123 123),Z565⟩,⟨Z1374,Z3854,Z1374,Z1374⟩,⟨Z1957,(R (R Z6982 u6 6) u89 89),Z1957,Z1957⟩,⟨Z2337,(R (R Z7472 u13 13) u123 123),Z2337,Z2337⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z3152 u121 121),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1548 96),(R Z6322 u13 13),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2058 112),(R (R Z7036 u6 6) u123 123),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u112 Z2472 112),(R Z7566 u123 123),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z3395,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1655 96),(R Z6712 u123 123),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u122 Z2170 122),(R (R Z7156 u7 7) u123 123),(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u122 (R u113 Z2557 113) 122),(R Z7696 u89 89),(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9979 ok9979)
