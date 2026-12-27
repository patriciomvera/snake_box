import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s18619 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7822230227550390878248) (lf 57349) (lf 57349)) (node (lf 12483739828) (lf 8781541981979301953572) (lf 12483739828) (lf 12483739828)) (lf 16846135515) (lf 3408193)) (node (node (lf 918828892453707908) (lf 9372062982216054931510) (lf 918828892453707908) (lf 918828892453707908)) (lf 4094074925) (lf 16712081609) (lf 963877532305375248)) (node (node (lf 119859250970780) (lf 1157533966891794468) (lf 119859250970780) (lf 119859250970780)) (lf 1646665) (lf 136905641074869) (lf 6641584554839210524696)) (node (node (lf 1400875) (lf 9395421196) (lf 1400875) (lf 1400875)) (lf 1728595) (lf 1056895) (lf 9298140881439586730008))) (node (node (node (lf 1155205) (lf 8043618178033072422952) (lf 1155205) (lf 1155205)) (node (lf 12416622757) (lf 115460130095146) (lf 12416622757) (lf 12416622757)) (lf 8389369885) (lf 3342675)) (node (node (lf 9346855575561) (lf 9372062992111659581512) (lf 9346855575561) (lf 9346855575561)) (lf 4228341815) (lf 16846250155) (lf 1144026468625399884)) (node (node (lf 10551960982613844549646) (lf 13288874054) (lf 10551960982613844549646) (lf 10551960982613844549646)) (lf 1053962173398212802) (lf 140204310192311) (lf 6641611576436974796824)) (node (node (lf 103915460059301) (lf 738668406630432782) (lf 103915460059301) (lf 103915460059301)) (lf 16443449557) (lf 3350935) (lf 9371702679952213475356))) (node (node (node (lf 40133315338245) (lf 7527055302971760164908) (lf 40133315338245) (lf 40133315338245)) (node (lf 8120639529) (lf 130855440597066) (lf 8120639529) (lf 8120639529)) (lf 8523604047) (lf 3342703)) (node (node (lf 14295670937) (lf 1157502079175065608) (lf 14295670937) (lf 14295670937)) (lf 516157) (lf 1144046262788374734) (lf 6420241635954756255760)) (node (node (lf 3557072901) (lf 1157555959406379078) (lf 3557072901) (lf 3557072901)) (lf 61029271330887) (lf 69827377979483) (lf 6863008534118911098904)) (node (node (lf 97318524510375) (lf 137448483930126) (lf 97318524510375) (lf 97318524510375)) (lf 1108007568621101266) (lf 3490073) (lf 6862945487022662680606))) (node (node (node (lf 5033271307) (lf 9371765743541136310324) (lf 5033271307) (lf 5033271307)) (node (lf 16845873339) (lf 9224281872839343685702) (lf 16845873339) (lf 16845873339)) (lf 2105567) (lf 3187075)) (node (node (lf 47832447049751) (lf 1157516373229092878) (lf 47832447049751) (lf 47832447049751)) (lf 1450145) (lf 16846332147) (lf 6346391613663047041048)) (node (node (lf 1384489) (lf 9126985736) (lf 1384489) (lf 1384489)) (lf 8781587041621250719886) (lf 16980599029) (lf 8043681219631762702360)) (node (node (lf 8781505959783715651726) (lf 1098987168514752534) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 16711885013) (lf 3162411) (lf 9150485867354883948574)))) (node (node (node (node (lf 155655) (lf 9371756729744811786280) (lf 155655) (lf 155655)) (node (lf 16241868982) (lf 9224480012531250675748) (lf 16241868982) (lf 16241868982)) (lf 16846151899) (lf 3227975)) (node (node (lf 43433863553039) (lf 8043681238323460374586) (lf 43433863553039) (lf 43433863553039)) (lf 8389107741) (lf 16644964552) (lf 878294296514854936)) (node (node (lf 1279072873855819788) (lf 1157540564095877158) (lf 1279072873855819788) (lf 1279072873855819788)) (lf 14564270279) (lf 1135041812513849524) (lf 7600815246673852039192)) (node (node (lf 1342104577880973322) (lf 9002749775282748817420) (lf 1342104577880973322) (lf 1342104577880973322)) (lf 1522266157846519826) (lf 2105599) (lf 6198817663272125448220))) (node (node (node (lf 1543577607) (lf 7896107275837910876200) (lf 1543577607) (lf 1543577607)) (node (lf 65425170161687) (lf 137450362978346) (lf 65425170161687) (lf 65425170161687)) (lf 14832853149) (lf 3318163)) (node (node (lf 82209907429036952849072136) (lf 9371927887421373104206) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 8523341871) (lf 138554573144236) (lf 1080983770423492698)) (node (node (lf 270367) (lf 13557047370) (lf 270367) (lf 270367)) (lf 14832738507) (lf 1144050661371592886) (lf 7527055291976643887128)) (node (node (lf 11879686309) (lf 7748371179367729233934) (lf 11879686309) (lf 11879686309)) (lf 52232641470487) (lf 3514795) (lf 7600842270470639566876))) (node (node (node (lf 40134926082057) (lf 9150485875051465343020) (lf 40134926082057) (lf 40134926082057)) (node (lf 12416639129) (lf 130855977467986) (lf 12416639129) (lf 12416639129)) (lf 17114587355) (lf 3457393)) (node (node (lf 14295670917) (lf 725157614727577612) (lf 14295670917) (lf 14295670917)) (lf 1564861) (lf 1144045712696787118) (lf 9371729694952907980816)) (node (node (lf 810742502202318980) (lf 1157540566511796298) (lf 810742502202318980) (lf 810742502202318980)) (lf 114912858267791) (lf 1702429936701104218) (lf 7822239225953552613400)) (node (node (lf 131403519221903) (lf 11140382742) (lf 131403519221903) (lf 131403519221903)) (lf 1777753) (lf 3473693) (lf 7895963155152276619294))) (node (node (node (lf 1155085) (lf 9371873829932193398836) (lf 1155085) (lf 1155085)) (node (lf 1564859) (lf 9224444002425929318470) (lf 1564859) (lf 1564859)) (lf 1810593) (lf 3309947)) (node (node (lf 1253401) (lf 17248141326) (lf 1253401) (lf 1253401)) (lf 1630403) (lf 16577880275) (lf 6862900447727854010392)) (node (node (lf 11342766245) (lf 91268592222216) (lf 11342766245) (lf 11342766245)) (lf 5436465225) (lf 69827243729007) (lf 9371846792941266337816)) (node (node (lf 7583703057) (lf 93469494558756) (lf 7583703057) (lf 7583703057)) (lf 16711884953) (lf 3309867) (lf 9372026940224896368670)))) (node (node (node (node (lf 1589380) (lf 7896026211044618059816) (lf 1589380) (lf 1589380)) (node (lf 12416622757) (lf 111061815083046) (lf 12416622757) (lf 12416622757)) (lf 9224371956933029675210) (lf 3195211)) (node (node (lf 113811198713999) (lf 9298086856935755857978) (lf 113811198713999) (lf 113811198713999)) (lf 16980091067) (lf 1958123) (lf 900827138058944536)) (node (node (lf 1548445) (lf 11408850977) (lf 1548445) (lf 1548445)) (lf 1663051) (lf 69827109511223) (lf 8855193843688383250456)) (node (node (lf 128655344124075) (lf 93467883945996) (lf 128655344124075) (lf 128655344124075)) (lf 1089990970954113218) (lf 3195139) (lf 6420223628153316507676))) (node (node (node (lf 2617368583) (lf 7822347321140702724136) (lf 2617368583) (lf 2617368583)) (node (lf 12819292327) (lf 9002956957358282653738) (lf 12819292327) (lf 12819292327)) (lf 14832738461) (lf 3473761)) (node (node (lf 97316510998665) (lf 9298140915524447191126) (lf 97316510998665) (lf 97316510998665)) (lf 12819325087) (lf 1957999) (lf 5756068777307456864272)) (node (node (lf 1319071) (lf 17248977012) (lf 1319071) (lf 1319071)) (lf 990906280989769868) (lf 13872528070710259286072) (lf 8043564126041450856472)) (node (node (lf 12684992653) (lf 93468018163726) (lf 12684992653) (lf 12684992653)) (lf 65427317907479) (lf 3293455) (lf 7896107269240841109532))) (node (node (node (lf 110512261177481) (lf 7822320302841473335342) (lf 110512261177481) (lf 110512261177481)) (node (lf 16711622837) (lf 134156391448686) (lf 16711622837) (lf 16711622837)) (lf 14967038111) (lf 3252619)) (node (node (lf 116560313385092) (lf 17248124940) (lf 116560313385092) (lf 116560313385092)) (lf 2105535) (lf 1657395039200477232) (lf 9372080975723843518480)) (node (node (lf 1368103) (lf 1157555960211685458) (lf 1368103) (lf 1368103)) (lf 131406606491851) (lf 140204578660539) (lf 9297978751853001097240)) (node (node (lf 105015105904783) (lf 13288128534) (lf 105015105904783) (lf 105015105904783)) (lf 5973385289) (lf 3473695) (lf 7527046288075924013086))) (node (node (node (lf 42334217805837) (lf 7896107283534492270646) (lf 42334217805837) (lf 42334217805837)) (lf 16845856939) (lf 2105553) (lf 3441021)) (node (node (lf 14563877001) (lf 1318934) (lf 14563877001) (lf 14563877001)) (lf 1468216364308684806) (lf 1990867) (lf 7895918115857467949080)) (node (node (lf 12416524455) (lf 108860778528776) (lf 12416524455) (lf 12416524455)) (lf 14027448521) (lf 140204578889967) (lf 8043708241229526974488)) (node (node (lf 16174686383) (lf 9224137738959569895460) (lf 16174686383) (lf 16174686383)) (lf 67626206978123) (lf 3457325) (lf 6641611585233067819048)))) (node (node (node (node (lf 2483134469) (lf 7379535391378320605224) (lf 2483134469) (lf 2483134469)) (node (lf 16443220149) (lf 135251071254566) (lf 16443220149) (lf 16443220149)) (lf 6241820749) (lf 3195219)) (node (node (lf 113261375783055) (lf 9371909862027747311674) (lf 113261375783055) (lf 113261375783055)) (lf 12684992669) (lf 16846282987) (lf 963877534184423468)) (node (node (lf 1302559) (lf 891806195512819754) (lf 1302559) (lf 1302559)) (lf 120410416455883) (lf 1684412239320891446) (lf 6420241640352802766872)) (node (node (lf 90671650296583557193433100) (lf 130851279847436) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 14564368595) (lf 3260675) (lf 7600815248872875294748))) (node (node (node (lf 4765048839) (lf 9150548923247225389096) (lf 4765048839) (lf 4765048839)) (node (lf 1515577) (lf 134153707094086) (lf 1515577) (lf 1515577)) (lf 8523604059) (lf 3244399)) (node (node (lf 5570224147) (lf 9372026973210245202010) (lf 5570224147) (lf 5570224147)) (lf 17114325175) (lf 1648379043718479918) (lf 6420169578360718196752)) (node (node (lf 1351717) (lf 16778535034) (lf 1351717) (lf 1351717)) (lf 44535523106831) (lf 16712114393) (lf 6715425574329711493144)) (node (node (lf 61026049810471) (lf 115458251046926) (lf 61026049810471) (lf 61026049810471)) (lf 135804653068499) (lf 3277079) (lf 6346436652957855711262))) (node (node (node (lf 900812294115631236) (lf 9371900848231422787630) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1531963) (lf 137455329034356) (lf 1531963) (lf 1531963)) (lf 106390194915959185433296928) (lf 3408249)) (node (node (lf 47830836387863) (lf 1157540562351046668) (lf 47830836387863) (lf 47830836387863)) (lf 2105533) (lf 1974481) (lf 7379400274593406222360)) (node (node (lf 100617059377319) (lf 1157562559697469558) (lf 100617059377319) (lf 100617059377319)) (lf 131405532684431) (lf 9372076526007534436538) (lf 7896044216647034552344)) (node (node (lf 131404458745999) (lf 16375513110) (lf 131404458745999) (lf 131404458745999)) (lf 14564384969) (lf 3227943) (lf 7600959365160463040542))) (node (node (node (lf 112711552966797) (lf 9371864823832450269238) (lf 112711552966797) (lf 112711552966797)) (lf 4094124085) (lf 1925315) (lf 3383707)) (node (node (lf 14698373277) (lf 11006148641) (lf 14698373277) (lf 14698373277)) (lf 963883583378350274) (lf 8121131093) (lf 9297870665461944008728)) (node (node (lf 12416524453) (lf 134149546344456) (lf 12416524453) (lf 12416524453)) (lf 16174948557) (lf 9445881521099733975230) (lf 7896161310237346398232)) (node (node (lf 11879653521) (lf 130852890460196) (lf 11879653521) (lf 11879653521)) (lf 67626072694859) (lf 3391803) (lf 7895990182247599030312))))) (node (node (node (node (node (lf 90117) (lf 7896017203845363302440) (lf 90117) (lf 90117)) (node (lf 133053390700724) (lf 9076689887159191650340) (lf 133053390700724) (lf 133053390700724)) (lf 122610245066955) (lf 3440961)) (node (node (lf 1171471) (lf 9372080996614564446262) (lf 1171471) (lf 1171471)) (lf 4094074909) (lf 16712081577) (lf 981891930814890000)) (node (node (lf 14631256220) (lf 1157518573862993958) (lf 14631256220) (lf 14631256220)) (lf 44535120453641) (lf 1135043461982863572) (lf 6715371531134182948888)) (node (node (lf 32438747504683) (lf 6272631652368769122316) (lf 32438747504683) (lf 32438747504683)) (lf 50033618231379) (lf 1056893) (lf 9372026936926361485336))) (node (node (node (lf 11074117765) (lf 7527172394363048755240) (lf 11074117765) (lf 11074117765)) (node (lf 12685058213) (lf 130853293113386) (lf 12685058213) (lf 12685058213)) (lf 14832853205) (lf 3391829)) (node (node (lf 26939175854089) (lf 9372081006510169096264) (lf 26939175854089) (lf 26939175854089)) (lf 4228341791) (lf 15772246187) (lf 963883583041880142)) (node (node (lf 12819095695) (lf 17248600134) (lf 12819095695) (lf 12819095695)) (lf 1679437) (lf 1144050661371822294) (lf 6715398552731947221016)) (node (node (lf 11611234469) (lf 9529638926) (lf 11611234469) (lf 11611234469)) (lf 1098999269854716114) (lf 3416479) (lf 7379472334386467536924))) (node (node (node (lf 40134925950981) (lf 7379535393577343860780) (lf 40134925950981) (lf 40134925950981)) (node (lf 8120639513) (lf 134153975529546) (lf 8120639513) (lf 8120639513)) (lf 8523603999) (lf 3375473)) (node (node (lf 12147990661) (lf 141296371154952) (lf 12147990661) (lf 12147990661)) (lf 499769) (lf 1144046262788374702) (lf 7600833256674315042832)) (node (node (lf 10773132750418941878276) (lf 1157559257941311558) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 52232104501263) (lf 69827377979451) (lf 7379517368183718068248)) (node (node (lf 97318524510351) (lf 9002902898769591320590) (lf 97318524510351) (lf 97318524510351)) (lf 1108004270019068102) (lf 3375389) (lf 7379454321087469649950))) (node (node (node (lf 2885804043) (lf 7822320306140008218676) (lf 2885804043) (lf 2885804043)) (node (lf 12685107371) (lf 9002956972751445442630) (lf 12685107371) (lf 12685107371)) (lf 1826977) (lf 3219847)) (node (node (lf 84023517438318590189256710) (lf 765700456868823054) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 2105521) (lf 16443662547) (lf 6420178589958019465240)) (node (node (lf 22542605918217) (lf 891787497707847688) (lf 22542605918217) (lf 22542605918217)) (lf 8781650092566125297806) (lf 16980598973) (lf 8855337958876459368472)) (node (node (lf 8781505959783715618958) (lf 1107994367903711254) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 14564368537) (lf 3195179) (lf 7600977379558972555294)))) (node (node (node (node (lf 155659) (lf 7379517376979811090472) (lf 155659) (lf 155659)) (node (lf 1482805) (lf 93469628776486) (lf 1482805) (lf 1482805)) (lf 138003407855819) (lf 3260743)) (node (node (lf 43433863667727) (lf 9150485882748046737466) (lf 43433863667727) (lf 43433863667727)) (lf 12685107381) (lf 16644964520) (lf 878297595049787416)) (node (node (lf 1279072875734892573) (lf 1157555957258895398) (lf 1279072875734892573) (lf 1279072875734892573)) (lf 13490512009) (lf 1135043461982617780) (lf 7822176175558769311768)) (node (node (lf 102816082665643) (lf 6272640659568023879692) (lf 102816082665643) (lf 102816082665643)) (lf 120410953392339) (lf 2105597) (lf 6346391615862070296604))) (node (node (node (lf 2617319431) (lf 8043681228427855724584) (lf 2617319431) (lf 2617319431)) (node (lf 65424633159703) (lf 7453376411968333201450) (lf 65424633159703) (lf 65424633159703)) (lf 14832804045) (lf 3375457)) (node (node (lf 79724190736521) (lf 9372026966613175435342) (lf 79724190736521) (lf 79724190736521)) (lf 8523341855) (lf 131957100478636) (lf 1135039060579942512)) (node (node (lf 270365) (lf 14094180434) (lf 270365) (lf 270365)) (lf 13758980237) (lf 1144050111280234678) (lf 7600842268271616311320)) (node (node (lf 11879686285) (lf 9076536752677232869390) (lf 11879686285) (lf 11879686285)) (lf 65426781003847) (lf 3383707) (lf 7379517370382741323804))) (node (node (node (lf 92918464454789) (lf 7379508373079091216430) (lf 92918464454789) (lf 92918464454789)) (node (lf 16711622839) (lf 134154512400466) (lf 16711622839) (lf 16711622839)) (lf 14967070879) (lf 3482023)) (node (node (lf 98966516727940) (lf 1157516373094875148) (lf 98966516727940) (lf 98966516727940)) (lf 1564857) (lf 1974385) (lf 9371765723749927010320)) (node (node (lf 94569275629700) (lf 1157555959674814538) (lf 94569275629700) (lf 94569275629700)) (lf 131405666967695) (lf 1702428837122097210) (lf 7896026202248525037592)) (node (node (lf 105015105904807) (lf 11408850966) (lf 105015105904807) (lf 105015105904807)) (lf 5973401685) (lf 3490077) (lf 8043537107742221467678))) (node (node (node (lf 24740957921293) (lf 9372026952319524274228) (lf 24740957921293) (lf 24740957921293)) (node (lf 16845889723) (lf 9003083075740035301450) (lf 16845889723) (lf 16845889723)) (lf 1777873) (lf 3342715)) (node (node (lf 10330573028833030774806) (lf 1157536164438687758) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 1663171) (lf 2023667) (lf 7379409281792660979736)) (node (node (lf 97318121824393) (lf 7748380183268449107976) (lf 97318121824393) (lf 97318121824393)) (lf 7583965257) (lf 115457138711704186634616894) (lf 7600977376260437671960)) (node (node (lf 11879702701) (lf 7305676355290286866468) (lf 11879702701) (lf 11879702701)) (lf 1794139) (lf 3326251) (lf 9372080983420424912926)))) (node (node (node (node (lf 1089541) (lf 8043600163634562908200) (lf 1089541) (lf 1089541)) (node (lf 1515701) (lf 115459861659686) (lf 1515701) (lf 1515701)) (lf 1810525) (lf 3244363)) (node (node (lf 113811198828687) (lf 9371873833230728282170) (lf 113811198828687) (lf 113811198828687)) (lf 12685058221) (lf 2056427) (lf 927848735823216664)) (node (node (lf 1810589) (lf 11409825834) (lf 1810589) (lf 1810589)) (lf 1486230763086635018) (lf 66528440148023) (lf 9150341748868272947224)) (node (node (lf 1417261) (lf 108861046964236) (lf 1417261) (lf 1417261)) (lf 1744981) (lf 3219847) (lf 6641584557038233780252))) (node (node (node (lf 4764852231) (lf 9150512894450206359592) (lf 4764852231) (lf 4764852231)) (node (lf 16577454263) (lf 111063962566726) (lf 16577454263) (lf 16577454263)) (lf 1826911) (lf 3490145)) (node (node (lf 7674566190327676371080) (lf 9371927891819419615318) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 17114325179) (lf 69826572574799) (lf 6346364587667236257808)) (node (node (lf 1319069) (lf 16510099574) (lf 1319069) (lf 1319069)) (lf 1695823) (lf 13872528070710125068344) (lf 9150368770466037219352)) (node (node (lf 6936768500368374268044) (lf 9002776797980024717326) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 65426780905495) (lf 3490065) (lf 9150485866255372320796))) (node (node (node (lf 110512261243017) (lf 7896107279136445759534) (lf 110512261243017) (lf 110512261243017)) (node (lf 12416524441) (lf 135255903092846) (lf 12416524441) (lf 12416524441)) (lf 17114587343) (lf 3277175)) (node (node (lf 116560313417860) (lf 891801246301208588) (lf 116560313417860) (lf 116560313417860)) (lf 1548473) (lf 1974511) (lf 6198808653873847435288)) (node (node (lf 1324083581899038726) (lf 1157562557281550418) (lf 1324083581899038726) (lf 1324083581899038726)) (lf 131405532717199) (lf 9372081034555501134042) (lf 9371765728147973521432)) (node (node (lf 131404458746027) (lf 13556596758) (lf 131404458746027) (lf 131404458746027)) (lf 8120901717) (lf 3490079) (lf 7379481342685233922078))) (node (node (node (lf 86321394720901) (lf 8043681236124437119030) (lf 86321394720901) (lf 86321394720901)) (lf 2056379) (lf 1712289) (lf 3473789)) (node (node (lf 972878685320454280) (lf 141300532297750) (lf 972878685320454280) (lf 972878685320454280)) (lf 1468220762355195910) (lf 2007157) (lf 8043492068447412797464)) (node (node (lf 11342766217) (lf 111059801817096) (lf 11342766217) (lf 11342766217)) (lf 16174948559) (lf 140204578824415) (lf 9150512885654113337368)) (node (node (lf 11879686313) (lf 108862657576996) (lf 11879686313) (lf 11879686313)) (lf 52232909905995) (lf 3391797) (lf 6715398561528040243240)))) (node (node (node (node (lf 9463472261) (lf 7600896320263237877800) (lf 9463472261) (lf 9463472261)) (node (lf 1482917) (lf 137450094542886) (lf 1482917) (lf 1482917)) (lf 8389369941) (lf 3227987)) (node (node (lf 927837191354318991) (lf 9150539933640156676168) (lf 927837191354318991) (lf 927837191354318991)) (lf 16980091053) (lf 16040943819) (lf 927848737299611694)) (node (node (lf 34636696838159) (lf 909820594022334506) (lf 34636696838159) (lf 34636696838159)) (lf 129207314800843) (lf 1684415537855774774) (lf 7527046284777389129752)) (node (node (lf 11068316686594672459788) (lf 134149814779916) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 134705007206611) (lf 3293443) (lf 7895963154052764991516))) (node (node (node (lf 1122313) (lf 9372026945722454507560) (lf 1122313) (lf 1122313)) (node (lf 3825655861) (lf 135253218738246) (lf 3825655861) (lf 3825655861)) (lf 6376087583) (lf 3260783)) (node (node (lf 12147990681) (lf 9372063014101892137072) (lf 12147990681) (lf 12147990681)) (lf 12819226783) (lf 1648386740299874350) (lf 7600761199080276983824)) (node (node (lf 3020234789) (lf 16778272890) (lf 3020234789) (lf 3020234789)) (lf 61028197556295) (lf 16712114361) (lf 7379508360984463310872)) (node (node (lf 34637770743823) (lf 130851414065166) (lf 34637770743823) (lf 34637770743823)) (lf 135804116164807) (lf 3326231) (lf 6420223629252828135454))) (node (node (node (lf 900812294652502148) (lf 9372062977818008420398) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1414197357364871227) (lf 137455463252086) (lf 1414197357364871227) (lf 1414197357364871227)) (lf 1827037) (lf 3424633)) (node (node (lf 47832447000599) (lf 1157559254048997388) (lf 47832447000599) (lf 47832447000599)) (lf 1515697) (lf 1974449) (lf 7526974227183351070744)) (node (node (lf 11678318759) (lf 76974940848136) (lf 11678318759) (lf 11678318759)) (lf 131406606491791) (lf 2072701) (lf 7600959361861928157208)) (node (node (lf 7010555477762724118670) (lf 16509747222) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 16711885015) (lf 3260711) (lf 7822320294045380313118))) (node (node (node (lf 774704907479523460) (lf 9371900852629469298742) (lf 774704907479523460) (lf 774704907479523460)) (lf 4094124077) (lf 1990851) (lf 3441023)) (node (node (lf 14698373279) (lf 11007172644) (lf 14698373279) (lf 14698373279)) (lf 113263121064130) (lf 66528305913909) (lf 9371657641756916432920)) (node (node (lf 11342749833) (lf 135249057988616) (lf 11342749833) (lf 11342749833)) (lf 14027432081) (lf 9445881521099197104318) (lf 8043744270026546003992)) (node (node (lf 16174686377) (lf 135250937036836) (lf 16174686377) (lf 16174686377)) (lf 12765570287955625001034) (lf 3473723) (lf 6715425583125804515368))))) (node (node (node (node (node (lf 155653) (lf 8043591156435308150824) (lf 155653) (lf 155653)) (node (lf 16241836212) (lf 9224263839749136498724) (lf 16241836212) (lf 16241836212)) (lf 14967070931) (lf 3506497)) (node (node (lf 25840603766799) (lf 7822320309438543102010) (lf 25840603766799) (lf 25840603766799)) (lf 8389107765) (lf 16174882985) (lf 1135014318145765392)) (node (node (lf 14631256222) (lf 17248337958) (lf 14631256222) (lf 14631256222)) (lf 48933166964745) (lf 1135043461982863540) (lf 6862945483724127797272)) (node (node (lf 1342097980676988938) (lf 90169349013516) (lf 1342097980676988938) (lf 1342097980676988938)) (lf 1522263958689046546) (lf 1056889) (lf 9372062965723380514840))) (node (node (node (lf 1351813) (lf 7600959370658021179432) (lf 1351813) (lf 1351813)) (node (lf 16443154597) (lf 134151828045866) (lf 16443154597) (lf 16443154597)) (lf 14832853197) (lf 3424597)) (node (node (lf 44531361898505) (lf 9371909873022863589454) (lf 44531361898505) (lf 44531361898505)) (lf 8523341883) (lf 15772262573) (lf 981902379597906006)) (node (node (lf 14966579343) (lf 13556596769) (lf 14966579343) (lf 14966579343)) (lf 44535388921869) (lf 1144050661371822262) (lf 6862972505321892069400)) (node (node (lf 12684992683) (lf 90169483231246) (lf 12684992683) (lf 12684992683)) (lf 1761367) (lf 3449251) (lf 7379481341585722294300))) (node (node (node (lf 22541666230281) (lf 7822320301741961707564) (lf 22541666230281) (lf 22541666230281)) (node (lf 12416639157) (lf 135253487173706) (lf 12416639157) (lf 12416639157)) (lf 14967070935) (lf 3408241)) (node (node (lf 14295474309) (lf 17248092168) (lf 14295474309) (lf 14295474309)) (lf 466993) (lf 1080995317913600174) (lf 7527055287578597376016)) (node (node (lf 99517413531813) (lf 1157560357452955718) (lf 99517413531813) (lf 99517413531813)) (lf 61028197523471) (lf 68727731871803) (lf 7527091320773662916632)) (node (node (lf 97318524477583) (lf 9003083042754686468110) (lf 97318524477583) (lf 97318524477583)) (lf 1108007568621101254) (lf 3391773) (lf 7600815249972386922526))) (node (node (node (lf 5033287691) (lf 7896107282434980642868) (lf 5033287691) (lf 5033287691)) (node (lf 16845873339) (lf 9003083073541012045894) (lf 16845873339) (lf 16845873339)) (lf 1810649) (lf 3244411)) (node (node (lf 84023517546404981246148614) (lf 1157518572252381198) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 2105505) (lf 2007283) (lf 6641539518842936737816)) (node (node (lf 101716168335525) (lf 1125974681820774408) (lf 101716168335525) (lf 101716168335525)) (lf 8781650092566125265038) (lf 9445872513900345000124) (lf 9150485864056349065240)) (node (node (lf 8781505959233624260750) (lf 1126008766681628694) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 16711885001) (lf 3244331) (lf 7896134291938117009438)))) (node (node (node (node (lf 1161938600137375748) (lf 7600878305864728363048) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1387141674337476644) (lf 7453250308979743342630) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 14698569931) (lf 3293511)) (node (node (lf 81605370723237347941498886) (lf 9298059835337991585850) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 12685107373) (lf 16107765928) (lf 878300893584719896)) (node (node (lf 10478164998020239958028) (lf 1157560355305472038) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 14564270217) (lf 2023543) (lf 7895963151853741735960)) (node (node (lf 128654538801323) (lf 91268860657676) (lf 128654538801323) (lf 128654538801323)) (lf 1089988771796639938) (lf 2105593) (lf 7600770212876601507868))) (node (node (node (lf 4764803079) (lf 9150485872852442087464) (lf 4764803079) (lf 4764803079)) (node (lf 12416639143) (lf 9002902914162754109482) (lf 12416639143) (lf 12416639143)) (lf 14832803997) (lf 3408225)) (node (node (lf 97316511015053) (lf 9372081009808703979598) (lf 97316511015053) (lf 97316511015053)) (lf 12819325111) (lf 138554170245292) (lf 1144046259834699888)) (node (node (lf 270361) (lf 15973228654) (lf 270361) (lf 270361)) (lf 14027432077) (lf 2039929) (lf 7822203197156533583896)) (node (node (lf 12684992677) (lf 9224110705267177717774) (lf 12684992677) (lf 12684992677)) (lf 47834326425623) (lf 3211535) (lf 9371765730346996776988))) (node (node (node (lf 110510650499205) (lf 7527172397661583638574) (lf 110510650499205) (lf 110510650499205)) (node (lf 12416622761) (lf 135254024044626) (lf 12416622761) (lf 12416622761)) (lf 14967038159) (lf 3506545)) (node (node (lf 116558702772356) (lf 765700456734605324) (lf 116558702772356) (lf 116558702772356)) (lf 1564849) (lf 1657395039200722992) (lf 7600977371862391160848)) (node (node (lf 98967322140804) (lf 1157560357721391178) (lf 98967322140804) (lf 98967322140804)) (lf 131405532717255) (lf 1702429936633724986) (lf 8043600154838469885976)) (node (node (lf 96218744414351) (lf 891806189405683734) (lf 96218744414351) (lf 96218744414351)) (lf 5973401673) (lf 3359007) (lf 9150341752166807830558))) (node (node (node (lf 42333143965709) (lf 7379535399074901999670) (lf 42333143965709) (lf 42333143965709)) (lf 16845889723) (lf 2105561) (lf 3391869)) (node (node (lf 10330573028833030774792) (lf 1157555955648282638) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 1728707) (lf 16846315731) (lf 7600770210677578252312)) (node (node (lf 11879653543) (lf 93467615510536) (lf 11879653543) (lf 11879653543)) (lf 7583965201) (lf 115457138711704186097745982) (lf 7822347312344609701912)) (node (node (lf 11879702697) (lf 7453250307880231714852) (lf 11879702697) (lf 11879702697)) (lf 51133398278219) (lf 3391789) (lf 7379472340983537303592)))) (node (node (node (node (lf 872488965) (lf 9150404808059149271080) (lf 872488965) (lf 872488965)) (node (lf 16443187381) (lf 130853024677926) (lf 16443187381) (lf 16443187381)) (lf 6241869909) (lf 3293515)) (node (node (lf 95668115996815) (lf 8043744288718243676218) (lf 95668115996815) (lf 95668115996815)) (lf 12685058205) (lf 1925323) (lf 963877532842246168)) (node (node (lf 14832607389) (lf 11409563690) (lf 14832607389) (lf 14832607389)) (lf 1486237360156401674) (lf 69826975031351) (lf 9297915701458217795608)) (node (node (lf 33538124898341) (lf 111060070252556) (lf 33538124898341) (lf 33538124898341)) (lf 1531274456747122770) (lf 3227907) (lf 6715371533333206204444))) (node (node (node (lf 2617434119) (lf 7896161319033439420456) (lf 2617434119) (lf 2617434119)) (node (lf 16577388711) (lf 115462009143366) (lf 16577388711) (lf 16577388711)) (lf 6376087639) (lf 3514795)) (node (node (lf 7674638256168252850312) (lf 9372026971011221946454) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12819292335) (lf 69826572574767) (lf 7526956208386795044880)) (node (node (lf 1319065) (lf 17248993398) (lf 1319065) (lf 1319065)) (lf 44535523139655) (lf 16712130805) (lf 9297942723055982067736)) (node (node (lf 1433647) (lf 108861181181966) (lf 1433647) (lf 1433647)) (lf 119311441748167) (lf 3211543) (lf 9371846795140289593372))) (node (node (node (lf 756688309946753156) (lf 8043681231726390607918) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 16711622825) (lf 137454926381166) (lf 16711622825) (lf 16711622825)) (lf 14966972575) (lf 3309943)) (node (node (lf 17044108140563) (lf 909815644810723340) (lf 17044108140563) (lf 17044108140563)) (lf 1548465) (lf 16175194289) (lf 6346382606463792283672)) (node (node (lf 1324087979945549830) (lf 1157560360137310318) (lf 1324087979945549830) (lf 1324087979945549830)) (lf 131406606491847) (lf 9372081034555501134010) (lf 7379535382582227583000)) (node (node (lf 131403384971407) (lf 14093533206) (lf 131403384971407) (lf 131403384971407)) (lf 8120901657) (lf 3178789) (lf 7379508364282998194206))) (node (node (node (lf 112709673787525) (lf 9150485880549023481910) (lf 112709673787525) (lf 112709673787525)) (lf 16845856939) (lf 9445732885817342951584) (lf 3506557)) (node (node (lf 12550660253) (lf 141303619682326) (lf 12550660253) (lf 12550660253)) (lf 1468220762757849094) (lf 68727597867093) (lf 8855148807692109463576)) (node (node (lf 11879653541) (lf 115457848393736) (lf 11879653541) (lf 11879653541)) (lf 14027448465) (lf 140204578693311) (lf 9298086838244058185752)) (node (node (lf 11879686289) (lf 111061680865316) (lf 11879686289) (lf 11879686289)) (lf 67626341195859) (lf 3424565) (lf 7379481348182792060968)))) (node (node (node (node (lf 1122437) (lf 7822257249148155150376) (lf 1122437) (lf 1122437)) (node (lf 16443154597) (lf 108863060230186) (lf 16443154597) (lf 16443154597)) (lf 6241820701) (lf 3277139)) (node (node (lf 113261375897743) (lf 9150548940839411433544) (lf 113261375897743) (lf 113261375897743)) (lf 16980091037) (lf 16040943787) (lf 963877534855512118)) (node (node (lf 52228882882575) (lf 945849391041364010) (lf 52228882882575) (lf 52228882882575)) (lf 1053955576194228418) (lf 140204444672183) (lf 7600833261072361553944)) (node (node (lf 97318390292621) (lf 135249326424076) (lf 97318390292621) (lf 97318390292621)) (lf 14832804051) (lf 3318163) (lf 9150341751067296202780))) (node (node (node (lf 13745036271621) (lf 9372062974519473537064) (lf 13745036271621) (lf 13745036271621)) (node (lf 8120639543) (lf 137452242026566) (lf 8120639543) (lf 8120639543)) (lf 6376054863) (lf 3285391)) (node (node (lf 14295474329) (lf 9372081028500401651824) (lf 14295474329) (lf 14295474329)) (lf 17114325167) (lf 131407411798191) (lf 6346391609265000529936)) (node (node (lf 2751766533) (lf 17249026170) (lf 2751766533) (lf 2751766533)) (lf 43435743043599) (lf 9445854497302812229816) (lf 7600869289869380583448)) (node (node (lf 61026049810447) (lf 134149948997646) (lf 61026049810447) (lf 61026049810447)) (lf 9076798002144061571270) (lf 3408153) (lf 6641584558137745408030))) (node (node (node (lf 1006739467) (lf 9372080992216517935150) (lf 1006739467) (lf 1006739467)) (node (lf 12685107371) (lf 8781560015069509140550) (lf 12685107371) (lf 12685107371)) (lf 1827033) (lf 3449251)) (node (node (lf 30238650327059) (lf 1157560353560641548) (lf 30238650327059) (lf 30238650327059)) (lf 1515681) (lf 16174948529) (lf 7600761203478323494936)) (node (node (lf 12215189671) (lf 78074452492296) (lf 12215189671) (lf 12215189671)) (lf 8781650092566125297862) (lf 14020102025499227619420) (lf 7822320290746845429784)) (node (node (lf 8781505959783715651750) (lf 16778215446) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14564384921) (lf 3309863) (lf 7896107270340352737310))) (node (node (node (lf 918820095555379332) (lf 9371909859828724056118) (lf 918820095555379332) (lf 918820095555379332)) (lf 4094124061) (lf 16242262210) (lf 3473791)) (node (node (lf 12483543196) (lf 11006910500) (lf 12483543196) (lf 12483543196)) (lf 117661167575234) (lf 139104933028053) (lf 6346436649659320827928)) (node (node (lf 11879653513) (lf 137448081276936) (lf 11879653513) (lf 11879653513)) (lf 16174948553) (lf 9445881518900173848766) (lf 9150548914451132366872)) (node (node (lf 12550856885) (lf 137449960325156) (lf 12550856885) (lf 12550856885)) (lf 12765696389844770185298) (lf 3350935) (lf 7379508369780556333096))))) (node (node (node (node (node (lf 90119) (lf 9150395800859894513704) (lf 90119) (lf 90119)) (node (lf 16241868980) (lf 9076707901557701165092) (lf 16241868980) (lf 16241868980)) (lf 14967070923) (lf 3211591)) (node (node (lf 43432789811215) (lf 7896107285733515526202) (lf 43432789811215) (lf 43432789811215)) (lf 4094009373) (lf 16711753897) (lf 878288798956634136)) (node (node (lf 1279055281669775372) (lf 1157533967026012198) (lf 1279055281669775372) (lf 1279055281669775372)) (lf 14027399367) (lf 1117027414004367540) (lf 7379454317788934766616)) (node (node (lf 1342104577746755594) (lf 7453223273088327909388) (lf 1342104577746755594) (lf 1342104577746755594)) (lf 1522266157712302098) (lf 1056881) (lf 9372080980121890029592))) (node (node (node (lf 1006706695) (lf 7822320299542938452008) (lf 1006706695) (lf 1006706695)) (node (lf 1499191) (lf 135251339690026) (lf 1499191) (lf 1499191)) (lf 16980353243) (lf 3359067)) (node (node (lf 82209907429036952849072140) (lf 9298140911126400680014) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 8523341879) (lf 138554573144268) (lf 1080981571400237142)) (node (node (lf 999903581619609742) (lf 13557309514) (lf 999903581619609742) (lf 999903581619609742)) (lf 14027432139) (lf 1117028513516011702) (lf 7379481339386699038744)) (node (node (lf 11611234445) (lf 7305649321597894688782) (lf 11611234445) (lf 11611234445)) (lf 48934106587159) (lf 3482023) (lf 7527055294175667142684))) (node (node (node (lf 40133852274697) (lf 7896107278036934131756) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416639145) (lf 137452510462026) (lf 12416639145) (lf 12416639145)) (lf 14967070927) (lf 3441009)) (node (node (lf 14295670941) (lf 1157559253780561928) (lf 14295670941) (lf 14295670941)) (lf 96718788214909369626001440) (lf 1144046262788145326) (lf 7895990169053459496976)) (node (node (lf 95119098552453) (lf 1157562556476244038) (lf 95119098552453) (lf 95119098552453)) (lf 131405666967751) (lf 69827243499579) (lf 7600878297068635340824)) (node (node (lf 131403519221927) (lf 11006148630) (lf 131403519221927) (lf 131403519221927)) (lf 1108007568553951430) (lf 3440925) (lf 7822176178857304195102))) (node (node (node (lf 5033517067) (lf 8043681235024925491252) (lf 5033517067) (lf 5033517067)) (node (lf 12819325099) (lf 9076870049835984470086) (lf 12819325099) (lf 12819325099)) (lf 2105565) (lf 3277179)) (node (node (lf 84023517546408279781031942) (lf 10805690382) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 9445588753034933305504) (lf 16846348531) (lf 6715326495137909162008)) (node (node (lf 92919941079177) (lf 90169080578056) (lf 92919941079177) (lf 92919941079177)) (lf 8781650092016033906830) (lf 2089087) (lf 9298059816646293913624)) (node (node (lf 1450033) (lf 91270471270436) (lf 1450033) (lf 1450033)) (lf 14564270233) (lf 3260715) (lf 9371873817837565493278)))) (node (node (node (node (lf 1597573) (lf 7822239234749645635624) (lf 1597573) (lf 1597573)) (node (lf 11363716799950966136868) (lf 108862791794726) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 16846119115) (lf 3342663)) (node (node (lf 81605370723245044522893318) (lf 8043708259921224646714) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 12685107357) (lf 16644636840) (lf 878301993096364056)) (node (node (lf 1286285) (lf 1157562554328760358) (lf 1286285) (lf 1286285)) (lf 972891882211819656) (lf 69827109511255) (lf 8043537104443686584344)) (node (node (lf 128655344107691) (lf 7453232280287582666764) (lf 128655344107691) (lf 128655344107691)) (lf 1089990970819895490) (lf 2105585) (lf 6346436651858344083484))) (node (node (node (lf 1543626759) (lf 9298059825442386935848) (lf 1543626759) (lf 1543626759)) (node (lf 16577405111) (lf 9224263843047671382058) (lf 16577405111) (lf 16577405111)) (lf 16980353229) (lf 3440993)) (node (node (lf 97316511015049) (lf 9372026969911710318676) (lf 97316511015049) (lf 97316511015049)) (lf 12819325103) (lf 138554572898476) (lf 1144052856904466556)) (node (node (lf 270353) (lf 17248927854) (lf 270353) (lf 270353)) (lf 14832738445) (lf 113643749955258445950812216) (lf 7895990173451506008088)) (node (node (lf 11611185293) (lf 91268994875406) (lf 11611185293) (lf 11611185293)) (lf 65426781003799) (lf 3244303) (lf 7379535384781250838556))) (node (node (node (lf 110512261111941) (lf 7600959373956556062766) (lf 110512261111941) (lf 110512261111941)) (node (lf 12416622745) (lf 137453047332946) (lf 12416622745) (lf 12416622745)) (lf 17114587351) (lf 3211639)) (node (node (lf 116560313417880) (lf 10805673996) (lf 116560313417880) (lf 116560313417880)) (lf 1564833) (lf 13577380161132323012656) (lf 9372026932528314974224)) (node (node (lf 98967590576260) (lf 1157562556744679498) (lf 98967590576260) (lf 98967590576260)) (lf 113813078204559) (lf 139105067032763) (lf 9150404799263056248856)) (node (node (lf 131403384971431) (lf 909820588183601174) (lf 131403384971431) (lf 131403384971431)) (lf 8120901719) (lf 3408159) (lf 7379472335485979164702))) (node (node (node (lf 42334217707533) (lf 7822320307239519846454) (lf 42334217707533) (lf 42334217707533)) (lf 1532075) (lf 1777825) (lf 3416479)) (node (node (lf 12416393353) (lf 1157559254183215118) (lf 12416393353) (lf 12416393353)) (lf 1630279) (lf 2056435) (lf 7822131139562495524888)) (node (node (lf 101716168335497) (lf 7305676339897124077576) (lf 101716168335497) (lf 101716168335497)) (lf 14027448525) (lf 115457138711701987074490430) (lf 7896134288639582126104)) (node (node (lf 11879702673) (lf 9076563786369625047076) (lf 11879702673) (lf 11879702673)) (lf 67626206978131) (lf 3440941) (lf 7600833269868454576168)))) (node (node (node (node (lf 2483101701) (lf 9371765736944066543656) (lf 2483101701) (lf 2483101701)) (node (lf 1548469) (lf 134151559610406) (lf 1548469) (lf 1548469)) (lf 6241869853) (lf 3342667)) (node (node (lf 113260302041231) (lf 9298122885732774887482) (lf 113260302041231) (lf 113260302041231)) (lf 16980091061) (lf 1925291) (lf 1080971123422527516)) (node (node (lf 14832345229) (lf 17248370730) (lf 14832345229) (lf 14832345229)) (lf 1486237360290619402) (lf 1684415537923154006) (lf 9371702677753190219800)) (node (node (lf 24741897609229) (lf 115458116829196) (lf 24741897609229) (lf 24741897609229)) (lf 1531287651155116117) (lf 3252619) (lf 7379454319987958022172))) (node (node (node (lf 4764917767) (lf 8043744278822639026216) (lf 4764917767) (lf 4764917767)) (node (lf 1107989974287311014) (lf 130855172161606) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 6376087631) (lf 3211631)) (node (node (lf 7674638256168252833928) (lf 9372081014206750490710) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819292319) (lf 69826438094895) (lf 5829873768000938803216)) (node (node (lf 1319057) (lf 16778215457) (lf 1319057) (lf 1319057)) (lf 61028331806791) (lf 16712130745) (lf 9371729699350954491928)) (node (node (lf 25841409253391) (lf 111060204470286) (lf 25841409253391) (lf 25841409253391)) (lf 122609976631495) (lf 3227927) (lf 9372026939125384740892))) (node (node (node (lf 900803498022609028) (lf 9150485876150976970798) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 16711622809) (lf 135256305746036) (lf 16711622809) (lf 16711622809)) (lf 17114587295) (lf 3342711)) (node (node (lf 30238650343447) (lf 945844441829752844) (lf 30238650343447) (lf 30238650343447)) (lf 1548449) (lf 16175194289) (lf 6420169582758764707864)) (node (node (lf 1324087980348203014) (lf 1157562559160598638) (lf 1324087980348203014) (lf 1324087980348203014)) (lf 122609439662223) (lf 9298289549712696230074) (lf 7600896311467144855576)) (node (node (lf 131403384938639) (lf 15972810774) (lf 131403384938639) (lf 131403384938639)) (lf 14564384981) (lf 3211559) (lf 7379535385880762466334))) (node (node (node (lf 112711552868493) (lf 9371846809433940754486) (lf 112711552868493) (lf 112711552868493)) (lf 1548349) (lf 1990891) (lf 3359103)) (node (node (lf 14698143901) (lf 141303753916438) (lf 14698143901) (lf 14698143901)) (lf 118211393167559) (lf 68727597867061) (lf 9150296712871999160344)) (node (node (lf 101716168319113) (lf 130851011411976) (lf 101716168319113) (lf 101716168319113)) (lf 14027432137) (lf 9445881521099734106334) (lf 9371873814539030609944)) (node (node (lf 16174686381) (lf 115459727441956) (lf 16174686381) (lf 16174686381)) (lf 67626341195851) (lf 3359035) (lf 7600842277067709333544)))) (node (node (node (node (lf 11074084997) (lf 7896044225443127574568) (lf 11074084997) (lf 11074084997)) (node (lf 2007221) (lf 111062083518506) (lf 2007221) (lf 2007221)) (lf 8389369933) (lf 3293523)) (node (node (lf 1187857) (lf 9372026963314640552008) (lf 1187857) (lf 1187857)) (lf 1564735) (lf 16846250187) (lf 1144021519950659638)) (node (node (lf 10551960982613844549654) (lf 1157555957527330858) (lf 10551960982613844549654) (lf 10551960982613844549654)) (lf 1053962173263995074) (lf 136905775308983) (lf 7895981166252251250712)) (node (node (lf 11879686315) (lf 137448349712396) (lf 11879686315) (lf 11879686315)) (lf 16443416787) (lf 3326211) (lf 9297915703657241051164))) (node (node (node (lf 22541129293829) (lf 9372080988917983051816) (lf 22541129293829) (lf 22541129293829)) (node (lf 8120639541) (lf 115462277578826) (lf 8120639541) (lf 8120639541)) (lf 6376054815) (lf 3309935)) (node (node (lf 14295441541) (lf 9372081032898448162936) (lf 14295441541) (lf 14295441541)) (lf 17114325151) (lf 140203773255855) (lf 7526983229984559317008)) (node (node (lf 3020201989) (lf 1157536168196784198) (lf 3020201989) (lf 3020201989)) (lf 61028197556239) (lf 2056315) (lf 7896017195049270280216)) (node (node (lf 61026049777679) (lf 135249460641806) (lf 61026049777679) (lf 61026049777679)) (lf 999917878962176198) (lf 3424537) (lf 6715371534432717832222))) (node (node (node (lf 2885787659) (lf 7379517383576880857140) (lf 2885787659) (lf 2885787659)) (node (lf 1548475) (lf 9002920943954426413126) (lf 1548475) (lf 1548475)) (lf 1827025) (lf 3506553)) (node (node (lf 47830836371475) (lf 1157515273717448718) (lf 47830836371475) (lf 47830836371475)) (lf 2105529) (lf 16577896691) (lf 6198817661073102192664)) (node (node (lf 12215238823) (lf 738665108095549448) (lf 12215238823) (lf 12215238823)) (lf 8191291231262545068174) (lf 14020102025498824769596) (lf 7896107267041817853976)) (node (node (lf 8781442908838841073806) (lf 1071965570347876374) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 14564368585) (lf 3326247) (lf 8043681222930297585694))) (node (node (node (lf 918828891648401540) (lf 9372026953419035902006) (lf 918828891648401540) (lf 918828891648401540)) (lf 8389107771) (lf 958501) (lf 3506559)) (node (node (lf 14631026844) (lf 17248321572) (lf 14631026844) (lf 14631026844)) (lf 117661570228418) (lf 139104933028021) (lf 6420223625954293252120)) (node (node (lf 6789194545579406164104) (lf 78074720927756) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 14027399313) (lf 2105473) (lf 9371909843336049639448)) (node (node (lf 16308953269) (lf 7453376408669798318116) (lf 16308953269) (lf 16308953269)) (lf 14832853203) (lf 3375425) (lf 7600869298665473605672))))))
set_option maxRecDepth 524288 in
private def p18619 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1da43aa87430b0209f408385c30b8a16ac2d185f70c020b1c11e876504b614fc2a385430ec21d9c27f84270ac91e163c283df002603323c2c37108ea004c081842301991b5e09786dd0eb62c0457386d70b0209f408385c50b461804163823d090e1e063b980890e65083610687688d130ba400845c98026032a2b7c1830262010401e803f014a04bc04180170026049c22d84610896114422a84570ade03d42e486890e2e1c3c38685810336031c3854689852a0b9c0f6875b0d12121c0ff85230e3b05b411b468983da2b9c58082950dba121c581867b8412282427284ef0a8e150c2b287808c4b1a240084605846e17c627582068b93081c2e3c47b002115be0418131024e115c228844b08c2116c2198183007a00fc052812f002a0b0c2b786d30e2e1c3c3868581082e066c084870b0b8617142d585a30c4e18b422c83a7079e0ff4389853f0a8e150428087050e2a0a2c2b2456f8026005c00a80a3007a060c161809f010604c4093846115d601ec22a812f0b8e07b436b856f050e2b1c08345c7802a005c1738223130915be38c80890e3913f62c085850f090b0e009818301950b0627e8564841b16043a1873b05421d520c1c131008200fc05180a5025e020c00a80170076004c0c1823905960b4c16d82df049e094c1248257024e10cc22d844b08a2115422b82c1041a03d405e82c30ade0a8440988110336203a2b7c81f1042066c40e42c3900a20040cd8802841b00fc160820d02050b062c085851079083601f80a3014a04bc0418015002e0b0c160820d020e1e843cd87930f2a1e741e782a7045213dc58584f30f3e12c42b2827503c1083600b85c50b8e168c2d286010bea0b1c1068809054e1fea160c2c10b921e843cd87930f2a1e7428883cf05021e3c0c581e1096215bc33d85ed8a62169432d45c9850620144038803082e0f3c1c1c10908b21714337862c858704bc16183830a5f0a0c08385c70b4a17d410643838f3202243c842c38fe202243ff418382622b741e4845d08ca11b41f183e707d20f74093829f05620adc15d82bf030603dc05d82c3072a0e0c2c0858511410e0e2978415070621942f788708a5f219c2f78872872b226c431886f0b0a17ba161c88b0b0a22144438889033710541c14183853e060c40c882d10161e5c13e8585047a066630281068307034c14f819b0f4a1eac3da87b10f661ebc2898581047a0b0c0a287a304f6060c16381990c0219bc2f642c38a5227ea0cdc2cd0586041c2e285c70b92168c2d285a70c5a18942f8852f028a210c20e83950336211c4248585074d210e422888510a2060c0cc452f82be05fa161c2cd05920b0c13e8289050e2214443888b111a210c20e83b1028a13cc0bf8afb0ac910d62098429085a1bcc3778383886a0e0a150c2a10bdd08a62c2820f0be6168c3008659058e08a42974485890a130a1c1c3cb070611641ca86238c5a19bc31146338b5218cc22c4b11855e1ba414f82b5057a1b9c37d8b0f8b0217ba586c45d06bd2c2e11d851515970b1c56585ff8bfe2c2633c86768b6b198c2da4b078afe16242c5858d0df61be437b82a9050a08fc582c4f70f9d1d6e39380890eb52c0e28885150ef917be13c823b058e17bc1064b018e6e02243bb46dd8e4602243a346d78dae022436e47cf841e0b1c2f7c5f30cde18021d8c585072e188c2d1862d0cb211641d8852e837707cc0f687cf15ca0a0410785f30bea168c2d286010bde0b1c0dd819895ff14444fd48ff91fe23ec1734afd892612b257dc26b04622be6277820895ef121c37b4af5892612aa579c1f3052605140d94af1826a2b7423682e695df139c23e4aed849a032a575c29303e60b9a574c49308f92b9e3ab80890e491f063e082530dd118162e582c70b521812572c7d315be1b8a554c389155216d2571c3e315b92b8610d80ca95bf04d41f380f295bb04d407945ad8b5a198c30845d79552175a56dc6130c3519a6314866895b300544c84aab95560e2256bc4a308f92b56175899495a7023c2ec8ad18ca216ba1d4c2eb09460c821d3c3a9074e11622c9c6070b2618441894acf894209c40c84acd893211f217cc2e905f111062c084410add2b2e2c0856e8ccb186c3288664959313ac23e4a098402082427584ef04362822544ca8915192b1e2e485a70be2066a547ca8f0bc52b162ed85b98c7a16e2472c1b9037e2392306c6290c192b0e18b8a8903112b0603181b7031116862d085ea957f17a42cec00d0b3716742cd4abd8b42177a55dc5df05ea2ae62d0860e956f198c2d64ab58072163c2c6848909160c040b082f102a6183431485dc956700940084ab187122abe55582f4955b163c2c484c09557181c554c6630c31184e3288612954f24c4552c47f11fd2a8e277847c953b163c2c58a9c95430324008461f8c52187a54fc63d0c392a760d184a8953700e40aa4a9983720612330c031037e055a2eac6610ba92a5e2c7858b094e163c2c5847108ce12a454ac1a706612a4e00686130ca21652548c0ab01312a3e53a8152951b019c18a4a6f80ce29ba545ca87062d2a262f48a878c521852542c33b15070c5c17a8a7f0c212a062f4818894ff198c30345e58ca2179253ec03914f129ee1df852294f3055c53bc5e314eb198c2eb4a7386760bd2538c58f0b12073c2614a6f86760c5a536c03902ad) (ReplayFast.packedGroup 6 0x1df42c282a10eb20a3c15782e70b1214a43bf8511088109f6070874f058e09f42c487530a5212062878441821e237213ec13305ce0af415787530e82143c13e874d086b10a42ff42c7847e161413b829d058e1d4430084f70b4617cc10743e183da04cc34983830e8e08ec21a84870ee616141508757051e0b9c2c583e10ee910d615e82af0eee2c3c3ab44338d1a1cf41ca83fd8e7e038439c8383856a0e0a1cac371089a0bdc1df83c506ca13a425e847c853f021409780830ade1c8414f83c907b20f941ef872f0e661cb42c2823f09f6066c1d8873108321214394429f86e2021408e811b025e121c3998585047e06ec39780e1041a0e5414f858b0e6a0f861428b04853f04cc14f8474872b10a4216873103361cb214fc3cf047e161422384530e621cdc287827d0e4a0a1c0f9871905020b1c2f6860284fb08fc2c2829e8333004c01d8017002a0294051803d0082041c04f8109025e020c34386e5033206d40f68b1107061b9c57b809f0266041c01e80a3025e005c00280030002161411f82a104fa1ba4047828f0b5e0b9c2cb858b0b6e1be4071828509ee0f3c114438383da05640ed81e3046e0aa624e8ac884fb08fc2c2813305421ba414782e70b12162c2c786fb0df21bd41538511050a12cc1f08440833304bc2b78ae503320f7c068419982661b9458384870dee16141b881bb0de2066413e843508e909f611f85850866111c22986f30df6143c154827d050e1ba414fc2790a8e0ff2143c133051e0ab4173427d855208fc2c281f303f61b8437a8281096a2b2a0ddc3710ced06663728133160e121c37b8585047e0dc437883cf03321bbc27d83b10336104c2ff86f283331bdc37386f10a260dc4099842d08ea114c36b4109825e2b7456f80bb017a0f24232846b07d20f740cc8085023604240f68287050606ec13e823b047e21d2141c2b502b2181213ec1bb04fa0a0c2c2889d01c221d2143c28f055e2bc2141c5ef072a09e443a84fb0f9d09f643680e1110d06ee42f80e110c90426097810910a2214c425885709f608fc2c283b10336106442a884d0632043c198419995ba0f741f480bd01762b7c3ee87db0faa1f8427d8111047e16140dd819b15e21f7c14f80f90fae09e43e7409f820e010401e803f014604bc00a809f0472066413e87070f861e5c127825702361ff42e4882c84fb08e4126825304aa1cec37586d90cf61d920ccc09f05b60b2c11c8107007a00fc051812f0106005400b803b00260e0c29786df0da6021408d80870dfe1c24240819904fa0a0c14387050e021bf4122825103161c0c0f080e1097e1c341ec844d05ee171c1e244818b0a161c38984810e2114be11c812f07ce093c12b852f0236021c0c187ff106617243cc452f8f1214bc3de467b8236172614185850331107604480870dc50e0e04f8253049a172204fc107008200f401f80a5025e005401d809f0cf61c1c3e1879715ba04741e483e307d2209c416841d0b0a0e0a33dc09f020e00f401f803b00262b7c36f80870cf61c22387c2af05cd1c2e270847c8cf72b7c33d80cc8cef0bdc187418386e219da04fc041007a004c0c1809f0d231a4400845f78c0e0bca04fc09f0306041c020803d0076004c2fb45ff888e11d22fbc0cd01fa0abc33d856f8ade105a04fc5f7002a005c009809f0bfe26140ba8223119e234417346ed88c2118c17346dd88560cc233dc37107be19de344830e8bff01ec0f98145052623fa2fbc1830b910c26223837105a20b3c212831908ea0c241af456f8112021c572448586ee1a24223843986320d7a20bc6ed010a1caa1d3c0e10e8d083637380850e45060e0838041010600ec0098add08ba11ac1f38183074e083400843a782120abc07e418380762b741f1846d026a027c00980d315d601ec0c1420d85d20bac1af4183802a005c10d89848213042404480870fa504263ec8085109d041e020803d007e028c052812f0106005400b803b002604c40c1810704720b2c09384330896114422b810901ea083438b870f0e1a1c142c082a50a8e0e9c12582450e261c04287827907fb15ac1f0c5ff058d0e9e38b85810e1a066c38587030542031c380420d825e0934123820d00220b0622f845d05d20c3a084c08302620b2c093845708a2112c22d843305be0b4c0978aed0da61c5c387870d0b02105c0cd81090e16170c2e285ab0b46189c3168459074e0f3c1fe87130a7e15041608714820f060c01e803f00261894083856f057e0aec15b82b105a20b2414f81830262010401e80a3014a04bc0418017002617dc22a80f7090a1da43aa87270e861d842c08547022610e423a83e10eca144433d43e187c20f6c3ae819b0ebd10e621c858106e61d8c25a856d0cee16ac32184ce890b0dc4344835f06ca126c24245f7807a060c2b782bb056e0afc020875b020e005400985f68daf14a416145f796021b7424387810b8e144416145c78b8e1492161c10f1339041e2b782bf05760adc15882d1053e060c0988041007a00fc051812f002a0b0c38386d30e2e1c1438186ff0b0209f404481070e12170c2e2845506e216ac2d185f70c020b1c11e871304b60f942a3854308ea1c3c2138714858715bc15f82b705620b44164829f030604c4020803d014604bc00a82c30ece1b5c22a87848daf0afc15d82b705620a7c36b47678db2)) (q (ReplayFast.packedGroup 6 0x12a2184c58f0b1612a217fc6430cf2173216dc6630c9d09e616d858b0b1a163c13c850285b7163c2c582db08f2129a16dcaa104f90b1e0108010858b16342c58589117e144c45b42c38b1e1634238846d061e1222150c58f0b1a05cc245429581ea0252147c57f050b19642994283893a29c2028c47105ca0b8c02880b68503163c2c68169091509f62c7858d0b16141413cc477094d09062e2866f0b7908e62d38648841b162410686a1002108362c5858f095e008401282e305b2043604f81b28177163c2c6848880ef16242c688810b1611b42338461047201dc1e783d307aa21f443d87530746030428284df078101de11c858b0b121634440888308da119c03b84f309ea0e8c43d40778b121634440858f10fe162c441857f08e20b9417180770f5a04ac210828904ee157c1628241048619b433a88170ea6168c2d486450b961344086836b06da01a443b86cb00a602da03bc58f0b16083425384a90b121634440887f0afe09e429986590cb6197c2d185a50b5219b432385c101761d4c09680ed007601dc36580bd83d20db426840bb8b161624441857f017a02ec43d886108360a142af4279848608fc3a980bb10c109de14484210a66157c32c823d8cde19b203bc47105ca0b8c03b80b6847716342c7848a84731624106869f041f13c423e404f809e0042106c5890b1a22042c588830afe083409c8025047221840a784f7050a08fc252820f10f217d420f85a50ce2157a11cc21b041b083424a84970453163c2c5847108ce0b8c16c81b3066212ba106c0210b121a7c00841bb804206bc10d814e8337108414481998216172c2d486750abd05962778273041105264a3833b12ad04762c7858b0922129a084c389020f003430e863d0b31038613980fc814b177c55c82f281470fe41c3409f8b1e162c24b84a6808307cc0a2817e807f0ba417f403d808200f401f80a3014a005400b803b0026041c04f8109023a189408e812f0106052413b80870d220954123824d04720664070819b037609f43a5873f0efa0f4c27d822905021c7c0b2827903161d620b2c2550efa091c3a582db0596076c0f08165097e14a457f877e83770f6414740e1874a038413e87470e721d3c1e984fb0762161420c8309090a1d120ccc3df0332066c14786950021066e34980108333091c070868f00210526123811d083a083420b8149010a0384393872f07b206ea0a4c11d083a105c123820d04aa093416f812f0dd61b9437b858505421f040a486ef03320f64378819b01f21bca0ccc371037608ec378819b0de5052620e841706e2091c106825505be04cc21683df08ea06ec22986f10df614a428a82c2823b0b7c16d82d3047204bc12782530492095c0a4823d023a021c14187fd101620b42c282a1103202f441383d309f608a414081990fd90a0e12b824904a6093c16f823907ce02f4141837104760a540dd8803107220d441b858507a613ec20a829e852b038440987fb101e205420a83d309f60ec2141c2db05a608e441987ff101a20c42c283d309f60a84114881b050206643f7423d84ae0924129824f05b60b4c11c87bd0f7e1f342c282a1017a1f043e383d309f608a414087b90333062c087814d036505260a487c3010a1fd20a4c149025e0f9c05e8199010a1fcc07081bb0ff106661b8823b0f9a1f1c3e581bb0b0a066c3e441498292021404387f682931eec04487c48213027c0838041007a00fc0528015002e00ec00981090c4a04cc097808315ba2b7c05d80bd07921174235846d07d20f743e187fd104e20b44148085010e13ec2c2823f01c2066c3fa88250762202c415841b08320ad44178823053a0c64173836303d612fc0e3810f029208dc4c484e50a45042604f8107008200f405180a5002a005c01d801302121a44009803b002e005405280a3007a0104083809f021204cc0cc829504ee08f423683d907ca0a0c0f682e7057a0ad429482c70e961dfc58182c2858f0af415a852901c21d4c3a7850f05850a0e042868b002108f6043811d023604bc0418283047a15fc2c5858d018e0e0c14787730eea1db41e982c6870716342c482d1072a05641c1823708f6148a1cac58d0b1214a41ca874b0efe2c0c22043958b1a1624070875309021d3a13ec74901c21de211ec1ed052a04cc17382bd055e0ad424384fd072a0a3c3bb87570e8e1dcc288823d018e1db41e9827d0ee210a4222847506ee1dac20c84590bda18ba1cac295026607b417382bd055e0ad424384fd074e0dc411d80c706121d2c3be877f0eb21de43bd83d3160609f2184c0e10e92066c3a64283823a0214097856f03761cbc063872d07960a0c2bf858b0b1a1cd439982c789ea106c14fc4590c460e5a141c37104761cc40cd8585090e1cca13ec581082a151c22c856b161218aa13bc687002108ee09984348333004c01d8017002a0294051803d0082041c04f8109025e020c0cc811b023a021c14f81ed04fa0f2423683d907ca0f7c1ca83a704760a1c141423b83da04cc163874b0efa1de411d858509f60a84114875904ee1c3a163c1ed026603843a787490b0a08fc16384fb03360b9c1d8874d08320c243a243a78d261dbc1c183a6872b1a341fe427d83da10cc1f08371090e0a3c13e82b502b20e0c0f1823708f612fc291428f889a0bdc1ca82ed077d09f6099827d0e96) (ReplayFast.packedGroup 6 0xa0c2a2850b08da11841de84fd04de243c16280f3013d15162c4858f093a130c0ea8471098211841af82eb036a0ccc23e8ab509ca250c54e847f1201150e11383a5072d150656981568a6718a42d8453187660bd2297c4eb14f513f62c5858909de13f2294c5df062e17f430b45158b2a003227ac4f510b1144e31e86528a2318f433344bf897e255227bc94709ee2562285c511121912f628584bd12810e561ca81b7037e247a1cac3951205144648383ab1211143e17a8a7f0bc5142e19f8345127d13f6138855489f7241c11588f289ef0eac4a944cf84de064225fc9410756254225ec33d129512d617a84b9090e1822162c58b0b120b1414788990a82225a21cc43905e912ce21a8608890f194431c448595260c5a240c5690a990b162c58589058a2252220c00d0b3617721cbc039072d10e630484378ad210d63288639097510ce0cb818688430eb401b83fa883f183417a441d8a9a19941c44417806e0ecc1fd43fd8bd615342fe866a87f70bd41eac00d0c0e198c2c843d38cc617da1e4c56909750ec630884bb074f198c31b43979576055a162c8b10a8622ca147c5470a8a0112144c2851152150c45342858b16162444788930a822242121c22702ad09065448186847f1b14366808b0d7d083625c8313150e18fa0ccc4490af9047617681050722114409340f386de10e2076c377084a11d206dc587099d02fe012814c808f138c176839f071d011614285890b1611c417182e5033202dc368812f0b1a22fc23682df01e61e1c12183d5017e19742df80451146011c07640458b1a163c24585890b1611c40cc846d061e011406d86af156611c417182e5016e119c16f817f039a02641a78331013d02fe2c4858b08e20b8c1728199016e1b4405f857f0c8e02f206dc199050a16242c5820d05c6163c16c82d1095e06cc08e828101b5083623882e305ca02dc022858b0b1e119c16c82d106621254161834f01322ab40ee828107a5036e0ee838310b903660528154817707340c840458512011446f823f08fe23ba022c20d05ca11b416f80bb061603cc2c4858b08e20b8c172820d01760c2c05a86d1051211b423082df05a21e1c06c88c5008a20fc0bf83fd024e0f043f580db010a220c0ac885c81b3162c2c487870b12162c23882e305ca083405d830b016a1b4423082df05a2049c3f58085010e217445682f7116e090406c80db1186220c022823702b220fa144c58b0b121abc559424189d20902142c58b0b121abc064427988e211b418742778c9a18d42d942418b1a1624291423f833203dc106c58b0b121abc147419b9542140a0ccc5890b161abc163412b8256066a07bc0f704f211c42338331092a0c2206dc58b0b120b1406d88b681ef0ba417182d901ee042e55981b281ef0ba4238846704f200440858331094a0ba4236846101ee0ea4206803f0782043626f847c81ef118417282d1069e0c6409380fe81b7036c47b40eb85d211f205fc5890b1e03ac08683a7017e03dc46d40bf8b12163c05f87b70d5a0044085c58d0b16030c062850a81ef042c2c4858f08e20b8c17283a7016e1b3c0868467017e1edc356846d118e028447781990f06011c44f8331061e12541a7832101ee025a0ccc46d05be2b72086c5890b1e02fc3db858b117a163445d84f509ee0f22085c5890b1e0b8c1d3823f05b21ab40088025021902fe1d3858b0b12163c45e858d117611c417282e305be0b64168810b016e2bc43678783017e083403688c1008a20ec13c88db09ee21ac257809f15e502fe2c4858d0b1e22ec23883a7017e162c45e819909ea1b7445741998b1216342c788bb05c60b4416c82df02162bc43c1824307aa162c45e857f04ed042e2c4858f007606643c1858b117a1084144858d11760f5408541998b1616242c788bd05121084095857f0331042e095824301da090408540bf8b12163c05f80eb8d5a032600e8010817f163c2c480eb115e03242c688bb05c60b4416c82df017e2bc43c1824307aa0e5c45c840d0b1622f41448421025615fc2368461021617142d186590a6614c427b850d10d60f040ff83b081d716242c6858f11760b8c16882d905be2bc43c1824307aa162c45e857f09ea0a1407540c98b12163c35680110b12163c1cb88b9081a16342c5846d08ce0e8c0648504872f163c2c4839708c210dc45582d105ca10ec3f48127069e1ab414743d3836612a21cbc3110b1616242c788bd05121084095810b0b86172c2d585a90c4e19d41fd83810b1616242c788bd051210842c688bb0afe11b4233855f09e613d41d188ae851f004400e82c283330e5c0cc423f8b1e162c25740bf8b1e16242c588bd051202fc2d184210b8a04ac08540eb8b12163c336858b117a0a24210858d117615fc27a855e817f16242c7812b0b1a22ec2de80bf0f060f5412180ea817f16242c780bf10d60e5c10f88f4817f16f42c4858f0b1a22ec20b8783047e0f4c457858f0b121ab405f8010847f16242c7858d117608fc2c588bd09ee0a3a20bc23f02560f5407543fd8b1a162411a84eb0a490a162d1828487cf125c54e43e1892213021e7c49109850f2645780c710d50ec645a80db00ed0e9e010858f0b121ab400843978b1616242c788bd0b1a22ec27a84f7115e03044354395837a242a1c1c917125e06e4482436b8b1e16342c5850308ee))) (q (q (ReplayFast.packedGroup 6 0x42c140819b154a24c413e84a506d7139423e427d8b1e1634174858b09520dac23b8aa10a09066e020810b05022a9c2c5858f094e11dc2c682e9033609f2020c49700822a5a1cac067158509e603382788707163c2c483e08417089c1058204861309d428542d9892211f213cc5bb0625042e022858f0b120b8c16881dd03b612441ac84c08083189c24a804505c60b44085804107ce09e2020caa50081042e2c78589069a1302020c041126103de1fe818880831254175858f0b160b8c16c8309094e0cac07b8041021503de24a858b0b1e129c19580f684f30a040ee4229881e0c82022c045092a08a20a3c1bf0062054a022c04504f20ba40a3835d892e11f2172c497034e063216fc01b002108a602280eb04f1051e13c82e900220b1c2c7858b08e2119c1988229028e12ba11dc2390179068e54585e880a3019c18940458476163c2c584770952129c2388467008a0cc40d78aa4808b09e4172815b0476011416f858f0b1611dc25484a708e211b423384610656014431281bd122e068c55242e5808a0b7c2c7858b08ee12a42538279079e11c4236846708c20e0c48281a7037e0cc4312834f0ade064211dc4e51261011611d858d0b12216c022846d08ce13942788931074613d211dc4ef127a0b7c2758569126901461a7809900a20bea0a3c14704750b7e1e7892e84f3189c17282df079e189c4a0804f12160e54476858d0b1e1224238846106ba2a4413c4395808212f41ca42df8c4e0b7c1724395872a2ad2172c58d0b1e122c244804108e211b4187817b04510b7e2c6858f091612243138471079e11841ae804104f205ec54882e511ca0b7c49142e5809e241216fc58d0b1e122c17182df02a22ad40bf8a9105c918b611c867c8c571254195831c8c53017c0c24627892a01042c7858d0b1611c423682e305b2122425484a709160c3c195817b03650f3e2c78589079d181627786048c4b239c47484748c4700ac01a89608c3b0c042464615813a025c0f780b68c0f00ac01a89628c0b086c103460385da0042112c2250299180614981eb05cd17fe46c88d705cd17f655f81848bf3144c2ed45f7806a05522dfc0b9075e08ac2df45f5875616aa2f9c37305f517be0b4815a8b47064c2d145ed843a08122ddc5bb0c2d17ae2d086408333155c2aa82b90331092e12583608bbf0e741c745d389da0e422e6c0ad00f505c60b8815a8b2b16541c445938676164c53945cb84e615ea2e4c5670a35171e0e385c582da056a2e1c5330bd1170608383848b7f00d407345bd845600d40ab45bb8b4206122dbc1bd030916ce08780fc8b6306dc01881568b5f29e40c245ab80720bca2d4c48d091209541ed836080b7007402d45a784b2089c104458189de1264075457f836e0612153c5190a2e1604153857f0abd1696013859c84cb099413682e681a30fa406845a384b2061a2cfc2b7024d166e01b82f28b33087c2be4597874a0ccc01f459595b62a322c8c1d702b5161619982fa8aff18cc33f457d89de09cc10343d387a612fa2bbc0330aed15ee08781028af3159c28b4577867a0bd22b6c51b0712159c1f5855885cb12c41724531806e14c22b5c24d15d515962c0856a8abf16042b640a7825e029a266c587099913462c384d08abb160c2af453d8b06157227ec6350ba500362fe800c89f717f42dd44f78cde17e222cc62d08b100362cf800c897f1644006411f8252047a090c129024102a609780a881e7111c07941998b12066205ec587017902de09b80b6816704dc05940b5826e02d218ec2eb0639049e0988126871b0bb41c642fd85d20bf217dc2e905f50e3e176838e87230bb41c8432185d60c8218fc2eb063d0d9e2c4857c86c3163429e42c38b1215ea150c5890af10a262c48576850b162c2b2428386b200fa107c0ab00fd062e1d583f90316001c00481e5862e077e56d838883170eac1fc818b00162ac20c5c3ab07f22a0a08ec36708be0d8204fc1df059a0792020c497008101de271847c8083083c02084a109f901060c5804f013e01044a38941128a15a44a282df05a208dc27d807681b300e406c404188c201042c684770b1211b453d858d0b1e122c141804109460472141c173058501060c5804082930db422c86310c96192405e40418082013e2c7858d08e211b424482a1061d0106020809f05a20b8c0f184ce808302ec0a482eb0b1e163416f82d104de063c11b84890916080402780408293047405dc26f017504762338461082211c404f835d08da0ef4142828309ee253c0a4826f0d460472141c46708c21044238809f06ba11b41de8289097e0cec1378282897f25341d58948850b119c230841108da0ef404f8957097e0a122b7c2eb064203ec04e420f85da083a2a2c033150514be2a686690c29142e24b81a7031d0b9625e833b11d50b16019834515610a3e2cc800c8513119c230853f08220a1613782c485070a14147858b0b120a2208ec2df05a2040c00882370187030c100409f8b1e16242388461093a130426181d506be027c14182e505a213a4206826f02390a0e04f818b8b1a162423684610a5d027e23885890b1e12742608461098607541af82eb06660a0c2c6854511c2241c019809f081a0c7c244830105e2182432885af061206d40c581050206046403c88cb00ba023a04fc5890b1e127426084c303aa) (ReplayFast.packedGroup 6 0x2ac03e40ed8bfe03b238bc34f0bfe196a263c02f0c6103b6263834f05f603b401f4545867a1512107c323041d1c560ea82e487ab00dc1ea859a8e2715c42ac42998532063a388c05d0b391c3e2f4857e896b06f41a284b48e1b2b142df4709875a2aac2cd42f387560bca382c0370e0917f601a85fc8e0f0eb401b82f48bfb06e42fe4705875a2abc0b3459b875a166a381c3ab05e91c0608780cc86cb0cac1b2862a87bb0f7456e46ff826604dc03d454f81720cbe1d680371561045e15a804081030084197811701010a162a782910509163e190836f0b1d049e15d81268dfb04d409980ca8cb307bc05a458d836206ac1734365888e157c03f837506c9059e05c8166885708d4102431d869a0c8432c831c881f108c215831e88170bd420783888017102c2c6800b06411bee1f586f68df30c2c17e467d84de081a2c3c2270a4d0ff619983fc81db03b4190438781962b8c0694107820e0e1a01ec027007905262c38148855b0ab433e467980ca19e2085c063021513ee01b84fa8c8b19140af40a783d2029a120c0670481191e24c8aee8b07191c0af40578036015a095c58302551bde27883908d9f126436742d180420b4225ec491097913d624884f48b1b127c2c646f58072054a2a8c26f02090c6e159855080ab0afc18d404580aa0112334c2b30cd11bce25181908de313c410446ef89e2081a376c2eb15ad1bae1f583a507211ba6269848a8dcf0d140df839681b7097418440a786da029c13b80da8dcb109c14246e383d6076a011c023035e052a0acc1ed056a05640ed45518aa21b8622482c28dbf137c16c46dd805e121236cc49109a6130a36bc4e907760e42369c4eb05b1036e0f480da89a308e426846d18ad2146a366c49506560c7a362c4e5043e081a348c17b0295120e29a8488879f14d424541df83be0c5213cc33f037a09e21afc443079d080e11a84eb040a13ac11a85710a4a094411a815d046a13ac2b8852509321a4413582030ca2120c0b6847d09820b9c37682eb05d211cc1af4691846a13ac104420384c21a4414b82028d5f0fac19046ad84be081a2bfc0630afd1a860de84b88b7712740ea8190807b019419f83170b76184401e8ab7011918e617e8371007d189e14d81eb0365042e085818886df0c7c1b783208ba7124c27085610aad16ee013833f090906861378025043608041038477099e063c0a681eb056a068431c44a584de18f218dc45705410c260e881c305cd0b76103824504110a36156814f051a0532005c36f09da129427685d30b760e3a003c469026604c423182dd0702001c208800b0d5a09d407e400b86121aba003c6c506360ccc16e800b000e0fac31388f086371b3436283190636131c36586a08d9b1b1418c86cd0d9704dc09986ca8d9b18dc36646cf8ae21302366c91900be234a362c62b026e04c404b86a18d420174031863711991a86464805f0c6e238a16ec63705b917fe09b8131069e025a16ec6c50d9a017c35082dd05ae0b84167840d0bfd1a8609b813306561a8403e46cd8d8a103448e46cb804201f2362c6370d5f244c03389268d5b1abc35645058a6a1412357c06700be2352356c8cd00c2246a350c021119d048622182ab02411a7e29a848e8d2b139410246938666025a348c4ef04c21552347c24902b91a36126824502b91a2e01181af029d1a1e10d80be8cfb097c173467b86160bea33cc033067a0fea33bc1f903da02621e3c1e906da036a1e1c3c708ba0f0a33ac2e905d60dc41af467188ee14860af815d040a082415781ed049a086417341ad87be0f5c17e41a9835a06a417344c7869e0c72262c03f098a131c24c8520870b126c1a9831c82cf0eb41c2404582ce007c2f7814d008a19be0ae82b5048a0102336c3d9078119a622485510541199e25182bd05660642332c4a30cc70ad415681908cbf114c32ec2b90541196e251831d0752196617d803f01db11140764177803e05dc0a6465387ae0f12328c1d702bd193e1fc83888c9b0dbc1b141e587f20792325c17302b503b61ec80ec8c930cfc18b463b8a2618ea03fc1a7004201fa323c4a30c8b06440ad818d055a0a36123828c8c870adc22881268b5b0cfc18b85ad011d0ac615881268c7b128c0c7428d83e60a341734639848e0b9a02ac137026a007c02a4637826204cc13780fc80ab059c02a4633826e04c43194635804a04cc09a8ae08c67073404a463180c60032317c131026603f2313c3ad15611896278838c8c0312a425582970b8710bc14244fb81ce0bd427d860e8b770f5c2c7c44d08d91636205831e8b1713bc103458989de08122b7c44102a9148622782b90a420a822b5c0210195157e0e782e48a2f0634157818e89eb134c25e82bd098112f626984c4894b1094215838e8943034c066824f15b911d626984aa80830104300426580820992076c04101d911c6020856a850f0104143446d808211d2173c04105cd119e0cf818c88c300cc178440f87d60ccc19043fd87d60ea21f3c33305e10f3e155855e80af02ac02b4383894209d40c742e3876608ac06c420f8036083a168c10f01010a06031808c84fb008408780d2833704640da809c801300240ab410b8b86023a022c01f0089013e2b48516808b059c0a54041808201140da82e305a2042c02781dd07060ccc0278923156a2412085c04105d2)) (q (ReplayFast.packedGroup 6 0xbb42768ae8863b2aec37a4319801e11f210ec28b01c1001e003821c8613001c29042e7800e1c7a0f8c00703e10b8600383d6822f001c08b42d7800e1daa0a5c00702950b3e00383488017001c00542c3800e0c72156c0070b19036e00380da8343001c0d0428d800e0ab20d4c0070351099600383088487001c14641df800e19c20eec0070cb504de00385828083001c0204135800e0992099c00708e104c6003846c81c3001c17340d587f2077a066c5bf033616f2045c16509de09cc11385c90ab10226092861480d70fe418a40078ab6001c467806b0656001c467802100d6033400386ff119d001e003892b00d611cc23480690d6e0cc2003c08b08d211cc035808900d20cc447880b9026204cc00980ff000e0c6406a88e7005e04241d283ad007e248206ac01308d211cc035808900d20cc447880b9026e04c42ff809712420ccc21040cd8f2a1e42044c089119e0e043cd879100421bfa045c38108de04cc23481350dfa033410f83a28113233c195806b80d604c409980e0810f090c1044085875a0fea038c01f0d2101ae0358637122501be1d6810880d701ac36588ce80d718bc09b813100de249c03588e70f260fac04b86bb012901ae03789270586017c49c88f1005e01ac27584f1126624ac05c83f900db0ebc084406b830201bc3ce8791058618bc035806d032e18d2036c137026204cc3e8878b00da1af2035c07100d606f416c892c80e323c4017805f026e04cc09a808b010e1afc35a80d500e21aca037c8f10c5e01bc473802f01120bac161805f0d7e06d40de8085125a0ccc1a681dd12410b0e00c863483bb23c4263860f0a621b4c499406f80be01ba044c8f101721adc495406f91e217fc49080370302118c09b813105c20b3c04b809506660d4c0da82c303ba06242f18a7f0a620bd449983a50a5501ae478802f00be04cc09a81890d7e042c2f180d5156e0a04044806f00d5022609981350daa01b438d408580d202140c082d705c20222038c0710d611afe2ce8a808d770ccc0da839480d701ac36d46b591e204dc09881350d7e035435a462f84b218ba2adc13102661aea282c55b0a091e7e0cb81848d6f04c4099840d01fd18d631a88fa814b29b401c80a4847f0bac24d8ac8811318d40d94085826e04c409986b7047e0214420806b0f4d021604280890fc51e3611382590de11b0e3cf8ac08d83058c0a946bb87d603fa35cc30101b11ade09b81310d761b0c35b80710d7a022c36046b7826e04c409986b901161ada361c131026601bc043806d0f151aee35d806d0f191aee09b81330d8601c435d479d88c604c4099846905da1e723d2c33f037a0f223d1c4e905b1090619182408f4315fc3cfca770b611e3609881330f5202143c647918c6a1e423cec41101fd068e0d181848f231e4417082d70d9606ca3c8c193064604c409980ff01fa0fac12c87908f37118c098813308d203fc07e827508211e661a282f48f2f0bac064479588e611a454a4793826204cc07f47919226090449345ed89ca17b23c7c3e504951e2622486f68f0f08d40aec15d03da057a3c2c16b038a056a215c4eb08551db60fc80b6885f0cc421784a884c309842c5471189a612320fac1f503650876272821d0ed9163e018871087370e6c2c743dd84920f72290c4e50a410e0e0dc8152822f09141c18117159d1c96117821304090a1e23d8205040e091c1434445873e163c271838d0e4a111406883c48f07139410347818946099c0e58190881f13c41c743d7881e0f5a0c6c4a3031914ae27582350a551dfe308877d874e0f223bdc2390bf51de655480e685330a6407e477587860f041ec82fa8ee703f415b82088ee313c4102476f84ce09c4150476d851a081a2c7c4e3071d07c615a81f105cd0f5e1eb858e8ed7108c1eb844508d91da6579848c81a30344283454987f215222f9c3070be612223b3ca23037e282a3b2c1b5099d05ee0bd86868cdf01744c145458c1e188420544b580ca15120a4c033096904be0978148893f0bac337400b893e002a3b1c4e90855016600d80ab00b109360fd824d02fd1d861a9875f83aa12f23aec08f07d6096408c81048eb70fac08245538ac2154a3acc30b091d191633d86f9061605cc226848f07b60f02319c49501d907360e68633092e19123abc17302b91d560da8753866612f23a8c2e901911d3e17580108e9b0d3c01f47338e6618723a5c56115f91d2626984888e8f1584254461d807229fc53a82f10c3a1bd2284c4e10a1108a624f82288e8b125c24a8a2a865f0fe419d832e8e870fac36643fd87fa0e22086c49b0219141626f85048e831254086473f89be14d4281436586ca1b32376c4eb0dd9051e2ee81468e7b1584253473b892e0694131818e8e7317e43684737889e0a2207bc56901ed18760b0861c8e6b0afc1b34733899612e2262c4d309891c3e2b0870f0ba514262b085088e630fac2e940b5816a05d4011472f884e129a396c1bd03111cae03383168e53113c16145b98b720a3a1abc06306ad16e62dc80e68e4f144c368472589be14d428345238a6a148a391c4ef159919be24f8aa28bdf0d3c33d414b8bde05a40a6866f02951c8611581548e3f1a34020470f8aa60acc1b344c586b2075c2628650863b126c18e435780621c3a107c193041d0d261ab834908d91c3e2ce870e8e33) (q (ReplayFast.packedGroup 6 0xcc381465b832e15fa32cc0670311189e19983c8853712ac253829b0dc902de27881ac80eb0f7c1ec862480ab19a402a404b83f20dec03a804b016d173e11387568137046404d44f7837216aa21dc4d90b510a8e27182d884ef124423a84bd09a613d40ea81a904ed09ee0188065036e14842d886c30a8209ec2ee82a3150e1cac21d811f09ee173a2fcc3ad096917de55e85a10ab1174e22485828b6f29d4213432986520c9c09845ab845616ac2de45ad8456109c2d5c5f90a3516262c48019002a259a2c4c985002e256a145c1b914fa07fa0e8c3ab0aed070e50d83f9142501060e181d100820a2c0c7416b8aae05aa233c02f0ae9097612e846701c115d6032859c8acb29dc0c345599582169c2d841e5817207922abc2170d59143e01983450a1e118229ec33d031514e61d585448a470e9432c451780361d3a0aec15d04090efe1ec83be88eb124423a450986560e1227ec16b02b5090603d807d032609021cac33f037a0e52130c2610b12095611680e0820b13bc1048557040e0a5c12280e080ab015407e81050852095218fc36f09fa0c7a1f3c30107cd140e074805689fb0ca409844f3892a2b22129c2530d1d138653a858489bb005c4b044cd85b62a7c2b64239899a08e44d744cd8ece06dc0de8a1488db14d41c6852705721b820aec15d04110df626b848a81cb00d40728ac502ad0c3e29a83cf091e0df418742bb859a0aea1d0c05f08d903461d080d088d701942d643b1867e0ec20b7c06502dd117e01a84fc8113117c04443d581720f5222dc0b90e11115e012865a889f13bc2ac444d80c21e7a086c2eb021910c61348772884f00d43904413888615921f4c0210c4d0e3626f852286f3018c2db436780ce06121afc35905f50cc6274838c850b109c142432d88ae1cd218ec527089e149216bc06709090afe0e08466857b11ac16b404994fe00b42d58a750b6a039402485f68567027c0f7851703c50486090835e84eb113422784c0847308e44dd426d88fe271211cc1b91361089623f8a2c843b11fc52f41a380ce068a0fbc039063907d60cb86b083cf13742464145872601e209ac3eb150904ae23f8a5080f31384249847d05d20bac284821d052613842b0850304a2124c279853f026a129c0fb826d04ea2b3c0a2822500f21cfc29c848d055a0384187833103ea079c01d841308b610c41b384b1097a19d404182b30a7a04ac339869704721332159c6ab01521a120a2c2930266051403c4275857a010203cc2cd05660afc0d9807901f909b617584930ac213842aa855304da1094156833083ef158424984e10a061424128821d052604d4253832d06ee07dc2aa82750ed107de24984a706ee0cb40fb8133091907de15e8acf0ed104d6249856109c207dc09a80e10aae15542ba840109b20fa210ec74b09261584254837909c2140c10e873f09a614e4387842502610876249856109521384281850904a2136c20485530ba615d410e44038ec608d420145ff84de133c2ff818e8d7b0074301465d842a0864070412d843e1e0c2d7812d008d01b605c806c8a3b147432e46bb88c206f435bc77d0bc51ad62698161079d1ace13782008d6300e4348457f836e15fc0188a8e8d2b00b400a859c8d230e0c53b81fe8d1b0bb43d145a587562ac22aec0170b49106e20d855c856f0adc0704565855615921edc3d907b511ae22f846b077d15ae302821b048616220fdc5350906123c0fd817e8aa713842498552865f02e419744558ee2100e0ae86f086ff100c24a82e086eb149c29282b30e5105760ae815f0d1a0a2a1aac21704c10d1e087856a825b0e2c07c80ce824f0dc41bf809681271154049812682530d541a3409186ea0242071c0b9025a04a401b83ad097e16d4071467f843e1a5232dc21b09d6196c10d85f08ce3087c3c1820504b2089c361465b8486081232cc3eb09691926109877085770a2c15d80fc8c73088c070463785d22aca1d8c3b108d118d62358b0c88d3019432441fd89de07f2223c21308d110ae2758725085608d43c382090516057a1c6c3bb035b0e441c6803f0c72111c21181ad026113de27b825a88cf125c2334585817212fa164c61b0c26161418b41db85920b540ed446180c61cb2138c33d08c107f6138820703fa0822048c0910cb107fe0dc862883fb0914379863d0cca01020ccc1fd03fe0662112c02504490ac607f82b1020518be08c80fe8bbf0ffc2ef4627821e01ea170c6f705c2103a210c0b908411856104820108ee04cc0c745ff840e0b74020411789de059408b867c8bdb07ec2e4c24701c1130e2b88499098515661358559057208222dfc33f00ca1b721e3c2bd054109de253862709550956224841081530f1c13b80a8800f001c2f641ed891a12240f6825501c116be271839f07190fa629c813084af095c1f48adc81530db405443b989d20ee41c8428b85160abc070458d856a0b9a2c1c4d307c1156e19d81b90729148603385ae89fb08ac1d980e489db0dd43b642c587560b12273c3e506e204c2239c125012d048633f84fd024111c61d689da88df0c1c09843db87b61d221a3c347026111b60cb8019157e18a2054c1e9015111a613786f300821292231c06700be263a1ebc44b08a21bda14cc26f0411098e131829882df0cfc3bf831682d705ac0b780e0869b139c24c87128693) (ReplayFast.packedGroup 6 0x17cc1258219891a1a1410c86ac822b0d8c09885c707fe0a3407081150201104e2348461067e06f43ae44098262044e1ff81130561100623f8a1687370ffc1cd43778bd61132152c2a501c10b3e11386b882430ebc2d681210e1904ee25f859d14ea04ea0cdc3010a05000608b8349000101e61db82ce80af0ccc0fb400180f2005c0cd80790032000402b857d043e1e4a03cc07906ee0e5e2be821f0f550dde24f819b06ee0e5c0b1802b0afa059410f822708fe2a6c5128a7500ce16144ec43978afa087c23f872914710dde2be821f0f5d066e2be821f0f29039e2188085855a1734070407d867606e41cb407b87d6154a03cc0010afa104c220821f00ae1e4c2be821f0f5601842be821f08fe276405c803902ca089c139857d0b3a12fc03c85dd0b6a0eb40428a6d01ce0ccc0cd407980f2276202bc01d0afa13bc2e5810f00ae02ac2008409086201ec03e813102660dda220c57d043e1d442ae437786ee0162209c57d04e6059424f847f00f2290a043c441010d0d360b086fe85731a244b842a58392135c261427b875611c2136c3330c360c8c2f2821c844b0ccc191821d897a1cb423a420d803225fa0f6c3eb0c5d03ce08c875a800303cc000801904e605940f6897e8003127c079821d041a059411381b7000204fc290421d84e6059408b81ed0ef9083600c8001022e287c0db8165044e09cc29f87b514da17742ec85330bca121c1528a410e462b540f6c5cb0b6610242cf41db89261d2c3a38323099608320c2c4e10b79014619e806509a606dc30e85e30c22061436a8050820b132c35040f3893e09cc0b2857d022e13bc0a881db043a07b408b857d02ca09cc03c80f3044a0414136422588fe26ca0f6c1170afa05941398079043a03cc39487b083b70b642698079057208cc1a684c30d9e10240ed867503d903ce29f84ef02ca089c079827b069209cc2be811700f208943d1427b867a019401881b701e209ec1cb854101be1b72112c33d00ca00c40b282270a7e021413d81170afa059413980790f3d03ce24f81170afa0594139834902a21ca411284d300f20ae4119834d0d9e130c37180f308e90ae639481590ae501e624984ef00f2158415c8554844b1ca42498151013e0474247823315de01e411281b708261a6a247c493044e13bc29f81990ac21dcc11280f10dba02e413d8413867e1dfa10ec349093e08744db415982b21b2a10ec21d093e104c51f42a5868a11841bc86a1050212ec1528195017a1dec12d4413893e0594113811704e6104c3918a1f0b6217742ed860d0a2613242478571069a1b642c1840909a6056433a848c89930ad4260c2b90db1123e24c8a45044e05441d586690bea146c28c83330602159c29684c10992123c0ed85ec882714fc11384130d8a1eca209c039068a06fc33086e70bba17641d683ab0a66121c4e780630d420a042a084bb017a18b4209421d893e09cc362872904391c3638684268a47011c29185ae8f6f11fc4ec45d785b2275a2a1c5d7084d149629a838d0a8614923b6c76d01e11ed63948a328c6b0c04138457389de0b6436c84bd0ae618d433a82510e911ece23f8a6a8f6311fc4e1440b85d2124c20547af88fe290a394c2e90e5115e62898578883f00c420f4085817202123d6c0130e9d13ee1d684fa883f0d1420f80f08e1701744d845598ea21622205c47f0e1626f2186c61f0c1a0eac20540878372021c35f40f18bba17a42ac4057861a03c402b467384560ecc339426b89de08cc13582088f5711fc52547a988fe295a3d3c3330ce51e8e23f8a308f3f11fc512479d805600c44ae479b806a00c44d1479588fe25e23c9c47f13351e4623f89bc8f1f00843a7478b8032264a3c3c03513a11e0e01a806c827717a41c1813b15311dfe23f8a648abb11fc51c414782c615740a3477d803226423b9c47f14c51db6543872a8ed70fac12c83948ed306fc1e44135808e04d42d747678056058c38e43618c4a04d4207425186c2092c1288204826b0e9409a475f89a612a23acc3af0c9d1d06014806c8e7f0fe424245c5838a17122cbc5970909131e05c84c68e6b02e41fc85be8e6700bc036472d832606d41b3472989de2ba2393c333060215e236bc1730eb114be297872a859f04c418382ce80df00dc03744e989d21b5a390c2fd0aed0dd627583750411021e12c80868daf0eec23686d68e3f0084344444f83720cec38f410580ce124c0dc833b0e3e178c30886591532014418b825903260c8c1f58af5089e136c082471f874e1cca38ec1970d211c6e19d818a8e27089c29044f78ad213da164c6f906160e94164864e8cbf12f432f86d88e1f13941ae470989ca0b62381c3590ebd1bf60c982590c02080221bc33b086e176217ec3eb0df90b3e16782fc80f3124c03c82150cba140426d874709160ab457946ff8602016236ac3230da91bf61d286f68dc3058438846dd806215d236dc7270c151b560c984748d971c443c786e88d8719743c14267802a003212ec0db04ce0972355c2d3070d1a5e01280068487009410d82428d0f08c412a4445843e007422242cf859e0bea0b4c1690d0d090e3b882430ddd12ce539833b09651a3e17587408af31d242c1852d0af10b5e033801305ae165e2cb81088d0b1c7407042cf876a0b3a0e1c1c314210a2e0cb828a8ce700e455d8a9a8cd3))))) (q (q (q (ReplayFast.packedGroup 6 0x264025815a82af1ce40ab41c180ce155209bc3af0b7203cc0364093826e128c3c084a503ba070417380930d66098c12a4365875e13da1a7c03f01121dd217dc4e501d502de1cd84e508dd01ce36884e5016d013621582e900221d341a782fb09120f6402683c1080e0494044807301fd0d861b2858886bb002c05d82fd89e20bb41ae42bd8cf21bac2424285892e0a12159c6c507350886272822083fb13941cd41ed8e7603820f3c4a3034e0cac17282b300fd05b65368525086a1762085c6db14e502ee4fc800b13ee02ec4fa89c7065e045c4fe40bb93ee002c17584a303fa27f44e3803702da02ec4d283451592042a0b6c00b0946279c0b686ed13f505b605c803704560c3432a85528177128c05d410b8eca16a207dc4e50431031619d873e809f17dc3b6860f0e41002e4fc89e9009e0d24062800b009e03ec08589e709e2114417e841e821715840338361073e0a5a07dc56100ce042c07d413195a2167a085c1bd00ce0d8419d89c713fa0f144fd8763046a1bc412c83950216031c0f640fb8ac20d844d080fb0ec608d41ba8501052d03ee1b082ef0622047419d812909d226ac1d988a50716011c14b40c58016013c35e83490a3203144fe89e7037211441f586f7089e0e942f184b30a8e1962062c51900ce0d8427882ed05de100c1ce83990c06155c55082bd018a1dc42028431045a04c407080fb02da079a1e2c037076610e21c7c40f0ca61bda1bfc40d071e0dfc1c842bd871e0e4406283990579040624a81008017013c4fa89c700160f144fe89e70a3e11c44fd43c585de100c206840f0dee0dfe1bf83990789013e4fc89f7009e27a44e3803701720eb43cb89f5065e29cc4fe860b0c1e13bc54f8513157a09cc0b282270a82279c21589fb092615b22bdc1190d250fee019834507f5013e4fc89e9009e1464033833b13ee271c1d684210e0e2a142c985890c120fac19185e505a2168c2bd455b8bd2185c55b841289f30fe42ad404f93ea013c4fb84f38172271a238c4eb08df0bac237404f809e27da182c21f07350c0e24a836a809f127c17589c7075a013c4f3847109e627ea027c9fd138e14643a7842b13f6008400983ad12ce23e447e898500be1a541ea842100de170432a830506060d0420a804f09f20a7a2d8c2590d8916ae27282968b5316a421c89fa8b5327dc1d589fa88a30cec395861114ea156c3c68540857b0af41e2845101fd167e2f28613082501f61d9822b00f915ce1a281bd0871158601980371341155602f89868aa70eac36844358ace10d22a0c1b914d914ee05c85fc8a3f0ecc27b451b80720d140df84388a3300b401b895e8a070d143b444ff868a19a227ec3450d4112b6137850a850b142c19586cd034e0a142564127845e049a274c9ad0ad226aa270c4f1043e04b40688adc89930b1c4bf44c3837a009c1d0448f858e2672217c4d3085e11d2209c067082506b624781ac85930fe416444af87f2165a247c6f90eae147c36b448980f200fc04b81250ee910a621284290e3106b603c8644816f089c0ae4079816e13c40d685df00f111f603380611315118e2318a0c842b019c0308990824f085410240fb9542049c07d86ee88e327e44fe84f7138d0f1e50f82c314450ede030879305f10ed6009801085f3261403089f485c312f41e385828513170c254425384a62b7205bc637016e13c4075c49501d504a639b87890511040620682e0816f13c417482d9020227d405b83490202291427487ae816f02dc0808349136e040452089d31422291c01781bf045615a40ab85ab0bb20e94243862705f102de278815d016e0edc1da8403020204a43d7446f892a11f2234c995003227d2230c9e70032263222ac9fd002e25f2226cad912d911064b48015131910ee4b6801713d1083610689a4885b257400b89a486f725ec00a899c816b0b441f4837b0169088624b8218817f088405f40fd89e2101407e440982a20ffe362867f025a09a4124823687bf0ba41ae43bb8042180a1cdc7b7138d0a5e3c889a4833308b4118826101c20a5c0cc437383e6056a1b1c0e1038e13f2198c06500ce26c218fc1bd08d50c1e24e8218849718e40a7416f849627f2089c113037a0e9437d816e803f0ba400f8010859713943384185806a0612123c2470d0901be05c806e85770b2c15d42f78efa27a2166c495063d098657d826085470bb4151407785da01da15ec38b0579095e275872480f30ed403c42518802279a125c47f14b1086614c86630bfd03f6137867d0532031c2cf80fc825304a41cd846e82530bec1b18373043216a2089c33f04a21e3435d410189e206b408984f1076a04042ef81288203040408982f707760edc18883630c9a0dcc1258489091a14ec12b82cd0de21dc4134865c859b0a343624257859a07cc11b84af09fe1dc2125c11306220edc1b183bb076a13c4125411385f20edc1da867b02260e6c09884d9060e122412b812c85f3189437b82f907be10141ff846e82270ed41db83bb0662044c21d813086630edc1da830708110946368863b0f490866118822d0431092e12885f283e327e44fd8115837a05ba080c455046208b405b8643076e0ed419884f1022a0bec183813107fe0e6c2078251085a040412f868502b607c4245411588aa08c411680b70c860edc1da833109e20c4417b811506e6) (ReplayFast.packedGroup 6 0xce418082a70a5a1d2212ac117061209ec0f580b9060a15f20f5c67907f6290208cc11905d612541b441198232076e17583030f21046623881db02321e5c24d801705d611fc1b589788233076c00c8119004e127c00b83ab04aa07ac3cb8977035625f212ac2eb05de03241b041eb85ee145c21d41db804e07ac0ed80b903db126c175836b0735076e112849b05d6076c513806303d9076e01985390c62003402e81da844b126c0e784ce83db0dac01984bf05b629fc23f828d14ad07ae01381eb03da02e44eb89db07560bac1a284ff0c122b4424380bd092a0dac3cf41ed844a294c513834500c610844ed41eb8f02128c22384a5099e1acc0f5822d03d908961d58033044a288c31884950a7108961fd82c500c601741f586cd1321080e19d82ef082e0ecc1e1810b114a037419687e483df0fac2e541e1875606ae0198572817b018c01981bd0292023404784bb017a110c15582ff023d009e01380030406091c3c58a350856145c51d8a3304aa28740d582e7147a0fe40f0861b0bca184c18b82250629078609889d08357192c3ab82b503c207bc0d583e884ab1e2c1238517146609544da42e789de2bec1aa815d053f08b41b1420385d2009c0d682c70b1104663c7899c804f009c08c89b4826302e43ac4119804e10ac20589c105d204c44d8829f137e26e43c884e501d619144d189b702322572098c2e900e71c3c3c84027804e28d42158027040628f451d8131146601941fc873313a1009e174802700e6056638487aa822b056432f4073804e0ba4101811505ce01cc23f870913b10b9e16182e90e121eba08ac2e90e1205ba039c065005e02e42574027804e28d4215802704060cd41738073022a299c52e806507f21ccc4ef411594660fe439a89e3022a273219ac027146a0b9c013820308fe28dc51e833506e711e410cc47b04310cd60c083350e6a1c3c4f0433594be1d141b542e7804e04c617583030ab901ce5178a6914c22794031802f0172131c2c285750ab5009e2158335035a080c0c78073149e292451f8a4d144225d43d280270c7e19042998a870b42104a039c203066a063c17482e700e6274c4ee83f913ae04544e54073861200bc05c83af0b0a003428a82db0c4201cc3278a55026228a2039ca41148e01cc3d742e794a6291452d8a27067e0fe40de81a3032e123a15fc70f0f5d072e387816e831f125c137873b099e063c15f81cb05ce038411686b2866b10ac19a80eb09ca1eaa1b4c36b0f550cd60d680eb09ca024c19a81fd01d50cd63d480b9005e11fc3cf812b12f2018c261806d0e86266a101c49f066a080c2c08117061228d44e88a3b005e02e41398165069f089c09b4335893e1ca45198a37146a2744032802f0172045c2c28467001a156c50e4279806609e20b9c141027e04f40b987570fde192c2c687fe80ef125c03b87ae8613018c0328a1e85f3183c32b828c853b134c2488475095218042e1829d0d550af616d8726853f017c2644293867a019401982bc851b00cc1d586690e4e0bca13cc065067a1cfa0d8c475094e06c437242618ace160a12ac13f027a1e2c2af81a7023a28dc0b9833f0fdd094e16b801083b71e3c4c8410589260cfc0de806303b6064c1bc82790bc60c8c1d381050e79091e00b897083bf00644c041d794e6288a025c0190095071600c899e833301e450e417186761ada0b5c33b079102ee03c89f2805302ec0b58028817700a424980ba82d712642c8865108562bec2e284d3048e09842b18293095102ee21584ef0b8a06640ae409d802e25d204ac01712e501361f7829e8097017c55f838a805302ec2158095024a012c1a78333009a07342628125012a1624215815f02d605c405c809d12da287c0148215095d027605c8689012a0494215809d038a0fe40f282d7075e00a44bd41c586121eba0b8c9d31396276c4eb83f90ad214bc2d8839a82d71714131816e82bf16244fa89c712ce27ec4fe82f90231012e02580bb873227da025c04b012b032423d878502ba155c343404b812a012c092842b039a162405d8a1d132625c451d8a3d13a228cc02f811987f21d0205dc1250b12073408c80ba82b70cbc4cc411988fe027408c83090735027623f81cd0612027208cc037075a02e403780e308420f542e083f907de0fd41b483d112520a7a088c9d313ae1c6c4ed40bb948e277449d8a29126e0e5403380b9075a01bc21083d50b820fb41f9833507a211fc14f40958096049404a81b5038a098c2ae879305d60ed417581cd03be1e7c02f81970c5217941cd80b9006e145204ac2eb01920ed4092842b039a057c04a8227023202ec50e899312e228ec4e8805f075e02e401485b88177049417580c9012a04640af815b02e208c4113842b0b8a091c12a828d0222040c1f581dd0735012e092804b01760324328859108f608c40b54125858e0084087847b086205742ab822d01c207141b985cc809702ec0eb8095024a194411881d702e2164421585c5048e0a3410b81110096040a067c3f900dd012e0eb8171070e012c20884650846094c067409d842a290a04ac09d012a13b40ad40bb817627ca1ccc7ab06131714131c26306110e56016803712c90e2e02f8432870b0dac2ae41df86d6077c131c231045a095614686c283bb02e40ee404b86a6075c025838483bb00dc1d687788097)) (q (ReplayFast.packedGroup 6 0x27ec1b2839a80ef27d4142804f13e60b0c4c2847113f201742ac89fb037e06144e3404f806627dc00189e7009e027403b807b022e02dc0e8860b0a260eac1ae8499096a0fac04540b7859627ba03dc04f013a01dc1ae804f0ae201ec2b884b5074a0e3203bc07709ca02dc060833d0a7a0fe43b689ee80ef01dc0608065067a02ec1ae40c1859627c205ec3f90ed902ee1fc83170c2214d453f86350e910276027835d013a02dc05d8a0713da13942fb82f881770d74175849b06d502de082835c813b27d41ae810d009d024e30f860d07fa0bd2027c09d009e127c0018092813b045c027408d893a134c28581a708ea12a414885c2809f000c027808d012608fc1ae409386ba279c4f4805113e90236027807786ba01ce2758306809f01cc001807706ba126c0198115009e27ec1ae84d313ee0be42d089e713d226140db86290dfa2b02039c07706ba01cc0da808d011e05844fd835d0066000c4fb82f9157a1bd44f3408f86a2134c24d86e90e220f9427383290e5e0b32046c3a90ba60b8203bc03313ee01dc4fd4033806602ea039c4bd0db20d4433382a0809f134c19581b10d9900de00189e6805f0cf4278804e8007000c01b802f135201e401989a6806f000c01789f7006e000c03c807305fa27aa039c0370856000c03c815d140201e450184f106922814089837f13fd00de017800313ee00ce0ae835c805f10ac00189a5000627ec1c08037000601cc0178033039e01dc24c827309de05941138309138e27d4153809c80ef27f429e89f4805f0e040398037000601dc0e789c7017200bc4fe89f513e627a41fc82e904a501de01b80030b0227ca039c03703da02e403983ab006600dc24d800300ee15144f487ad098d01de112803680e7000c01b82c313e500de01b8003134900de001835d13e606b4001835d13e6000c4fb8003006e0ba41638589031e057c17482c700e613bc0b28273044e271c4fd802f0926027201bc00313ee27e44fd809305d20b1c039874f006e02da039c0630cdd00de05c802f00261ccc2ce83eb0bd227a40de818904b204dc08182270185000e0018077011a01dc4d18073000601dc0ed80790f2226d44db89bb006e019c09a408d85461e42039c00300ee0bb403989b080ef01dc0ae800280ef0234001807701c604044eb8033068a06f404783a50dee0fac4e9872b08d60ec4308843f0556047c55b83a70ba20a0411d84fc811f0d14060860915a2121c05e408d80ee272c17e800280ef000c201817300ee038c001808d074a0ecc37b83eb14a60ecc0198345037a291418f81a301be04fc2df408d80ee05cc00180e3011a2904291812a811b018c0198345037a03040a4850f0c122b442f28487011e02341bc84bb02360654063825b0356151c5428a44818f0db40f484d10bf501de001807701ba0e9406b80c681bb08d437886f7063614aa063c003046a13c414c80e30066287c0328a23150a0fac06340d788e201da060c0330f3101de071800300ee05cc51380c1074a189407e86f681830464522407781c6000c03c83b300ee0c4408e8349023201e41d984b507d60e3c1eb840f025213c451480dd0282288c19e83b3006615a4085819910d2035c060877681bb0a4c51183b30066042c06e8198823313c414c8119096901de001817300ee287a0ccc3450ad21f9a0b9c1010005038e00180e302bb13c40a2c2ed05b104661f586f70c861542071c00300f228dc0718003023205140cc8079147608d4378876b018d05162788079053208d451d41198232038c001807905fa28dc03c8a1d022628f208cc3490005031e20787630772031c15840e3800601e40808a32816302c41f4409d875e02e42c284cd051d009e25180fa8007009c08c80031372027421589d5149a28fc19e83b30a62182430586130a26073c510872b07d6038c3d5867f04c6071c32f40e38932022a04ec027000626e408c82ef023a10ac51f8a4900ca00cc5268397149e15a44ea83b30406042c2e7809c812b1b143d540038232009c0018095085626fa04ac9b7012a26ec071820d02ba10b2071c0951376038c4e083f9134601bc3c88331020b139418340e3812a26ec1d581170662268c01b842107aa0af42c2409586761c6c4e089a30e0a05143c840038856009c08c80e30032005c0828173012a000c0f5899d02ba25ea0f5c53d13b9000e19e8003075a079422a815d0389025604a846902bb043c163847b02ba155c218829e82e704140718119004e0bbc08e828d00060bbc1d683c303d60cf40f2817308a904160718017000a009c0198119020a126413d8255067a0ad40e885a50c160fac289808a856b0b9c4bd42a7867a0014153425585ce0252082c119022e09544eb89d3139604141cd4255804e09ec1778119023a038c00283c302ca09cc1138255067a0a9e2fc80f309f5095604a8a4108d20d1435182de83d7290423483450d460b1a071c0270232038c0f581cf04aa276c4ee853d13a509560198309017200341d6867905f229120e7c1cf093a133a0f5c0270232038c177811d04aa0c2414683ad017207aa12ac255051b04444ee425585de0eb405c83c30cf229041a286a3057d038e12a811704f6038c4e984b504e61cc41cd40e38172038c33c8a4481c700cc184858505b629fc07180b9096214fc2e087330cd20bcc1e884150686) (ReplayFast.packedGroup 6 0xf3c32e848303e619dc1b8842e809300e405c83ad0b0a01bc02483f912f901f60008039000e162402c898112c2065c1c58163015d016603380b900de012c1fc899e80a728fc02c8053149a025403e8a48812b014c04a82df015612c4526806901060f0c4ea83b30d02029c065c4d30d4d0256526897502c62754036c3b3084e0b8c339806d0bb5014e00084eb00a629240dc833b0f5614d40b6822706e9014e02980948133134c32e817d079d014e04c82df00361eac26983cf090605f4029821f050e032a04cc4eb000e054424887ab09a60c6405d83cf02fe07e40f981c9052a173202cca3f0002293c4cb819700b2293404c8a49037205c40ff4099947e016404c40af8bc6178453a85d51536082c0a14099932e0004526819700720f0c4ea822b076614840da809912ea032432f869c8133058c3a9867280b3265c51f809900b2292204cc197021a07fa02cc039132e065c00084eb147e016404c85f10412089c1198521036a124436c80df09a612f428e834b091604cc217409980720964134825f0716178c53f825701c202bc0e484d702fa02641f3848c80b313ac24882570aae025413480e10f56072426a83190906087c25e80d10305010e0058181000e049c06a80e90a12001c4fb89f313f6010c00389fd09de27dc4f989fb075605441e189c7045601644b382df0d3a09cc16e8237021e10c202cc22b01720eac024861903de0e22021c00713ea019c4e383f9000e035c3c1845b02c20c04021805912cd03a600380d50016060409380e9093e0d4c01a40e9800e27dc4f98181024e001c4fa898500be27ec0a889c700b627f41398af90b16091411b81d90981016e05c800707f2035c098878308b6058430c8589060216d422f80e900b50356003800b0302049c11f80070302049c4f989f5000e27dc4e3800702820eb405c806703ca193c13680d4828327f4135835504ae0a9209ac1e501aa0ccc191825704ed020602585a70add002e040800b081104a624386270c5503fe4eb89d313ba06e40b88a98811707d428f816312c1020608084f100160bb4040808b05be03fc16c812a81ff000400381b908fe05bc3d7855d14ae266c1bb816a8117020407f855d01160574095408b800206e43ca847f02c6290c52c8a57086e0e0a040c4f1000e06040a28126801711c41768181000e020400089f30c8e002a040c6bd011601d634680bb00ea00842704075800e0604093807501fe008c040871d132a04d44c94081800e01d405d8151146e14d404081fb06ea0e94167408b8d7a1a3417682c70246008c07f8181000e022c09381970e3a2a640b185e312e6113c4b84127801627ca045c0070256022a091c007133611fc4c2408584ae155c087808480eb058434f8075061d048652286df1481046e19d81b900ce046c2f1861106ce083c189411f867a14a208ec0ab06b611ca08dca7514fe00e4178834d0de9046633285c8822700e4089411584de0a6416e82b6820709bc0814113805625ba043ca5501fe021a085c0390f0d03fe01c860681130ba4369808881c708440bb40c7948a290428f8a46816b008c10a8a1e811301e41ac835f05060224336408189c6031c1c84035892a0c8420382e08047019c02f8994800f009430181a102160094003807b006a1a2c111802302ea03840d78071020a009405a8081021e048c07f841108ba0e8c25040b580e202d2036c301066615e201ac0250436053c0c9814d02c2115c082811300da28fc4cb8a4d042a275401a842704561a442ec8521149217940da81870cbe0964100406d820a009410d814d02c2115c08a806d133e26744c080d78a8604c2036c1150226038c08c8215004a086c0a6814f0326115c06b817b020a058408d83f90c4600943448a3b00da274208dc9dd0a76046a08cc025002a05ec15c40e38226041408a8119004a086c06b814f032605340b086b1042a115c08d83f900de276c4d189d701c6062a08cc0250436053c0c9814d02c21ac422b810502f6046208dc9dd0242296a08cc015000a25f44bb837b07f2062c1d5859504da0e2208ac113004a265402f817b12e6005408a8457148a009410d814d02c200e44e985b70b09044e0128a1f022628840828a2907f2085408c806f139504660bd844c822b1a2451941138d122872086c44f0bc5038e19980e30979042e012874e81af053406b814e820b00942b54063820a018c02f897e820b1c2c4c840fd8056099a071c07b004a07640e481a9049501f603e89d481bf12f422986d881bb0fe453740d7832605842bf40c789be11b2061c1c513f9030623e8462817f01e422240bb89be049a05bc01b085102760e68002811b0084380408b86ba280203dc179017d00a60148002806700cc4d2403d88921a9201bc10f048100ce01b803313ed00de01b803d044200f416589e880ef13941ef404f8042043c1a3875104920e1a01ec04f13e61ca402789f300ee0ba401e849700f62b24188875102bd01ee24b800305ca142c0d3808d055e078c16a84db051212aa01ec03100ee27a44fe83f900f60b5c01e808b03e213ac3b6833f13f1022e3a88589053a064c1ab403d80ee01ec4fe83f901161d441cd800313f2259c11c803c81170084174875107360a740c989e90f4208ac36989fa80f702e41cd407780ee27d44fe804f13e60b0c4f4847113f2))) (q (q (ReplayFast.packedGroup 6 0x1e44cb401d800a0074003863300650076002801d05d20b1c00381c113ea0ba439489fd07f2008c0178597005603244b3402f800e13ca011c2e9076900760028079000e27da00cc67f003204b42d7801d07b90066362821f073e011c07c80d2801f003c10980ef068d002e01084eb021e10c40424005800e0014019800b00460064002800b0046001c0198001005e11c4165803708fe1eac0b7812b03c2295a01bc2cb000e00cc0178471036e000401a8333011e05840fb847f0f560eac52b402f85d6000400384f10bee190423f847105b20b2c0b7812b0a06295a011c007006600040c08151138226d401c8101137211c44df83ab004608e44dd8157044e19fc3c8402385d616ac16c400b800a001c019800b136e0b2c3d7400f8aae043c21880e1055a02c2005c0070066003c005801985961572005c001000e002c165816e801700bc19e82cb001613ac3d5818b0f51002e017833d036e00c42fb80f10eda002c30786410a660fdc1f882710aee0a0402883cd149204bc27e400f936a003c4dc8007006600044e0801907f2019c03789a28033001c01980670f2204fc09e867f0d8a089c12c85651535003e0038033000205443c8800f00ea0ffa007c0bf0f21003623f803280170cf405e40058016010c0008005147a28d40078a3b001a28dc1b289d0801b001400682eb09360e12007c471001b001451a8001147a28cc033800d1476003c4e8401789a6124401b400f87f2035c09e8782801b00145198a35001a28dc0dc80670216274405c813b0aba04fc389867e801b001451a8a33001e01a42588001147a0fe404186d3001a02ac02c8683014e005a006c9d10172042c0338001147a091c39f800d0b3a0ccc30b85e9043a0c8c035400f800228f44c9878b00ce042c4e880b907421d5439f4005800a0bac00780230092006416f800104f601340dc805500a625841b2897c80ab25ec029c62b02c6015a026ca5313ae25dc115862b02c61e9a025c67f12f1006617580010072013400c89db13ba275c064808a80330004026801900be02e4025813b04b2294c1158136809b26744cf899906ca2602024c353000200d2011c2eb007200045278a4d004629240dc8049132e0b7c4ba816302a604a42ec40498372017c0cb828b03fe089c3d585e3092a13941d382090792096419986af01ed008e24d82eb06d1003e23880058002014c002800f148e008c06381108047008c0298005001e29141d5804905be02ac01d84b101060f0c34080a901950126002800f148a25cc0b18048806f0f6c13a83bc8047014c002800f148a0eac0008023132a065c01b80c701fd00de01b80b913a500de01b84e50f5d012603689d2802f134c354400f80ce014c0008005000e0f0c00b828d00920154007811b14a608ac04b40498002001c04c8048802f09ec0338001002e013416f80590d4a0fe452d89dd0456025c02a4059816e0474208404d84f6019c0008181000e013402a89db130227740c581970666032423d86990aae06cc0e484bc80ab00e4210858500de0ccc2da8a7507f2033452d404d8002001c061801903be016c4ce401780ce00040038017009207f400089dd13b6062c19983f904f612c42eb86a509a601541f0404980de01241fc822b14b5005e0008007002e137422a897b027a035a002c0530002001401c89d301720eb402c8a4103720e844ca804d0f5e14d41ba822701ca066c052404d83720eb405c8001148e2494494803912e6058c23f838303ee17741a083370c1a187c2cd816707120f44026405980a60014275805900fa082411987af0d8614d404a407d84be09a43d780bb0a6a025407040598962274c1d684eb0a1a25cc0b187af0a6a04843a4830105820efc2c380d8806f00e40038023132a11a41e9808106021b82002c053000a016403384eb007200dc104822700fa02ac08d89d7012e026a03ec4eb000e021c4eb839b03720cec0b640378002096403e8087003602ac08d803714a9021e00080070132019c05c806f07f2021a04cc01709ba1154197897680b313ac02c82590412089c04c89810516275a04cc4eb0072019c02c82590412089c0574059800e0004007803900b201f64eb84f913b9003e061801902b6077a002c05300fa019c2758039000e00142f88209044e08cc00780ab012e026404dc0b9075a10842bd85b8812f00e4000813f027a148454d81b50bba2a443068a8706661c1c39583f913b9003e1048227048a0004003800f00920aca007c4dd08aa085c1d683f903ca03840ee8333015a072404d4005800a02ac00d82590002003c4ee803787f200da007c0ab0036000400383ad001e095c06a816e801f096403383f903ca090419980f5012d001612c84b109d600040038151000a033c4ee839b0bae0fe405d8535001e1ba40bf81f903920a5412040cf80ce033c068400580ce001426e8455075a0fe40f2841d0666098206ac0ab0cfe08cc15683e881a302e40008039000e115421087550d7d02560be837c80fb019c2758039000e01f404a82590be208241138233015e026604c839a815f02e41d680af00de03cc2dc40af80321b143c94095800e000401c84eb012a077c4c08197071602bc35a839a812b019c05c83ad00b204d4061407d8962019c2758001000e162403e82590be2082411382330092175c1cd847909a6) (ReplayFast.packedGroup 6 0xe6a008c0270001003e0018001009e001c3b0835d004e1eaa004c0030016000401e804f02a200243b0800f0046265a007c001009e001c3b0835d02c6045c0a880470046095c4cf8999133a0eac2b485ad130100260018009132e12b40004009800200f408b8497001e00442758041017611fc4cd81a7001100460008117002212b44cf8995133a1c6c4cc401180920002007c001009e001c1ae87151309002e00b84eb0002095c02b400981760b4c01b80528003000402d80091415000600189150032002c00880b5027200a4006806d001e25b40158001003628a450f83f9020e04241e589110e7e10f44c880fd0c2e01ac20c832508b208f42ce85dd066619ac02a847f036a12f451184b70a92153413f841a8023000c008803d001e04e4014800d0226006400d896d02c61e7c0178495144e0c342ee8155044e19fa008c3110022000c041800f0032006c0058139005200344b683c700c6051a008c6331361003e001803f0076006400d813900520034005806d00022644514800f143e0b2401e803904f200d44d88a23003a0042007c00305d604e4014800d000228a400589910032006c03680451362163c31f800f09ca11c416c80eb144e288c281803c808b17bc00181390052003401d801908e2004201fc0030076002c09c8029007e018c00784e508e203ac00b403f801602d201ac061018900be0018139005200344b680011452137c29a868f143e0fe401a83930a0e00bc00180290d3e09342414035800604e4014800d02c600e4177801b0146186453f8a7502aa089c293831d074a0efc3a481d6803702e44e5400d8006013c02280350182006c01e803f0272118400681c300de272201ac06900690116175804f092a0dac007401b80361c7c4c6401b80060ba423f8a1709ca0114025800d0386286c16c86c5043e285412c838b0bce1444240801b0a95012e23f82fb142d01160278a0a807f000c509403d800600fc0148a0f000a00f201fc00702d2283a01eca1d009e001c4f982210ab9005e00b817b00a1005e001803f0052283c001803f005228640018029007e013c00b800f00b1005e0018029008a012c01f8a1109ca000c1d5800d14360fe40c5871b0666285417082d9002e00f42c14051800600fc028802912d1014601f816912d10116001803f008a01444b5404580060114509403f800600140088a210022000c01f8974809316ec0ea84bd0db20d6c3b74011800e012c024801100e227d411087ae80e3012c024801100e2045c003849700e603ec0b740738e3609bc01f85bb12ed01c60258049002200fc4b8406786ba09bc2dd403f86e60322008c005007e00444b6403f800a001c01f8005143e0014033806d800e0bda033c005145202d41fc8783139501264bd80c9000a289c23c8048809701b403382eb00e2012c064897080e3000c17580c912e9012e1d58039093e001c17580710ec20d74064897d12ee012c04980b912c1012e32a855308fe089c0254071800a0bac064896c80db0bac064800305d625a4559802880cf0bac064897a8043023c010405b80060142022c003008901460b4802880332884001c01905fa000c0078050800713c42ab8003045a1922028c24300b1000e278805101c2090c2e2800280a309a4028405993ce00144f44057892e010202ac02b0d81014e117853706e901461188208809f0144012814b009d014604e804f844210040d089e6806b002c4c64031864e136414d836e804308a401a401b8a0a2862007c47f142e00143cf400d869209cc30280290b32045c1288005007d002e1dd800b0f1e00c2005c00b00361e3c5088005143d002e027800f042e084c08780210016013c073400b8036002c10f8a1703760032005c3bb062200c4005400f840a0d1c124827d07c6003c56e404f88f60b1a018c10f022e09bc08185b3089610442118425011a09f4168824f042e067408a80e108ee0aec267400b800a06ec4f4800b09ca1e7a005c005001626c40188331077628840dd89e9000228a41fc879f001e19fc10f896d044e013c0b18155023e2872005c3bb000a06ec4f4800114522884008896d02c6002c51380d71395006e0dd81250005004600d801108f6003a026c9af01422632024c2190191011e023825d034a09943794047831a036c31e404184ba06440208206808b01140144043835201c201fc00113d100de3af85c308e9008e172832b0c5601fc0f380ab0121007600e8005047e287a00ec073003a001401184d3000228a450e83f90f3e120c017c30108b6272a011c0050d1a288200ec00509d60c1c004c00713d10016002871f000a0074011875105d200243ce847f005e00dc0b1865b0e3a26f438489ba806f25741658978805f25fc165899a801300240158163011200bc38e812b0cfe1b14113825902aa29dc1c5402f9332048c0dc838309ca176407585e5006e2652004c47f00020ba44be895b12f2065c384863312ee25cc0dc81ff07f2178c2f481a314ea187c199803f00960e9411380090c9d008e00e800505d2008c16f8005003a00bc03c8a4912ea1eac0dc802b02c613940a980eb0bb228fc2f280378b621962011c02f000201e401b802300be065c5278a490f5606e454c867b0616178c19983a709720f242658483149900de0178079149225d43b38996805f01e417481588047)) (q (ReplayFast.packedGroup 4 0xebc36487370d8d003e0bd80030002001c2388a19131a017c509844112d200b4012821b00f6053c0d482691392080405c834e8017000c002802913cd0016002800080130604000c0010012003c17482a9002200040278007001e127400580b901f60e6a005c001009e00240078703022e1e6c008800700660b0c24e82e908fe002c1b589d914b20a5c52b80d7075e0fe4032813d02110046000804f000e00240078703002200ca007c003001200040278007001e27dc008c00305d21c3c3d5400f8002013c0078151004600040278009001e1d4400387170066009c14b847f073625e44cd805d0172051c095400f801200040278007001e002c4fa400f80020024174804f022e001c0e583f900121c7c00087510d12004c027800700ee188c1cd80b9076e165a005c2e9057d002600082210006002c000804f022e001c0048033007a1e443d5816f067a0fe42a7839a8017000c000804f000e0024019803d022e1e443d5847f0f5e05bc24b847114ae0eac28d8a5104de129439d84cf0042067c0e981190c290026005803d00020024007849701f6000c0008015009e045c00380110f561ebc0b783f900c201bc1cd40118002013c0038066801f00f4005800f0002013c003876106ba058c08b804704ae11fc0088a5714b204ac1d585690b5a) (q (ReplayFast.packedGroup 2 0x286c0e183170666007c02184f5007a037450a4011800600040038009131a017c509844112d204140e1845714321d044e4400f800e041450d8003000e00245088a1308ae286409889c88013000c0048495000e284c34b84711432003c01e82c30e52007c0768a15013e08e450d8969009a15a401889c90166) (ReplayFast.packedGroup 1 0x2805b001a00040b4800a8003002c0dd80030002004400380091422263402f8a13001e186c0718613020a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18619 : (runProg 6 (evenMask 217) (s18619,get4 s18619 0) p18619).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  intro h34 h50 h67 h69 h74 h75 h77 h89 h98 h115 h116 h118
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u77 (R u74 (R u65 Z437 65) 74) 77)
  have u10 := (R u74 Z459 74)
  have u13 := (R u77 Z618 77)
  have u25 := (R u89 Z1254 89)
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
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s18619 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5345,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z7535,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,(R u77 Z2331 77),Z3615⟩,⟨⟨(R Z298 u69 69),Z5706,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u32 Z1530 32),(R u116 Z2671 116),Z4028⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z6368,(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,Z1818,Z2988,Z4939⟩,⟨⟨Z1042,(R (R (R Z6922 u34 34) u75 75) u98 98),Z1042,Z1042⟩,Z2083,(R u48 (R u32 Z3274 32) 48),Z5049⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z5368,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u74 Z1347 74),(R (R Z7645 u34 34) u98 98),(R u74 Z1347 74),(R u74 Z1347 74)⟩,(R u48 Z2364 48),Z3706⟩,⟨⟨Z354,Z5787,Z354,Z354⟩,(R u32 Z1573 32),(R u113 Z2725 113),Z4620⟩,⟨⟨(R Z748 u13 13),(R (R Z6534 u34 34) u98 98),(R Z748 u13 13),(R Z748 u13 13)⟩,(R Z1923 u69 69),Z3044,Z4966⟩,⟨⟨Z1126,(R Z7054 u75 75),Z1126,Z1126⟩,(R u74 Z2178 74),Z3328,Z5087⟩⟩,⟨⟨⟨Z154,Z5422,Z154,Z154⟩,⟨(R u32 Z1431 32),(R (R Z7744 u34 34) u98 98),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u48 Z2409 48),Z3825⟩,⟨⟨(R u74 Z501 74),Z5956,(R u74 Z501 74),(R u74 Z501 74)⟩,(R u32 Z1627 32),(R Z2834 u115 115),Z4799⟩,⟨⟨(R u50 Z903 50),Z6588,(R u50 Z903 50),(R u50 Z903 50)⟩,Z1994,Z3108,Z4991⟩,⟨⟨Z1175,(R (R Z7136 u34 34) u98 98),Z1175,Z1175⟩,(R Z2238 u75 75),Z3437,Z5197⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5597,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u89 Z1499 89),Z7775,(R u89 Z1499 89),(R u89 Z1499 89)⟩,(R u112 Z2475 112),Z3866⟩,⟨⟨Z531,Z6120,Z531,Z531⟩,(R u96 Z1655 96),(R u113 Z2924 113),Z4922⟩,⟨⟨Z989,(R (R (R Z6769 u34 34) u75 75) u98 98),Z989,Z989⟩,Z2026,(R u118 Z3189 118),Z5016⟩,⟨⟨Z1198,(R Z7367 u75 75),Z1198,Z1198⟩,(R u112 Z2280 112),Z3517,Z5274⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5351,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),Z7566,(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,(R u77 Z2337 77),Z3645⟩,⟨⟨Z310,Z5712,Z310,Z310⟩,(R u32 Z1535 32),(R u116 (R (R Z2675 u114 114) u115 115) 116),Z4060⟩,⟨⟨(R (R Z693 u10 10) u13 13),Z6424,(R (R Z693 u10 10) u13 13),(R (R Z693 u10 10) u13 13)⟩,(R u116 Z1852 116),(R Z2997 u114 114),Z4944⟩,⟨⟨(R (R Z1068 u17 17) u53 53),Z6956,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,(R (R Z2109 u33 33) u57 57),(R u112 (R u96 Z3300 96) 112),Z5057⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5376,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1379,(R (R Z7651 u34 34) u98 98),Z1379,Z1379⟩,(R u112 Z2378 112),Z3756⟩,⟨⟨Z378,Z5831,Z378,Z378⟩,(R u32 Z1581 32),(R u118 (R Z2782 u114 114) 118),Z4696⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z6539 u34 34) u98 98),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u118 Z1958 118),(R Z3050 u115 115),Z4970⟩,⟨⟨(R u118 Z1134 118),Z7088,(R u118 Z1134 118),(R u118 Z1134 118)⟩,Z2202,Z3337,Z5107⟩⟩,⟨⟨⟨Z161,Z5470,Z161,Z161⟩,⟨(R u96 Z1445 96),(R (R Z7750 u34 34) u98 98),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2430 112),Z3829⟩,⟨⟨(R u74 Z505 74),Z6030,(R u74 Z505 74),(R u74 Z505 74)⟩,(R u96 Z1643 96),(R Z2839 u115 115),Z4825⟩,⟨⟨(R Z930 u81 81),Z6604,(R Z930 u81 81),(R Z930 u81 81)⟩,Z2010,(R (R Z3126 u53 53) u57 57),Z4995⟩,⟨⟨Z1184,(R (R (R Z7322 u34 34) u75 75) u98 98),Z1184,Z1184⟩,Z2242,Z3455,Z5202⟩⟩,⟨⟨⟨Z247,Z5631,Z247,Z247⟩,⟨(R u89 (R u77 Z1504 77) 89),Z7793,(R u89 (R u77 Z1504 77) 89),(R u89 (R u77 Z1504 77) 89)⟩,(R u112 Z2480 112),Z3871⟩,⟨⟨Z565,(R (R Z6132 u34 34) u98 98),Z565,Z565⟩,(R u113 (R u65 Z1701 65) 113),(R u113 Z2933 113),Z4926⟩,⟨⟨(R u116 Z1019 116),(R (R Z6808 u34 34) u98 98),(R u116 Z1019 116),(R u116 Z1019 116)⟩,(R u48 Z2035 48),Z3222,Z5020⟩,⟨⟨(R u32 Z1221 32),(R (R Z7502 u34 34) u98 98),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u112 Z2287 112),Z3524,Z5309⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81),Z5357,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81)⟩,⟨(R u89 Z1335 89),(R (R Z7589 u34 34) u98 98),(R u89 Z1335 89),(R u89 Z1335 89)⟩,Z2342,Z3663⟩,⟨⟨Z336,Z5730,Z336,Z336⟩,(R u96 Z1549 96),(R u118 (R u113 Z2708 113) 118),Z4084⟩,⟨⟨(R u77 (R u74 Z703 74) 77),(R (R Z6453 u34 34) u98 98),(R u77 (R u74 Z703 74) 77),(R u77 (R u74 Z703 74) 77)⟩,Z1871,Z3006,Z4948⟩,⟨⟨(R (R Z1094 u69 69) u81 81),(R (R Z6972 u34 34) u98 98),(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,(R Z2135 u73 73),Z3319,Z5074⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5390,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u89 Z1397 89),Z7670,(R u89 Z1397 89),(R u89 Z1397 89)⟩,(R u112 Z2389 112),Z3761⟩,⟨⟨Z391,Z5855,Z391,Z391⟩,(R u96 Z1601 96),Z2787,Z4733⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z6560 u34 34) u98 98),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R Z1972 u98 98),(R Z3077 u52 52),Z4974⟩,⟨⟨(R u118 Z1141 118),(R (R Z7108 u34 34) u98 98),(R u118 Z1141 118),(R u118 Z1141 118)⟩,Z2208,Z3388,Z5151⟩⟩,⟨⟨⟨Z186,Z5544,Z186,Z186⟩,⟨(R u96 Z1452 96),(R (R Z7763 u34 34) u98 98),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2434 112),Z3854⟩,⟨⟨(R u74 (R Z509 u73 73) 74),(R (R Z6064 u34 34) u98 98),(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,(R u96 Z1647 96),(R (R Z2866 u52 52) u54 54),Z4903⟩,⟨⟨Z936,Z6640,Z936,Z936⟩,Z2017,Z3147,Z5000⟩,⟨⟨Z1188,(R (R (R Z7353 u34 34) u75 75) u98 98),Z1188,Z1188⟩,(R u48 Z2253 48),Z3464,Z5213⟩⟩,⟨⟨⟨Z267,Z5666,Z267,Z267⟩,(R u89 Z1510 89),(R u112 Z2484 112),Z3876⟩,⟨⟨(R u74 Z606 74),(R (R (R Z6254 u34 34) u75 75) u98 98),(R u74 Z606 74),(R u74 Z606 74)⟩,(R (R Z1788 u33 33) u51 51),(R u113 (R u89 Z2939 89) 113),Z4931⟩,⟨⟨(R u116 Z1024 116),(R (R Z6839 u34 34) u98 98),(R u116 Z1024 116),(R u116 Z1024 116)⟩,(R u112 Z2061 112),Z3248,Z5031⟩,⟨⟨(R u96 Z1236 96),Z7511,(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2303,Z3531,Z5327⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5363,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u89 Z1340 89),(R (R Z7595 u34 34) u98 98),(R u89 Z1340 89),(R u89 Z1340 89)⟩,(R u48 Z2359 48),Z3699⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z5742,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,(R u96 Z1559 96),(R u113 Z2718 113),Z4348⟩,⟨⟨Z724,Z6458,Z724,Z724⟩,Z1899,(R (R Z3023 u51 51) u57 57),Z4952⟩,⟨⟨Z1116,(R (R Z6997 u34 34) u98 98),Z1116,Z1116⟩,(R u74 Z2166 74),Z3323,Z5080⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5405,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1413,(R (R Z7738 u34 34) u98 98),Z1413,Z1413⟩,(R u48 Z2404 48),Z3821⟩,⟨⟨(R u1 Z421 1),Z5865,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u96 Z1605 96),(R (R Z2810 u51 51) u53 53),Z4754⟩,⟨⟨Z883,(R (R Z6566 u34 34) u98 98),Z883,Z883⟩,Z1984,(R u116 Z3092 116),Z4979⟩,⟨⟨Z1161,(R (R Z7130 u34 34) u98 98),Z1161,Z1161⟩,Z2227,Z3427,Z5193⟩⟩,⟨⟨⟨(R Z190 u67 67),Z5571,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1466,(R (R Z7767 u34 34) u98 98),Z1466,Z1466⟩,(R u48 Z2471 48),Z3859⟩,⟨⟨Z519,Z6076,Z519,Z519⟩,(R u96 Z1651 96),(R u118 (R u116 Z2878 116) 118),Z4911⟩,⟨⟨Z967,Z6712,Z967,Z967⟩,Z2022,Z3157,Z5006⟩,⟨⟨Z1194,(R (R (R Z7359 u34 34) u75 75) u98 98),Z1194,Z1194⟩,(R u112 Z2273 112),Z3501,Z5269⟩⟩,⟨⟨⟨Z293,Z5679,Z293,Z293⟩,(R u32 Z1520 32),(R u113 Z2516 113),Z3881⟩,⟨⟨(R u77 Z654 77),(R (R Z6361 u34 34) u98 98),(R u77 Z654 77),(R u77 Z654 77)⟩,(R Z1812 u115 115),(R u50 Z2960 50),Z4935⟩,⟨⟨(R u116 Z1030 116),(R (R Z6845 u34 34) u98 98),(R u116 Z1030 116),(R u116 Z1030 116)⟩,(R u112 Z2070 112),Z3260,Z5036⟩,⟨⟨(R u96 Z1244 96),(R (R Z7527 u34 34) u98 98),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2312,Z3591,Z5334⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5346,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u89 (R Z1302 u81 81) 89),Z7537,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,Z2332,Z3616⟩,⟨⟨Z300,Z5707,Z300,Z300⟩,(R u32 Z1531 32),(R u116 Z2672 116),Z4032⟩,⟨⟨(R u77 (R (R Z669 u69 69) u73 73) 77),Z6404,(R u77 (R (R Z669 u69 69) u73 73) 77),(R u77 (R (R Z669 u69 69) u73 73) 77)⟩,Z1825,(R Z2993 u114 114),Z4940⟩,⟨⟨Z1044,Z6947,Z1044,Z1044⟩,Z2084,(R u48 (R u32 Z3280 32) 48),Z5053⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5373,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u74 Z1350 74),(R (R Z7648 u34 34) u98 98),(R u74 Z1350 74),(R u74 Z1350 74)⟩,(R u112 Z2375 112),Z3708⟩,⟨⟨Z359,Z5788,Z359,Z359⟩,(R u32 Z1575 32),(R u113 Z2726 113),Z4628⟩,⟨⟨(R u77 Z764 77),(R (R Z6536 u34 34) u98 98),(R u77 Z764 77),(R u77 Z764 77)⟩,Z1924,(R Z3046 u115 115),Z4967⟩,⟨⟨(R u118 Z1128 118),(R (R (R Z7058 u34 34) u75 75) u98 98),(R u118 Z1128 118),(R u118 Z1128 118)⟩,(R Z2183 u98 98),Z3331,Z5092⟩⟩,⟨⟨⟨Z157,Z5454,Z157,Z157⟩,⟨(R u32 Z1432 32),(R (R Z7745 u34 34) u98 98),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2411 48),Z3826⟩,⟨⟨(R u74 Z502 74),(R Z5968 u75 75),(R u74 Z502 74),(R u74 Z502 74)⟩,(R u32 Z1632 32),(R Z2835 u115 115),Z4805⟩,⟨⟨(R Z904 u17 17),Z6592,(R Z904 u17 17),(R Z904 u17 17)⟩,Z1995,Z3109,Z4992⟩,⟨⟨Z1177,Z7142,Z1177,Z1177⟩,(R Z2239 u75 75),Z3451,Z5198⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5610,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u77 Z1500 77),Z7779,(R u77 Z1500 77),(R u77 Z1500 77)⟩,(R u112 Z2476 112),Z3868⟩,⟨⟨Z534,Z6122,Z534,Z534⟩,(R u96 Z1656 96),(R u113 Z2927 113),Z4923⟩,⟨⟨Z992,(R Z6770 u75 75),Z992,Z992⟩,Z2027,(R u118 Z3193 118),Z5017⟩,⟨⟨Z1199,(R Z7368 u75 75),Z1199,Z1199⟩,(R u112 Z2281 112),Z3519,Z5277⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5353,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1307,(R (R Z7568 u34 34) u98 98),Z1307,Z1307⟩,Z2338,Z3647⟩,⟨⟨Z320,Z5714,Z320,Z320⟩,(R u96 Z1546 96),(R u116 (R (R Z2676 u114 114) u115 115) 116),Z4068⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z6436,(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,(R u116 Z1854 116),(R Z2998 u114 114),Z4945⟩,⟨⟨Z1070,Z6959,Z1070,Z1070⟩,Z2110,(R u112 (R u96 Z3306 96) 112),Z5058⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5377,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1380,Z7652,Z1380,Z1380⟩,(R u112 Z2385 112),Z3758⟩,⟨⟨Z380,Z5834,Z380,Z380⟩,(R u32 Z1582 32),(R u118 (R Z2783 u114 114) 118),Z4716⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z6542 u34 34) u98 98),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u118 Z1960 118),(R Z3051 u115 115),Z4971⟩,⟨⟨(R u118 Z1137 118),Z7093,(R u118 Z1137 118),(R u118 Z1137 118)⟩,Z2203,Z3341,Z5128⟩⟩,⟨⟨⟨Z179,Z5511,Z179,Z179⟩,⟨(R u96 Z1446 96),(R (R Z7751 u34 34) u98 98),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2431 112),Z3830⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z6052,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,(R u96 Z1644 96),Z2840,Z4848⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z6616,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,Z2013,(R (R Z3130 u53 53) u57 57),Z4996⟩,⟨⟨Z1185,(R (R (R Z7333 u34 34) u75 75) u98 98),Z1185,Z1185⟩,(R u48 Z2243 48),Z3456,Z5203⟩⟩,⟨⟨⟨Z261,Z5649,Z261,Z261⟩,⟨(R u89 Z1505 89),Z7812,(R u89 Z1505 89),(R u89 Z1505 89)⟩,(R u112 Z2481 112),Z3872⟩,⟨⟨(R Z588 u10 10),Z6140,(R Z588 u10 10),(R Z588 u10 10)⟩,(R u113 (R u65 Z1704 65) 113),(R u113 (R u89 Z2934 89) 113),Z4927⟩,⟨⟨Z1021,Z6811,Z1021,Z1021⟩,(R u48 Z2047 48),Z3234,Z5021⟩,⟨⟨(R u96 Z1229 96),Z7503,(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2295,Z3525,Z5312⟩⟩⟩,⟨⟨⟨⟨Z35,Z5358,Z35,Z35⟩,⟨(R u89 (R u74 Z1336 74) 89),(R (R Z7590 u34 34) u98 98),(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,Z2348,Z3665⟩,⟨⟨Z346,Z5731,Z346,Z346⟩,(R u96 Z1556 96),(R u118 (R u113 Z2712 113) 118),Z4092⟩,⟨⟨(R u77 (R u74 Z704 74) 77),(R (R Z6454 u34 34) u98 98),(R u77 (R u74 Z704 74) 77),(R u77 (R u74 Z704 74) 77)⟩,(R (R Z1894 u33 33) u53 53),Z3009,Z4949⟩,⟨⟨Z1095,(R (R Z6992 u34 34) u98 98),Z1095,Z1095⟩,Z2136,Z3320,Z5075⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5394,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u89 Z1399 89),(R (R Z7733 u34 34) u98 98),(R u89 Z1399 89),(R u89 Z1399 89)⟩,Z2401,Z3762⟩,⟨⟨Z401,Z5856,Z401,Z401⟩,(R u96 Z1602 96),Z2795,Z4736⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z6562 u34 34) u98 98),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z1977,(R Z3078 u52 52),Z4976⟩,⟨⟨Z1142,Z7115,Z1142,Z1142⟩,Z2209,Z3397,Z5154⟩⟩,⟨⟨⟨Z187,Z5545,Z187,Z187⟩,⟨(R u96 Z1456 96),(R (R Z7764 u34 34) u98 98),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2435 112),Z3855⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z6066,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,(R u96 Z1648 96),(R u118 (R u116 Z2867 116) 118),Z4905⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z6652,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,Z2019,Z3152,Z5001⟩,⟨⟨Z1189,(R (R (R Z7354 u34 34) u75 75) u98 98),Z1189,Z1189⟩,(R u48 Z2254 48),Z3465,Z5225⟩⟩,⟨⟨⟨Z284,Z5667,Z284,Z284⟩,(R u89 (R u77 Z1511 77) 89),(R u112 Z2485 112),Z3877⟩,⟨⟨(R Z616 u75 75),(R Z6260 u75 75),(R Z616 u75 75),(R Z616 u75 75)⟩,(R (R Z1789 u33 33) u51 51),Z2946,Z4932⟩,⟨⟨(R u116 Z1025 116),(R (R Z6840 u34 34) u98 98),(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R u112 Z2064 112),Z3251,Z5033⟩,⟨⟨(R u96 Z1238 96),(R (R Z7522 u34 34) u98 98),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2306,Z3564,Z5328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5365,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u89 (R u74 Z1341 74) 89),(R (R Z7596 u34 34) u98 98),(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,(R u48 Z2360 48),Z3701⟩,⟨⟨(R Z350 u69 69),Z5771,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u96 Z1560 96),(R u113 Z2719 113),Z4392⟩,⟨⟨Z741,Z6462,Z741,Z741⟩,Z1911,(R (R Z3025 u51 51) u57 57),Z4957⟩,⟨⟨(R Z1121 u54 54),(R (R Z6998 u34 34) u98 98),(R Z1121 u54 54),(R Z1121 u54 54)⟩,Z2168,Z3325,Z5082⟩⟩,⟨⟨⟨Z141,Z5414,Z141,Z141⟩,⟨(R u32 Z1414 32),(R (R Z7739 u34 34) u98 98),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u48 Z2405 48),Z3822⟩,⟨⟨(R u74 Z497 74),Z5870,(R u74 Z497 74),(R u74 Z497 74)⟩,(R u96 Z1606 96),(R (R Z2813 u51 51) u53 53),Z4760⟩,⟨⟨(R u50 Z896 50),(R (R Z6567 u34 34) u98 98),(R u50 Z896 50),(R u50 Z896 50)⟩,Z1989,(R u116 Z3093 116),Z4981⟩,⟨⟨Z1162,(R (R Z7133 u34 34) u98 98),Z1162,Z1162⟩,Z2229,Z3430,Z5194⟩⟩,⟨⟨⟨(R Z191 u67 67),Z5585,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R (R Z1489 u13 13) u25 25),(R (R Z7768 u34 34) u98 98),(R (R Z1489 u13 13) u25 25),(R (R Z1489 u13 13) u25 25)⟩,(R u112 Z2472 112),Z3860⟩,⟨⟨Z522,Z6092,Z522,Z522⟩,(R u96 Z1652 96),(R u118 (R u116 Z2879 116) 118),Z4912⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R (R Z6721 u34 34) u98 98),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,Z2023,Z3158,Z5013⟩,⟨⟨Z1195,(R (R (R Z7360 u34 34) u75 75) u98 98),Z1195,Z1195⟩,(R u112 Z2274 112),Z3503,Z5270⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5692,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u32 Z1521 32),(R u113 Z2518 113),Z3883⟩,⟨⟨(R u77 Z660 77),(R (R Z6362 u34 34) u98 98),(R u77 Z660 77),(R u77 Z660 77)⟩,(R (R Z1814 u67 67) u115 115),Z2962,Z4936⟩,⟨⟨(R u116 Z1031 116),(R (R Z6846 u34 34) u98 98),(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R u112 Z2071 112),Z3261,Z5042⟩,⟨⟨(R u96 Z1245 96),(R (R Z7529 u34 34) u98 98),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R Z2317 u13 13),Z3594,Z5340⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5347,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z7538,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,(R u77 Z2334 77),Z3618⟩,⟨⟨Z308,Z5710,Z308,Z308⟩,(R u32 Z1532 32),(R u116 Z2673 116),Z4044⟩,⟨⟨(R u77 (R (R Z670 u69 69) u73 73) 77),(R (R Z6412 u34 34) u98 98),(R u77 (R (R Z670 u69 69) u73 73) 77),(R u77 (R (R Z670 u69 69) u73 73) 77)⟩,Z1827,(R Z2994 u114 114),Z4941⟩,⟨⟨(R (R Z1065 u17 17) u53 53),(R (R Z6949 u34 34) u98 98),(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,(R (R Z2107 u33 33) u57 57),(R u48 (R u32 Z3283 32) 48),Z5055⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z5374,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u74 Z1353 74),(R (R Z7649 u34 34) u98 98),(R u74 Z1353 74),(R u74 Z1353 74)⟩,(R u112 Z2376 112),Z3710⟩,⟨⟨Z360,Z5827,Z360,Z360⟩,(R u32 Z1576 32),(R u118 Z2770 118),Z4676⟩,⟨⟨(R u77 Z765 77),(R (R Z6537 u34 34) u98 98),(R u77 Z765 77),(R u77 Z765 77)⟩,Z1928,(R Z3047 u115 115),Z4968⟩,⟨⟨(R u118 Z1130 118),(R (R Z7085 u34 34) u98 98),(R u118 Z1130 118),(R u118 Z1130 118)⟩,Z2189,Z3333,Z5105⟩⟩,⟨⟨⟨Z158,Z5466,Z158,Z158⟩,⟨(R u96 Z1440 96),(R (R Z7746 u34 34) u98 98),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2428 112),Z3827⟩,⟨⟨(R u74 Z503 74),(R (R Z5992 u34 34) u98 98),(R u74 Z503 74),(R u74 Z503 74)⟩,(R u32 Z1636 32),(R Z2836 u115 115),Z4817⟩,⟨⟨Z920,Z6596,Z920,Z920⟩,Z1996,Z3115,Z4993⟩,⟨⟨Z1180,Z7167,Z1180,Z1180⟩,(R Z2240 u75 75),Z3452,Z5200⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5611,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u77 Z1502 77),Z7791,(R u77 Z1502 77),(R u77 Z1502 77)⟩,(R u112 Z2477 112),Z3869⟩,⟨⟨Z536,Z6124,Z536,Z536⟩,(R u96 Z1657 96),(R u113 (R u89 Z2928 89) 113),Z4924⟩,⟨⟨Z1017,(R Z6778 u75 75),Z1017,Z1017⟩,Z2028,Z3207,Z5018⟩,⟨⟨Z1200,(R Z7369 u75 75),Z1200,Z1200⟩,(R u112 Z2285 112),Z3521,Z5286⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z5355,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z1328 u10 10) u25 25),Z7570,(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,(R u77 Z2339 77),Z3649⟩,⟨⟨Z323,Z5715,Z323,Z323⟩,(R u96 Z1547 96),(R u116 (R (R Z2677 u114 114) u115 115) 116),Z4072⟩,⟨⟨(R Z697 u10 10),Z6444,(R Z697 u10 10),(R Z697 u10 10)⟩,(R u116 Z1864 116),Z2999,Z4946⟩,⟨⟨(R (R Z1091 u69 69) u81 81),(R (R Z6961 u34 34) u98 98),(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,(R Z2133 u73 73),(R u112 (R u96 Z3309 96) 112),Z5065⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5379,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u89 Z1388 89),Z7657,(R u89 Z1388 89),(R u89 Z1388 89)⟩,(R u112 Z2387 112),Z3759⟩,⟨⟨Z382,Z5837,Z382,Z382⟩,(R u96 Z1599 96),(R u118 (R Z2785 u114 114) 118),Z4720⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z6554 u34 34) u98 98),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u118 Z1966 118),Z3052,Z4972⟩,⟨⟨(R u118 Z1139 118),Z7094,(R u118 Z1139 118),(R u118 Z1139 118)⟩,Z2204,Z3384,Z5137⟩⟩,⟨⟨⟨Z180,Z5542,Z180,Z180⟩,⟨(R u96 Z1450 96),(R (R Z7752 u34 34) u98 98),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2432 112),Z3831⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z6054,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,(R u96 Z1645 96),(R (R Z2862 u52 52) u54 54),Z4868⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z6624,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,Z2015,(R (R Z3131 u53 53) u57 57),Z4997⟩,⟨⟨Z1186,(R Z7334 u75 75),Z1186,Z1186⟩,(R u48 Z2247 48),Z3460,Z5205⟩⟩,⟨⟨⟨Z262,Z5653,Z262,Z262⟩,(R u77 Z1508 77),(R u112 Z2482 112),Z3874⟩,⟨⟨(R Z591 u10 10),Z6156,(R Z591 u10 10),(R Z591 u10 10)⟩,(R u113 (R u65 Z1705 65) 113),(R u113 Z2936 113),Z4929⟩,⟨⟨(R u116 Z1022 116),(R (R Z6819 u34 34) u98 98),(R u116 Z1022 116),(R u116 Z1022 116)⟩,(R u48 Z2050 48),Z3235,Z5029⟩,⟨⟨(R u96 Z1232 96),Z7504,(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2300,Z3528,Z5317⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5360,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u89 Z1337 89),(R (R Z7593 u34 34) u98 98),(R u89 Z1337 89),(R u89 Z1337 89)⟩,(R u48 Z2349 48),Z3668⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z5738,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,(R u96 Z1557 96),(R u118 (R u113 Z2713 113) 118),Z4100⟩,⟨⟨(R u77 Z707 77),(R (R Z6455 u34 34) u98 98),(R u77 Z707 77),(R u77 Z707 77)⟩,(R (R Z1896 u33 33) u53 53),Z3018,Z4950⟩,⟨⟨Z1100,(R (R Z6993 u34 34) u98 98),Z1100,Z1100⟩,(R (R Z2158 u10 10) u34 34),Z3321,Z5076⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5397,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u89 Z1401 89),(R (R Z7734 u34 34) u98 98),(R u89 Z1401 89),(R u89 Z1401 89)⟩,(R u48 Z2402 48),Z3763⟩,⟨⟨Z404,Z5859,Z404,Z404⟩,(R u96 Z1603 96),Z2796,Z4742⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z6564 u34 34) u98 98),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z1978,(R u116 Z3080 116),Z4977⟩,⟨⟨Z1148,(R (R Z7128 u34 34) u98 98),Z1148,Z1148⟩,Z2217,Z3424,Z5156⟩⟩,⟨⟨⟨(R Z188 u67 67),Z5546,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u96 Z1457 96),(R (R Z7765 u34 34) u98 98),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2436 112),Z3856⟩,⟨⟨Z513,Z6070,Z513,Z513⟩,(R u96 Z1649 96),(R u118 Z2870 118),Z4906⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z6696,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,Z2020,Z3153,Z5002⟩,⟨⟨Z1190,(R (R (R Z7355 u34 34) u75 75) u98 98),Z1190,Z1190⟩,(R u48 Z2261 48),Z3488,Z5237⟩⟩,⟨⟨⟨Z286,Z5669,Z286,Z286⟩,(R u77 Z1512 77),(R u112 Z2487 112),Z3878⟩,⟨⟨(R u77 Z647 77),(R Z6284 u75 75),(R u77 Z647 77),(R u77 Z647 77)⟩,(R (R Z1791 u33 33) u51 51),Z2958,Z4933⟩,⟨⟨(R u116 Z1028 116),(R (R Z6841 u34 34) u98 98),(R u116 Z1028 116),(R u116 Z1028 116)⟩,(R u112 Z2065 112),Z3253,Z5034⟩,⟨⟨(R u96 Z1241 96),(R (R Z7523 u34 34) u98 98),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2307,Z3566,Z5330⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z5366,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u89 Z1342 89),(R (R Z7643 u34 34) u98 98),(R u89 Z1342 89),(R u89 Z1342 89)⟩,(R u48 Z2361 48),Z3703⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z5776,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,(R u96 Z1561 96),(R u113 Z2720 113),Z4492⟩,⟨⟨Z742,Z6466,Z742,Z742⟩,(R Z1920 u69 69),Z3032,Z4958⟩,⟨⟨Z1124,(R (R Z6999 u34 34) u98 98),Z1124,Z1124⟩,(R u74 Z2169 74),Z3326,Z5085⟩⟩,⟨⟨⟨Z152,Z5416,Z152,Z152⟩,⟨(R u32 Z1420 32),(R (R Z7740 u34 34) u98 98),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u48 Z2406 48),Z3823⟩,⟨⟨(R u74 Z498 74),Z5871,(R u74 Z498 74),(R u74 Z498 74)⟩,(R u96 Z1607 96),Z2829,Z4769⟩,⟨⟨(R u50 Z899 50),(R (R Z6568 u34 34) u98 98),(R u50 Z899 50),(R u50 Z899 50)⟩,Z1990,Z3101,Z4983⟩,⟨⟨Z1164,(R (R Z7134 u34 34) u98 98),Z1164,Z1164⟩,Z2236,Z3433,Z5195⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5586,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u89 Z1497 89),Z7772,(R u89 Z1497 89),(R u89 Z1497 89)⟩,(R u112 Z2473 112),Z3861⟩,⟨⟨Z524,Z6096,Z524,Z524⟩,(R u96 Z1653 96),(R u116 Z2885 116),Z4913⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R (R Z6738 u34 34) u98 98),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,Z2024,(R Z3179 u54 54),Z5014⟩,⟨⟨Z1196,(R (R (R Z7361 u34 34) u75 75) u98 98),Z1196,Z1196⟩,(R u112 Z2275 112),Z3505,Z5271⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5697,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u32 Z1522 32),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),Z3884⟩,⟨⟨(R u77 (R (R Z665 u69 69) u73 73) 77),(R (R Z6363 u34 34) u98 98),(R u77 (R (R Z665 u69 69) u73 73) 77),(R u77 (R (R Z665 u69 69) u73 73) 77)⟩,(R (R Z1815 u67 67) u115 115),Z2984,Z4937⟩,⟨⟨(R u116 Z1034 116),(R (R Z6847 u34 34) u98 98),(R u116 Z1034 116),(R u116 Z1034 116)⟩,(R u112 Z2073 112),Z3262,Z5044⟩,⟨⟨(R u89 Z1281 89),(R (R Z7530 u34 34) u98 98),(R u89 Z1281 89),(R u89 Z1281 89)⟩,(R Z2318 u13 13),Z3613,Z5342⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5349,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),Z7544,(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,(R u77 Z2336 77),Z3644⟩,⟨⟨Z309,Z5711,Z309,Z309⟩,(R u32 Z1533 32),(R u116 Z2674 116),Z4056⟩,⟨⟨(R (R Z692 u10 10) u13 13),Z6416,(R (R Z692 u10 10) u13 13),(R (R Z692 u10 10) u13 13)⟩,(R u116 Z1850 116),(R Z2996 u114 114),Z4942⟩,⟨⟨(R (R Z1067 u17 17) u53 53),Z6951,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,(R (R Z2108 u33 33) u57 57),(R u48 (R u32 Z3284 32) 48),Z5056⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5375,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1360,(R (R Z7650 u34 34) u98 98),Z1360,Z1360⟩,(R u112 Z2377 112),Z3733⟩,⟨⟨Z377,Z5830,Z377,Z377⟩,(R u32 Z1579 32),(R u118 (R Z2781 u114 114) 118),Z4680⟩,⟨⟨(R Z775 u75 75),(R (R Z6538 u34 34) u98 98),(R Z775 u75 75),(R Z775 u75 75)⟩,(R u118 Z1953 118),(R Z3049 u115 115),Z4969⟩,⟨⟨(R u118 Z1131 118),Z7086,(R u118 Z1131 118),(R u118 Z1131 118)⟩,Z2193,Z3335,Z5106⟩⟩,⟨⟨⟨Z159,Z5467,Z159,Z159⟩,⟨(R u96 Z1444 96),(R (R Z7747 u34 34) u98 98),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2429 112),Z3828⟩,⟨⟨(R u74 Z504 74),Z6020,(R u74 Z504 74),(R u74 Z504 74)⟩,(R u32 Z1642 32),(R Z2838 u115 115),Z4820⟩,⟨⟨Z921,Z6600,Z921,Z921⟩,Z2009,Z3121,Z4994⟩,⟨⟨Z1181,(R (R (R Z7310 u34 34) u75 75) u98 98),Z1181,Z1181⟩,(R Z2241 u75 75),Z3454,Z5201⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5612,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u89 Z1503 89),Z7792,(R u89 Z1503 89),(R u89 Z1503 89)⟩,(R u112 Z2479 112),Z3870⟩,⟨⟨Z538,(R (R Z6130 u34 34) u98 98),Z538,Z538⟩,(R u96 Z1658 96),(R u113 Z2930 113),Z4925⟩,⟨⟨Z1018,(R (R Z6796 u34 34) u98 98),Z1018,Z1018⟩,Z2029,Z3211,Z5019⟩,⟨⟨Z1201,(R (R Z7491 u34 34) u98 98),Z1201,Z1201⟩,(R u112 Z2286 112),Z3522,Z5291⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5356,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1333 u10 10),(R (R Z7588 u34 34) u98 98),(R Z1333 u10 10),(R Z1333 u10 10)⟩,(R u77 Z2341 77),Z3651⟩,⟨⟨Z326,Z5727,Z326,Z326⟩,(R u96 Z1548 96),(R u116 (R (R Z2678 u114 114) u115 115) 116),Z4076⟩,⟨⟨(R u77 (R u74 Z702 74) 77),Z6448,(R u77 (R u74 Z702 74) 77),(R u77 (R u74 Z702 74) 77)⟩,(R Z1866 u98 98),Z3005,Z4947⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z6963,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,(R Z2134 u73 73),(R u112 (R u96 Z3310 96) 112),Z5073⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5380,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u89 Z1390 89),Z7659,(R u89 Z1390 89),(R u89 Z1390 89)⟩,(R u112 Z2388 112),Z3760⟩,⟨⟨Z385,Z5849,Z385,Z385⟩,(R u96 Z1600 96),(R u118 (R Z2786 u114 114) 118),Z4732⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z6556 u34 34) u98 98),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u118 Z1970 118),Z3075,Z4973⟩,⟨⟨(R u118 Z1140 118),(R (R Z7097 u34 34) u98 98),(R u118 Z1140 118),(R u118 Z1140 118)⟩,Z2205,Z3385,Z5138⟩⟩,⟨⟨⟨Z183,Z5543,Z183,Z183⟩,⟨(R u96 Z1451 96),(R (R Z7753 u34 34) u98 98),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2433 112),Z3852⟩,⟨⟨(R u74 (R Z508 u73 73) 74),(R (R Z6062 u34 34) u98 98),(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,(R u96 Z1646 96),(R Z2865 u52 52),Z4900⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z6628,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,Z2016,Z3141,Z4999⟩,⟨⟨Z1187,(R Z7335 u75 75),Z1187,Z1187⟩,(R u48 Z2248 48),Z3462,Z5212⟩⟩,⟨⟨⟨Z263,Z5665,Z263,Z263⟩,(R u89 (R u77 Z1509 77) 89),(R u112 Z2483 112),Z3875⟩,⟨⟨(R u74 Z605 74),Z6160,(R u74 Z605 74),(R u74 Z605 74)⟩,Z1765,(R u113 (R u89 Z2937 89) 113),Z4930⟩,⟨⟨Z1023,Z6820,Z1023,Z1023⟩,(R u112 Z2058 112),Z3236,Z5030⟩,⟨⟨(R u96 Z1235 96),Z7510,(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2301,Z3530,Z5319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5362,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u89 (R u74 Z1339 74) 89),(R (R Z7594 u34 34) u98 98),(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,(R u48 Z2352 48),Z3670⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z5741,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,(R u96 Z1558 96),(R u118 (R u113 Z2714 113) 118),Z4176⟩,⟨⟨(R u74 Z715 74),(R (R Z6456 u34 34) u98 98),(R u74 Z715 74),(R u74 Z715 74)⟩,(R (R Z1897 u33 33) u53 53),(R (R Z3020 u51 51) u57 57),Z4951⟩,⟨⟨Z1101,(R (R Z6994 u34 34) u98 98),Z1101,Z1101⟩,(R (R Z2162 u10 10) u34 34),Z3322,Z5078⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5403,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1411 u75 75),(R (R Z7737 u34 34) u98 98),(R Z1411 u75 75),(R Z1411 u75 75)⟩,(R u48 Z2403 48),Z3820⟩,⟨⟨Z405,Z5862,Z405,Z405⟩,(R u96 Z1604 96),Z2807,Z4751⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z6565 u34 34) u98 98),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z1983,(R u116 Z3087 116),Z4978⟩,⟨⟨Z1160,(R (R Z7129 u34 34) u98 98),Z1160,Z1160⟩,Z2226,Z3425,Z5189⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5548,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u96 Z1458 96),(R (R Z7766 u34 34) u98 98),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2437 112),Z3857⟩,⟨⟨Z518,Z6074,Z518,Z518⟩,(R u96 Z1650 96),(R u116 Z2873 116),Z4907⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z6700,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,Z2021,Z3156,Z5004⟩,⟨⟨Z1193,(R (R (R Z7358 u34 34) u75 75) u98 98),Z1193,Z1193⟩,(R u112 Z2269 112),Z3500,Z5258⟩⟩,⟨⟨⟨Z289,Z5671,Z289,Z289⟩,Z1519,(R u113 Z2515 113),Z3880⟩,⟨⟨(R u77 Z648 77),(R Z6288 u75 75),(R u77 Z648 77),(R u77 Z648 77)⟩,Z1796,Z2959,Z4934⟩,⟨⟨Z1029,(R (R Z6844 u34 34) u98 98),Z1029,Z1029⟩,(R u112 Z2067 112),Z3258,Z5035⟩,⟨⟨(R u96 Z1242 96),(R (R Z7524 u34 34) u98 98),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2309,Z3589,Z5332⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5367,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u89 (R u74 Z1343 74) 89),(R (R Z7644 u34 34) u98 98),(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,(R u48 Z2362 48),Z3704⟩,⟨⟨Z353,Z5785,Z353,Z353⟩,Z1572,(R u113 Z2724 113),Z4512⟩,⟨⟨(R Z747 u13 13),Z6480,(R Z747 u13 13),(R Z747 u13 13)⟩,(R Z1922 u69 69),Z3035,Z4960⟩,⟨⟨(R u118 Z1125 118),(R (R Z7000 u34 34) u98 98),(R u118 Z1125 118),(R u118 Z1125 118)⟩,(R u74 Z2172 74),Z3327,Z5086⟩⟩,⟨⟨⟨Z153,Z5417,Z153,Z153⟩,⟨(R u32 Z1426 32),(R (R Z7741 u34 34) u98 98),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u48 Z2408 48),Z3824⟩,⟨⟨(R u74 Z500 74),Z5872,(R u74 Z500 74),(R u74 Z500 74)⟩,(R u96 Z1608 96),Z2833,Z4775⟩,⟨⟨(R u50 Z902 50),Z6572,(R u50 Z902 50),(R u50 Z902 50)⟩,Z1993,Z3105,Z4985⟩,⟨⟨Z1167,(R (R Z7135 u34 34) u98 98),Z1167,Z1167⟩,(R Z2237 u75 75),Z3434,Z5196⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5588,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u89 (R u77 Z1498 77) 89),Z7773,(R u89 (R u77 Z1498 77) 89),(R u89 (R u77 Z1498 77) 89)⟩,(R u112 Z2474 112),Z3863⟩,⟨⟨Z525,Z6116,Z525,Z525⟩,(R u96 Z1654 96),(R u113 Z2921 113),Z4921⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R Z6765 u75 75),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,Z2025,(R Z3184 u54 54),Z5015⟩,⟨⟨Z1197,(R Z7366 u75 75),Z1197,Z1197⟩,(R u112 Z2279 112),Z3506,Z5272⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5704,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u32 Z1523 32),(R u50 (R u49 Z2531 49) 50),Z3885⟩,⟨⟨(R u77 (R (R Z666 u69 69) u73 73) 77),(R (R Z6364 u34 34) u98 98),(R u77 (R (R Z666 u69 69) u73 73) 77),(R u77 (R (R Z666 u69 69) u73 73) 77)⟩,(R (R Z1817 u67 67) u115 115),Z2985,Z4938⟩,⟨⟨Z1036,(R (R Z6891 u34 34) u98 98),Z1036,Z1036⟩,(R u112 Z2074 112),Z3264,Z5046⟩,⟨⟨(R u89 Z1284 89),Z7531,(R u89 Z1284 89),(R u89 Z1284 89)⟩,(R u77 Z2328 77),Z3614,Z5344⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18619 ok18619)
