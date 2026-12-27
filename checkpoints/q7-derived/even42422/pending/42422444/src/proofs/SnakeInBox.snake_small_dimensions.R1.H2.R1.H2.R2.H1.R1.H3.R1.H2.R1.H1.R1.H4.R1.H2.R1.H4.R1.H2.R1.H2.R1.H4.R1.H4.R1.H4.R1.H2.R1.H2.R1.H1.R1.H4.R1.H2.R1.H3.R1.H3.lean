import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s32858 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3309863) (lf 1106053) (lf 1106053)) (node (lf 22542605918217) (lf 8043699237328807100446) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527527676485877768) (lf 882794047985975322) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1892581) (lf 1125991174495322134) (lf 1892581) (lf 1892581))) (node (node (lf 42334217805837) (lf 3514795) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745419407) (lf 9372026947921477763116) (lf 11745419407) (lf 11745419407)) (node (lf 14027448519) (lf 1157552661676752978) (lf 14027448519) (lf 14027448519)) (node (lf 17114734767) (lf 8560235090792355086362) (lf 17114734767) (lf 17114734767))) (node (node (lf 221207) (lf 1080971123556745246) (lf 221207) (lf 221207)) (node (lf 12416639129) (lf 8043708269816829296716) (lf 12416639129) (lf 12416639129)) (node (lf 16443449557) (lf 9224470989938833129480) (lf 16443449557) (lf 16443449557)) (node (lf 140204444672215) (lf 8560235114981610897478) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10478164998020239958028) (lf 9371864807339775852568) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 499761) (lf 1157532865769537548) (lf 499761) (lf 499761)) (node (lf 138003407855819) (lf 9224065669270903930894) (lf 138003407855819) (lf 138003407855819)) (lf 14093889002893577273406))) (node (node (node (lf 13221798021) (lf 3375425) (lf 13221798021) (lf 13221798021)) (node (lf 128104984289445) (lf 9372080983420424912926) (lf 128104984289445) (lf 128104984289445)) (node (lf 7969930299079227113608) (lf 1107974029354909722) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1892551) (lf 1098989367538040854) (lf 1892551) (lf 1892551))) (node (node (lf 112711552835717) (lf 3309933) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879653521) (lf 8043618185729653817398) (lf 11879653521) (lf 11879653521)) (node (lf 5436448841) (lf 6051171642093026263048) (lf 5436448841) (lf 5436448841)) (node (lf 1153054011328954544) (lf 7748515306650433257508) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 116560313385092) (lf 6862891436130552741904) (lf 116560313385092) (lf 116560313385092)) (node (lf 1564859) (lf 9372026966613175435342) (lf 1564859) (lf 1564859)) (node (lf 135804250415315) (lf 7453178237092054122508) (lf 135804250415315) (lf 135804250415315)) (node (lf 113643749955258445950812216) (lf 9224416987425234813010) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 86441664369572614550798358) (lf 9371765730346996776988) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 2105505) (lf 1157516373229092878) (lf 2105505) (lf 2105505)) (node (lf 14832853205) (lf 7453367389375915655182) (lf 14832853205) (lf 14832853205)) (lf 3187075))) (node (node (node (lf 92918464454791) (lf 3260743) (lf 92918464454791) (lf 92918464454791)) (node (lf 102266259734666) (lf 7896107275837910876200) (lf 102266259734666) (lf 102266259734666)) (node (lf 120410416439435) (lf 891803996489564198) (lf 120410416439435) (lf 120410416439435)) (node (lf 132506789388457) (lf 7453223280784909303834) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 96216999387275) (lf 3277175) (lf 96216999387275) (lf 96216999387275)) (node (lf 12685058213) (lf 9372080996614564446262) (lf 12685058213) (lf 12685058213)) (node (lf 63227757764691) (lf 6125012661583527231496) (lf 63227757764691) (lf 63227757764691)) (node (lf 68727329169461) (lf 8560235096289913225252) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10330573028833030774792) (lf 7896026197850478526480) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12685107381) (lf 9372081016405773746266) (lf 12685107381) (lf 12685107381)) (node (lf 8120901717) (lf 7453376395475658784780) (lf 8120901717) (lf 8120901717)) (lf 68727732068411)) (node (node (lf 1351717) (lf 9150566931048665137180) (lf 1351717) (lf 1351717)) (node (lf 125908377247941) (lf 1125988427059118094) (lf 125908377247941) (lf 125908377247941)) (node (lf 8523603999) (lf 9076743918260092289038) (lf 8523603999) (lf 8523603999)) (lf 3211535))) (node (node (node (lf 7379454317793767399558) (lf 3277139) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 103915460010125) (lf 9150566937645734903848) (lf 103915460010125) (lf 103915460010125)) (node (lf 112713566560397) (lf 945864784204152902) (lf 112713566560397) (lf 112713566560397)) (node (lf 8255266891) (lf 7748515301152875118618) (lf 8255266891) (lf 8255266891))) (node (node (lf 44531361882121) (lf 3441021) (lf 44531361882121) (lf 44531361882121)) (node (lf 16577405111) (lf 9150666026733141884986) (lf 16577405111) (lf 16577405111)) (node (lf 51132995625029) (lf 9076536749378697986056) (lf 51132995625029) (lf 51132995625029)) (node (lf 1135043461982617780) (lf 9076897053841562697766) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 102815008792731) (lf 7526974227183351070744) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228243487) (lf 1157533965012746248) (lf 4228243487) (lf 4228243487)) (node (lf 67626206978075) (lf 882783596853772302) (lf 67626206978075) (lf 67626206978075)) (lf 2072701)) (node (node (lf 30239724216359) (lf 7527091324072197799966) (lf 30239724216359) (lf 30239724216359)) (node (lf 127008023060679) (lf 111059332055062) (lf 127008023060679) (lf 127008023060679)) (node (lf 1827033) (lf 747687700647411734) (lf 1827033) (lf 1827033)) (lf 3391773)))) (node (node (node (node (lf 1597575) (lf 3522857) (lf 1597575) (lf 1597575)) (node (lf 89464347826477860678582280) (lf 8043708244528061857822) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128106595147973) (lf 909815645750247450) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443580645) (lf 1044942872669356054) (lf 16443580645) (lf 16443580645))) (node (node (lf 1207006484530167821) (lf 3228003) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 3288702993) (lf 9371765740242601426990) (lf 3288702993) (lf 3288702993)) (node (lf 13893198023) (lf 1157560358258262098) (lf 13893198023) (lf 13893198023)) (node (lf 15503843503) (lf 9003056027753991962650) (lf 15503843503) (lf 15503843503))) (node (node (lf 12147990681) (lf 981891933230809140) (lf 12147990681) (lf 12147990681)) (node (lf 16711622837) (lf 9371927886321861476428) (lf 16711622837) (lf 16711622837)) (node (lf 1761367) (lf 7453124193896525578252) (lf 1761367) (lf 1761367)) (node (lf 140204310192311) (lf 9076843028238220197958) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14832345229) (lf 6862900449926877265948) (lf 14832345229) (lf 14832345229)) (node (lf 1564849) (lf 1157559254048997388) (lf 1564849) (lf 1564849)) (node (lf 9224371956933029675210) (lf 8560027918612425900046) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 17114783967))) (node (node (node (lf 11208351879) (lf 3506497) (lf 11208351879) (lf 11208351879)) (node (lf 128104984289417) (lf 7896026211044618059816) (lf 128104984289417) (lf 128104984289417)) (node (lf 8560262142083443753096) (lf 747687708901818404) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15503777959) (lf 1098993765584617494) (lf 15503777959) (lf 15503777959))) (node (node (lf 7527046280383705464964) (lf 3457393) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12483739828) (lf 9371846809433940754486) (lf 12483739828) (lf 12483739828)) (node (lf 7583965201) (lf 9002650693891923230728) (lf 7583965201) (lf 7583965201)) (node (lf 8255365235) (lf 9224254832549881741348) (lf 8255365235) (lf 8255365235))) (node (node (lf 5838675991) (lf 6346391609265000529936) (lf 5838675991) (lf 5838675991)) (node (lf 16845889723) (lf 9372081013107238862932) (lf 16845889723) (lf 16845889723)) (node (lf 135804116164807) (lf 9076491715581447454732) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775456441) (lf 9224471042715391262824) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 999903581619609754) (lf 8043618171436002656284) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1663171) (lf 891790800202547214) (lf 1663171) (lf 1663171)) (node (lf 14832804045) (lf 7453376396575170412558) (lf 14832804045) (lf 14832804045)) (lf 3350935))) (node (node (node (lf 110512261111943) (lf 3457353) (lf 110512261111943) (lf 110512261111943)) (node (lf 12483674250) (lf 8043699242826365239336) (lf 12483674250) (lf 12483674250)) (node (lf 981896882577490058) (lf 1044926383820439590) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 136905372803273) (lf 9076536759274302636058) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 113809185431687) (lf 3424633) (lf 113809185431687) (lf 113809185431687)) (node (lf 16443154597) (lf 7600977394952135344186) (lf 16443154597) (lf 16443154597)) (node (lf 63228026216531) (lf 7748326140072920563720) (lf 63228026216531) (lf 63228026216531)) (node (lf 13724936101522781667380) (lf 9003056033251550101540) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 1269787) (lf 8043618164838932889616) (lf 1269787) (lf 1269787)) (node (lf 12685058221) (lf 9372081032898448162936) (lf 12685058221) (lf 12685058221)) (node (lf 8120901657) (lf 9076689873965052117004) (lf 8120901657) (lf 8120901657)) (lf 69827243499579)) (node (node (lf 160532187643941) (lf 9372080982320913285148) (lf 160532187643941) (lf 160532187643941)) (node (lf 7822338331541218279556) (lf 141297579147286) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14967070879) (lf 9224470993237368012814) (lf 14967070879) (lf 14967070879)) (lf 3440913))) (node (node (node (lf 1155211) (lf 3490133) (lf 1155211) (lf 1155211)) (node (lf 11879702695) (lf 9372026945722454507560) (lf 11879702695) (lf 11879702695)) (node (lf 8117504253868195217548) (lf 1098987171535028294) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389484589) (lf 9224254827052323602458) (lf 8389484589) (lf 8389484589))) (node (node (lf 82209907429036952849055752) (lf 3473791) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16577388711) (lf 9372062984415078187066) (lf 16577388711) (lf 16577388711)) (node (lf 12544308438262711230546) (lf 8560036922513145774088) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2023543) (lf 7748524331441874059332) (lf 2023543) (lf 2023543))) (node (node (lf 837756402579759242) (lf 7526983234382605828120) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12819325103) (lf 1044923633363648520) (lf 12819325103) (lf 12819325103)) (node (lf 67626072694811) (lf 1044913185855029262) (lf 67626072694811) (lf 67626072694811)) (lf 8389615677)) (node (node (lf 161631833538599) (lf 9297978755151535980574) (lf 161631833538599) (lf 161631833538599)) (node (lf 7896134315035445444742) (lf 115457378631702) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1810649) (lf 945846087204503574) (lf 1810649) (lf 1810649)) (lf 3522845)))) (node (node (node (node (lf 1122437) (lf 3391797) (lf 1122437) (lf 1122437)) (node (lf 92919941079177) (lf 9298122870339612098590) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107668906183) (lf 945840592800858138) (lf 128107668906183) (lf 128107668906183)) (node (lf 16443547813) (lf 909835981346619414) (lf 16443547813) (lf 16443547813))) (node (node (lf 112710479093899) (lf 3178857) (lf 112710479093899) (lf 112710479093899)) (node (lf 7583703057) (lf 9371909855430677545006) (lf 7583703057) (lf 7583703057)) (node (lf 14966972615) (lf 1157562558757945448) (lf 14966972615) (lf 14966972615)) (node (lf 131956832059566) (lf 9224470999834437779482) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 14295670937) (lf 981896882039767116) (lf 14295670937) (lf 14295670937)) (node (lf 1531963) (lf 9372062994310682837068) (lf 1531963) (lf 1531963)) (node (lf 47834326425623) (lf 882782497342144524) (lf 47834326425623) (lf 47834326425623)) (node (lf 1144050661371592886) (lf 9002956974950468698186) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 34636696870935) (lf 9297870667660967264284) (lf 34636696870935) (lf 34636696870935)) (node (lf 1548465) (lf 141296773808142) (lf 1548465) (lf 1548465)) (node (lf 9224362949183415074970) (lf 7231871352502177021966) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 1056895))) (node (node (node (lf 1122313) (lf 3195205) (lf 1122313) (lf 1122313)) (node (lf 8560081976655523119240) (lf 7379535391378320605224) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12175328519692063703115) (lf 1157536165915082788) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 62129453998121) (lf 1108013059601661974) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1171471) (lf 3178869) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 8855401025763917086774) (lf 1482805) (lf 1482805)) (node (lf 14027448465) (lf 882780298318888968) (lf 14027448465) (lf 14027448465)) (node (lf 68727597867123) (lf 9002902910864219226148) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3691241495) (lf 8855148803294062952464) (lf 3691241495) (lf 3691241495)) (node (lf 16845856923) (lf 9372026971011221946454) (lf 16845856923) (lf 16845856923)) (node (lf 1108007568621101266) (lf 7748371178268217606156) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 9445854497302006923448)) (node (node (lf 270367) (lf 9371783744745506291740) (lf 270367) (lf 270367)) (node (lf 1459212463857270853) (lf 945844441963970574) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14832738461) (lf 9076689875064563744782) (lf 14832738461) (lf 14832738461)) (lf 3514795))) (node (node (node (lf 92919001391241) (lf 3195211) (lf 92919001391241) (lf 92919001391241)) (node (lf 3020201997) (lf 8855364989270316662824) (lf 3020201997) (lf 3020201997)) (node (lf 42336231399437) (lf 1157562554328760358) (lf 42336231399437) (lf 42336231399437)) (node (lf 9150666052579048063176) (lf 7453232287984164061210) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 113811198697607) (lf 3539321) (lf 113811198697607) (lf 113811198697607)) (node (lf 16443154597) (lf 7896134307331279798330) (lf 16443154597) (lf 16443154597)) (node (lf 12470512453668972429395) (lf 9224065665972369047560) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 136905641205973) (lf 9224480012531250675748) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 3959660571) (lf 8043699229632225706000) (lf 3959660571) (lf 3959660571)) (node (lf 16980091053) (lf 1157502079175065608) (lf 16980091053) (lf 16980091053)) (node (lf 14564384921) (lf 8560235083095773691916) (lf 14564384921) (lf 14564384921)) (lf 114248065300118170422165562)) (node (node (lf 125905692598437) (lf 9150341752166807830558) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630279) (lf 91270269943830) (lf 1630279) (lf 1630279)) (node (lf 17114587343) (lf 882790193923571734) (lf 17114587343) (lf 17114587343)) (lf 3277079))) (node (node (node (lf 13624270987) (lf 3539287) (lf 13624270987) (lf 13624270987)) (node (lf 11879702671) (lf 9371765739143089799212) (lf 11879702671) (lf 11879702671)) (node (lf 990906280989720716) (lf 1157562556476244038) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 7583932461) (lf 9002902905366661087258) (lf 7583932461) (lf 7583932461))) (node (node (lf 114908697059465) (lf 918841536031588368) (lf 114908697059465) (lf 114908697059465)) (node (lf 8120639543) (lf 8855401035659521736776) (lf 8120639543) (lf 8120639543)) (node (lf 14564368595) (lf 7748524298456525225992) (lf 14564368595) (lf 14564368595)) (node (lf 69827109511223) (lf 9002956971651933814852) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 981886983952621706) (lf 7895963151853741735960) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12819292319) (lf 1157503178955145228) (lf 12819292319) (lf 12819292319)) (node (lf 138003542139091) (lf 6051225688587089690638) (lf 138003542139091) (lf 138003542139091)) (lf 1153060609606975708)) (node (node (lf 100617059360903) (lf 7896044219945569435678) (lf 100617059360903) (lf 100617059360903)) (node (lf 1646665) (lf 141303619682326) (lf 1646665) (lf 1646665)) (node (lf 1777873) (lf 1125990074983677974) (lf 1777873) (lf 1777873)) (lf 3195173)))) (node (node (node (node (lf 11074117765) (lf 3522871) (lf 11074117765) (lf 11074117765)) (node (lf 101716168335497) (lf 9371927861033094037534) (lf 101716168335497) (lf 101716168335497)) (node (lf 128106595131529) (lf 1098962979258638362) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577798375) (lf 1107994367903711254) (lf 16577798375) (lf 16577798375))) (node (node (lf 112710479126669) (lf 3178861) (lf 112710479126669) (lf 112710479126669)) (node (lf 16174686383) (lf 8043618184630142189620) (lf 16174686383) (lf 16174686383)) (node (lf 8191291231262545068174) (lf 5682227753418909384712) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577380161131920359472) (lf 7453232293481722200100) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 14295670917) (lf 5829855753602429288464) (lf 14295670917) (lf 14295670917)) (node (lf 1548475) (lf 9371909873022863589454) (lf 1548475) (lf 1548475)) (node (lf 65426780905495) (lf 1044912086343401484) (lf 65426780905495) (lf 65426780905495)) (node (lf 66528440393833) (lf 9224416983027188301898) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 52231030431771) (lf 6715398554930970476572) (lf 52231030431771) (lf 52231030431771)) (node (lf 1515681) (lf 1157515273717448718) (lf 1515681) (lf 1515681)) (node (lf 8389369941) (lf 8560036925811680657422) (lf 8389369941) (lf 8389369941)) (lf 2105599))) (node (node (node (lf 40134926082057) (lf 3342661) (lf 40134926082057) (lf 40134926082057)) (node (lf 12550791341) (lf 9150422822457658785832) (lf 12550791341) (lf 12550791341)) (node (lf 1486246157188972619) (lf 1157560355171254308) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1621361843598065704) (lf 1126035154961088534) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 43433863667727) (lf 3342709) (lf 43433863667727) (lf 43433863667727)) (node (lf 11363716799950966136868) (lf 9150666024534118629430) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16174948553) (lf 1044909887320145928) (lf 16174948553) (lf 16174948553)) (node (lf 64329148440629) (lf 8560199067492894195748) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 10256777044239291973655) (lf 9297915697060171284496) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 8389107765) (lf 9298239996915272777818) (lf 8389107765) (lf 8389107765)) (node (lf 5973401685) (lf 7231871351402665394188) (lf 5973401685) (lf 5973401685)) (lf 69827377979499)) (node (node (lf 1319071) (lf 9371864809538799108124) (lf 1319071) (lf 1319071)) (node (lf 117111747322053) (lf 1157559254183215118) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376054863) (lf 9076707889463073259534) (lf 6376054863) (lf 6376054863)) (lf 3293449))) (node (node (node (lf 6198790635083801870468) (lf 3342667) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12684992677) (lf 8855401018067335692328) (lf 12684992677) (lf 12684992677)) (node (lf 5167947789) (lf 1157559257807093828) (lf 5167947789) (lf 5167947789)) (node (lf 9150666052579047833768) (lf 9076545766473557393434) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 7600842271574581174410) (lf 3277179) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 34638307581975) (lf 8855419042361449857082) (lf 34638307581975) (lf 34638307581975)) (node (lf 119860996235458) (lf 7453223270889304653832) (lf 119860996235458) (lf 119860996235458)) (node (lf 139104664461493) (lf 7748542329347709157414) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 6107160603) (lf 9372026932528314974224) (lf 6107160603) (lf 6107160603)) (node (lf 4228341807) (lf 725164211529007112) (lf 4228341807) (lf 4228341807)) (node (lf 16711885001) (lf 9224479999337111142412) (lf 16711885001) (lf 16711885001)) (lf 139654890217690)) (node (node (lf 1026915284316102788) (lf 8043564129339985739806) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 179226167279687) (lf 108862456250390) (lf 179226167279687) (lf 179226167279687)) (node (lf 761937) (lf 1044919782924828694) (lf 761937) (lf 761937)) (lf 3473689))) (node (node (node (lf 1155085) (lf 3408225) (lf 1155085) (lf 1155085)) (node (lf 12819226767) (lf 8043699245025388494892) (lf 12819226767) (lf 12819226767)) (node (lf 43435743043599) (lf 1157560357721391178) (lf 43435743043599) (lf 43435743043599)) (node (lf 1639371844128178220) (lf 8560199061995336056858) (lf 1639371844128178220) (lf 1639371844128178220))) (node (node (lf 7674566190327676371080) (lf 878304192522305566) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8120639529) (lf 9298239987019668127816) (lf 8120639529) (lf 8120639529)) (node (lf 134704470319301) (lf 9002956938666584981512) (lf 134704470319301) (lf 134704470319301)) (node (lf 13798732086666477846614) (lf 7748542346939895201862) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 10478020867438799962124) (lf 7527109335172172431384) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 17114325151) (lf 1157509776025010188) (lf 17114325151) (lf 17114325151)) (node (lf 138003676356819) (lf 7748326143371455447054) (lf 138003676356819) (lf 138003676356819)) (lf 2089087)) (node (node (lf 1035927981531652230) (lf 9297996769550045495326) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 40136939708425) (lf 1157515274522755098) (lf 40136939708425) (lf 40136939708425)) (node (lf 1712289) (lf 945847186716147734) (lf 1712289) (lf 1712289)) (lf 3326245))))) (node (node (node (node (node (lf 1138821) (lf 3326247) (lf 1138821) (lf 1138821)) (node (lf 57727112241189) (lf 9150503881753393463326) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527527676485861384) (lf 882790198017556506) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1876163) (lf 891820483057057814) (lf 1876163) (lf 1876163))) (node (node (lf 1206988891270283277) (lf 3539297) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 3288719405) (lf 9372080991117006307372) (lf 3288719405) (lf 3288719405)) (node (lf 114912858267791) (lf 1157559258746617938) (lf 114912858267791) (lf 114912858267791)) (node (lf 16174932143) (lf 9002956948562189631514) (lf 16174932143) (lf 16174932143))) (node (node (lf 679959) (lf 1135014319085289502) (lf 679959) (lf 679959)) (node (lf 16711622839) (lf 9371900864724097204300) (lf 16711622839) (lf 16711622839)) (node (lf 14832804037) (lf 9224479997138087886856) (lf 14832804037) (lf 14832804037)) (node (lf 140204444672183) (lf 9002956972751445442630) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10537361549) (lf 9372026936926361485336) (lf 10537361549) (lf 10537361549)) (node (lf 466993) (lf 1157533965281181708) (lf 466993) (lf 466993)) (node (lf 120410684874907) (lf 7305649321597894688782) (lf 120410684874907) (lf 120410684874907)) (lf 17114816759))) (node (node (node (lf 9597689991) (lf 3408193) (lf 9597689991) (lf 9597689991)) (node (lf 101716168319113) (lf 6862963506918730334248) (lf 101716168319113) (lf 101716168319113)) (node (lf 8560226109437932765320) (lf 1157560354500165658) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1892519) (lf 1107996566926999574) (lf 1892519) (lf 1892519))) (node (node (lf 112711552966797) (lf 3342701) (lf 112711552966797) (lf 112711552966797)) (node (lf 16174686377) (lf 9371783759039157452854) (lf 16174686377) (lf 16174686377)) (node (lf 7583965261) (lf 7231763262812585050120) (lf 7583965261) (lf 7583965261)) (node (lf 7986913395) (lf 8560172045895129923620) (lf 7986913395) (lf 7986913395))) (node (node (lf 116560313417860) (lf 7526974222785304559632) (lf 116560313417860) (lf 116560313417860)) (node (lf 12819325083) (lf 9372081009808703979598) (lf 12819325083) (lf 12819325083)) (node (lf 135804250415303) (lf 7748326142271943819276) (lf 135804250415303) (lf 135804250415303)) (node (lf 113643749955258445145505848) (lf 9076897078030818508882) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 86441664369572614550798350) (lf 7527109337371195686940) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 9445588753034933305504) (lf 1157532865903755278) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832853197) (lf 8560172033800502018062) (lf 14832853197) (lf 14832853197)) (lf 3219847))) (node (node (node (lf 110510650499207) (lf 3293511) (lf 110510650499207) (lf 110510650499207)) (node (lf 12483674284) (lf 8043681228427855724584) (lf 12483674284) (lf 12483674284)) (node (lf 981897982156300482) (lf 1157533967026012198) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 136904835899593) (lf 7748371185964799000602) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 113809185431691) (lf 3309943) (lf 113809185431691) (lf 113809185431691)) (node (lf 1548469) (lf 8043681238323460374586) (lf 1548469) (lf 1548469)) (node (lf 5839167571) (lf 7231817306008113594376) (lf 5839167571) (lf 5839167571)) (node (lf 13724936103172250681428) (lf 9002956954059747770404) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 12416393353) (lf 9150404794865009737744) (lf 12416393353) (lf 12416393353)) (node (lf 12685107373) (lf 9298276037806919712880) (lf 12685107373) (lf 12685107373)) (node (lf 5973385241) (lf 7748524300655548481548) (lf 5973385241) (lf 5973385241)) (lf 68727731871803)) (node (node (lf 29140078370853) (lf 9298140883638609985564) (lf 29140078370853) (lf 29140078370853)) (node (lf 117111747289221) (lf 1125977980826238990) (lf 117111747289221) (lf 117111747289221)) (node (lf 14967070935) (lf 9224317870850037137422) (lf 14967070935) (lf 14967070935)) (lf 3293455))) (node (node (node (lf 7379454317793767399556) (lf 3293523) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 846773498580074636) (lf 9298140890235679752232) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 121509793849485) (lf 1157540566243360838) (lf 121509793849485) (lf 121509793849485)) (node (lf 8389533803) (lf 8560172040397571784730) (lf 8389533803) (lf 8389533803))) (node (node (lf 44533509398537) (lf 3506557) (lf 44533509398537) (lf 44533509398537)) (node (lf 135802102669479) (lf 9298239979323086733370) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327135158341) (lf 9224110701968642834440) (lf 64327135158341) (lf 64327135158341)) (node (lf 1117027413064843444) (lf 9224471006431507546150) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 102814874558603) (lf 8043483061248158040088) (lf 102814874558603) (lf 102814874558603)) (node (lf 8523341871) (lf 1157536164036034568) (lf 8523341871) (lf 8523341871)) (node (lf 67626341195803) (lf 891790796242731022) (lf 67626341195803) (lf 67626341195803)) (lf 8389615733)) (node (node (lf 1324087980348211239) (lf 7896026205547059920926) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 118210990497927) (lf 141300800765974) (lf 118210990497927) (lf 118210990497927)) (node (lf 1827025) (lf 882795691481792534) (lf 1827025) (lf 1827025)) (lf 3440925)))) (node (node (node (node (lf 1597579) (lf 3359023) (lf 1597579) (lf 1597579)) (node (lf 89464347826477860678565896) (lf 8855364983772758523934) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 110514274869385) (lf 1157536165243994138) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241477) (lf 1098986069003108374) (lf 15638241477) (lf 15638241477))) (node (node (lf 95117487743115) (lf 3260771) (lf 95117487743115) (lf 95117487743115)) (node (lf 7583703085) (lf 8043618181331607306286) (lf 7583703085) (lf 7583703085)) (node (lf 113813078204559) (lf 1157562557281550418) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114456239) (lf 9076843004048964386842) (lf 17114456239) (lf 17114456239))) (node (node (lf 14295474329) (lf 1144021519950659638) (lf 14295474329) (lf 14295474329)) (node (lf 12416524441) (lf 9298239989218691383372) (lf 12416524441) (lf 12416524441)) (node (lf 48934106488855) (lf 8559928838321111941132) (lf 48934106488855) (lf 48934106488855)) (node (lf 135805189939383) (lf 9224471024023693590598) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 14832607389) (lf 7526983236581629083676) (lf 14832607389) (lf 14832607389)) (node (lf 1564833) (lf 1157560353560641548) (lf 1564833) (lf 1564833)) (node (lf 8191345281055680184474) (lf 9002749776382260445198) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 17114783935))) (node (node (node (lf 13355835527) (lf 3522881) (lf 13355835527) (lf 13355835527)) (node (lf 128105521160329) (lf 8855256902879259574312) (lf 128105521160329) (lf 128105521160329)) (node (lf 1663051) (lf 1157516374705487908) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 1108000964973576214) (lf 1908841) (lf 1908841))) (node (node (lf 7527046286980976582794) (lf 3482023) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1491124) (lf 7896125297933001785398) (lf 1491124) (lf 1491124)) (node (lf 14027448525) (lf 9224011622776840503304) (lf 14027448525) (lf 14027448525)) (node (lf 7986896979) (lf 7453376408669798318116) (lf 7986896979) (lf 7986896979))) (node (node (lf 30238650343447) (lf 6862900443329807499280) (lf 30238650343447) (lf 30238650343447)) (node (lf 1532059) (lf 9150566962934502342742) (lf 1532059) (lf 1532059)) (node (lf 135804653068487) (lf 9224065668171392303116) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905775325369) (lf 9224480056511715786868) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 8191210140627843104910) (lf 8855274910680699322396) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1728707) (lf 1157533965415399438) (lf 1728707) (lf 1728707)) (node (lf 16980353237) (lf 7748524301755060109326) (lf 16980353237) (lf 16980353237)) (lf 3416479))) (node (node (node (lf 92918464454789) (lf 3490121) (lf 92918464454789) (lf 92918464454789)) (node (lf 1417261) (lf 9298077839840896450600) (lf 1417261) (lf 1417261)) (node (lf 981897982089117834) (lf 1157552658723962918) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136905372803241) (lf 9224110711864247484442) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 113811198713999) (lf 3449251) (lf 113811198713999) (lf 113811198713999)) (node (lf 2007221) (lf 8043699252721969889338) (lf 2007221) (lf 2007221)) (node (lf 6107619411) (lf 8559982879317617229832) (lf 6107619411) (lf 6107619411)) (node (lf 13724936103172250435636) (lf 9076843009546522525732) (lf 13724936103172250435636) (lf 13724936103172250435636))) (node (node (lf 2080612379) (lf 9150485859658302554128) (lf 2080612379) (lf 2080612379)) (node (lf 12685058205) (lf 88521021857818) (lf 12685058205) (lf 12685058205)) (node (lf 14564384981) (lf 9224263826554996965388) (lf 14564384981) (lf 14564384981)) (lf 67627683373115)) (node (node (lf 160532187676709) (lf 6715371534432717832222) (lf 160532187676709) (lf 160532187676709)) (node (lf 8412634141899923931268) (lf 90170758299670) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14967038159) (lf 9224480000436622770190) (lf 14967038159) (lf 14967038159)) (lf 3457297))) (node (node (node (lf 13624254603) (lf 3359063) (lf 13624254603) (lf 13624254603)) (node (lf 11879702671) (lf 9372062974519473537064) (lf 11879702671) (lf 11879702671)) (node (lf 936861435992506508) (lf 1157559257941311558) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7181279277) (lf 7453376403172240179226) (lf 7181279277) (lf 7181279277))) (node (node (lf 79724190736521) (lf 3506559) (lf 79724190736521) (lf 79724190736521)) (node (lf 1107989974287311014) (lf 9371864833728054919240) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 12544308438262711230532) (lf 9224119709167897591816) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 66528440377431) (lf 7748542345840383574084) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 981871590655615114) (lf 8043492068447412797464) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12819325087) (lf 1157552656710696968) (lf 12819325087) (lf 12819325087)) (node (lf 67626072629275) (lf 1098956382188781582) (lf 67626072629275) (lf 67626072629275)) (lf 8389566557)) (node (node (lf 100617059377319) (lf 9371765731446508404766) (lf 100617059377319) (lf 100617059377319)) (node (lf 8486430125394151096454) (lf 141301337702422) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1810641) (lf 1044925280483049494) (lf 1810641) (lf 1810641)) (lf 3359007)))) (node (node (node (node (lf 11074084997) (lf 3424565) (lf 11074084997) (lf 11074084997)) (node (lf 128104447402149) (lf 8855419026968287068190) (lf 128104447402149) (lf 128104447402149)) (node (lf 119310502125705) (lf 1157540563290570778) (lf 119310502125705) (lf 119310502125705)) (node (lf 15369543845) (lf 945864778902454294) (lf 15369543845) (lf 15369543845))) (node (node (lf 112711552835723) (lf 3211625) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879702701) (lf 9372062977818008420398) (lf 11879702701) (lf 11879702701)) (node (lf 122609439662223) (lf 1157560360539963508) (lf 122609439662223) (lf 122609439662223)) (node (lf 139654084542638) (lf 9224480007033692536858) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 12147990661) (lf 1144026468625399884) (lf 12147990661) (lf 12147990661)) (node (lf 67624059232283) (lf 9372081008709192351820) (lf 67624059232283) (lf 67624059232283)) (node (lf 65426781003799) (lf 891789696731103244) (lf 65426781003799) (lf 65426781003799)) (node (lf 1117028512710705334) (lf 9076743951245441122378) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 52228882915351) (lf 9371657643955939688476) (lf 52228882915351) (lf 52228882915351)) (node (lf 1548449) (lf 725164211931660302) (lf 1548449) (lf 1548449)) (node (lf 9224371956382669815962) (lf 7305658328797149446158) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1056893))) (node (node (node (lf 22541666230281) (lf 3227973) (lf 22541666230281) (lf 22541666230281)) (node (lf 8560118005452542083208) (lf 7527109343968265453608) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1486237360290627659) (lf 945846092506480676) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 66527500509225) (lf 1126027458379579414) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 25840603766799) (lf 3228021) (lf 25840603766799) (lf 25840603766799)) (node (lf 64325524299813) (lf 9150548930943806783542) (lf 64325524299813) (lf 64325524299813)) (node (lf 14027432137) (lf 891787497707847688) (lf 14027432137) (lf 14027432137)) (node (lf 66528306159701) (lf 9076689887159191650340) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5838725143) (lf 9297870661063897497616) (lf 5838725143) (lf 5838725143)) (node (lf 4094124061) (lf 9372062999808240975958) (lf 4094124061) (lf 4094124061)) (node (lf 1108004270019068102) (lf 9002749775282748817420) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 9445854496202495295672)) (node (node (lf 270365) (lf 7600977378459460927516) (lf 270365) (lf 270365)) (node (lf 178125984563269) (lf 1157540562485264398) (lf 178125984563269) (lf 178125984563269)) (node (lf 16980353181) (lf 9224263827654508593166) (lf 16980353181) (lf 16980353181)) (lf 3547567))) (node (node (node (lf 110511187435657) (lf 3244363) (lf 110511187435657) (lf 110511187435657)) (node (lf 4094009357) (lf 9150512894450206359592) (lf 4094009357) (lf 4094009357)) (node (lf 6241755211) (lf 1157533969039278148) (lf 6241755211) (lf 6241755211)) (node (lf 9150666052579048063144) (lf 7748380193164053757978) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 6420178585566483398790) (lf 3187075) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1499191) (lf 8043708259921224646714) (lf 1499191) (lf 1499191)) (node (lf 120410953392339) (lf 6125057697579801018376) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905641205941) (lf 7305793449980110340134) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 6107144219) (lf 9298077826646756917264) (lf 6107144219) (lf 6107144219)) (node (lf 16980091037) (lf 1157503178686709768) (lf 16980091037) (lf 16980091037)) (node (lf 14564368585) (lf 9002956940865608237068) (lf 14564368585) (lf 14564368585)) (lf 114248139087094465260372026)) (node (node (lf 125906229469349) (lf 7527046288075924013086) (lf 125906229469349) (lf 125906229469349)) (node (lf 47834058006599) (lf 91268122460182) (lf 47834058006599) (lf 47834058006599)) (node (lf 14966972575) (lf 891797393312530454) (lf 14966972575) (lf 14966972575)) (lf 3375385))) (node (node (node (lf 1269899) (lf 3359067) (lf 1269899) (lf 1269899)) (node (lf 12819226791) (lf 7527109346167288709164) (lf 12819226791) (lf 12819226791)) (node (lf 1695823) (lf 1157540566511796298) (lf 1695823) (lf 1695823)) (node (lf 8389238829) (lf 9076689881661633511450) (lf 8389238829) (lf 8389238829))) (node (node (lf 114910844559503) (lf 878288799225069596) (lf 114910844559503) (lf 114910844559503)) (node (lf 3825639449) (lf 9150548940839411433544) (lf 3825639449) (lf 3825639449)) (node (lf 121510330785989) (lf 7748542312855034740744) (lf 121510330785989) (lf 121510330785989)) (node (lf 66528440148023) (lf 9076743947946906239044) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1286173) (lf 7527046284777389129752) (lf 1286173) (lf 1286173)) (node (lf 17114325175) (lf 88520081457164) (lf 17114325175) (lf 17114325175)) (node (lf 121510733439131) (lf 6125012664882062114830) (lf 121510733439131) (lf 121510733439131)) (lf 1153060609606975676)) (node (node (lf 1035927981531660455) (lf 8043618172535514284062) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 44535120453701) (lf 141303753916438) (lf 44535120453701) (lf 44535120453701)) (node (lf 2105561) (lf 882796790993436694) (lf 2105561) (lf 2105561)) (lf 3227941)))) (node (node (node (node (lf 13221601413) (lf 3359035) (lf 13221601413) (lf 13221601413)) (node (lf 128105521160359) (lf 9298239963929923944478) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107132035209) (lf 1098966830100152346) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638257863) (lf 1126008766681628694) (lf 15638257863) (lf 15638257863))) (node (node (lf 112711552868493) (lf 3195245) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879686313) (lf 9371864822732938641460) (lf 11879686313) (lf 11879686313)) (node (lf 5436465229) (lf 7748263089678137262088) (lf 5436465229) (lf 5436465229)) (node (lf 16175145169) (lf 7748380198661611896868) (lf 16175145169) (lf 16175145169))) (node (node (lf 98966516727940) (lf 7526956208386795044880) (lf 98966516727940) (lf 98966516727940)) (node (lf 12685107355) (lf 8855419053356566134862) (lf 12685107355) (lf 12685107355)) (node (lf 103367511432038939215151126) (lf 6051225687487578062860) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528440393817) (lf 9076897073632771997770) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 34636696838159) (lf 6862972507520915324956) (lf 34636696838159) (lf 34636696838159)) (node (lf 2105529) (lf 747675606019481614) (lf 2105529) (lf 2105529)) (node (lf 6241820701) (lf 9002758783581515202574) (lf 6241820701) (lf 6241820701)) (lf 2105597))) (node (node (node (lf 1188989886728896521) (lf 3162439) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 11745468555) (lf 9297996775047603634216) (lf 11745468555) (lf 11745468555)) (node (lf 120410416455883) (lf 1125990077601628196) (lf 120410416455883) (lf 120410416455883)) (node (lf 136904835915977) (lf 6125057707475405668378) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1215997190170869775) (lf 3162487) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 12416622757) (lf 9372026953419035902006) (lf 12416622757) (lf 12416622757)) (node (lf 14027399313) (lf 1098953083653898248) (lf 14027399313) (lf 14027399313)) (node (lf 68727597867093) (lf 9002920925262728740900) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1253401) (lf 8043555114444149587984) (lf 1253401) (lf 1253401)) (node (lf 4094009373) (lf 9372026973210245202010) (lf 4094009373) (lf 4094009373)) (node (lf 8120901719) (lf 7305658327697637818380) (lf 8120901719) (lf 8120901719)) (lf 69827377979483)) (node (node (lf 1319069) (lf 8043708243428550230044) (lf 1319069) (lf 1319069)) (node (lf 125907840344261) (lf 1107974028549603342) (lf 125907840344261) (lf 125907840344261)) (node (lf 6376054815) (lf 9224281842053018107918) (lf 6376054815) (lf 6376054815)) (lf 3326217))) (node (node (node (lf 7379382255801213173892) (lf 3359055) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11611185293) (lf 9150548923247225389096) (lf 11611185293) (lf 11611185293)) (node (lf 114912724082885) (lf 1157560357318737988) (lf 114912724082885) (lf 114912724082885)) (node (lf 9150666052578913616040) (lf 9224119719063502241818) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 7600842271574581174406) (lf 3309947) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 65424633159703) (lf 9150566947541339553850) (lf 65424633159703) (lf 65424633159703)) (node (lf 119861130453186) (lf 7748371176069194350600) (lf 119861130453186) (lf 119861130453186)) (node (lf 134705544077493) (lf 9076707902657212792870) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 50031738740763) (lf 9372080975723843518480) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341791) (lf 1157516372826439688) (lf 4228341791) (lf 4228341791)) (node (lf 14564270233) (lf 693632409685639182) (lf 14564270233) (lf 14564270233)) (lf 139654890217658)) (node (node (lf 1026919682362613892) (lf 8855220868584682405918) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 179226167328839) (lf 141300532297750) (lf 179226167328839) (lf 179226167328839)) (node (lf 729169) (lf 1098962979258581014) (lf 729169) (lf 729169)) (lf 3490073))) (node (node (node (lf 24740957921293) (lf 3440993) (lf 24740957921293) (lf 24740957921293)) (node (lf 1564847) (lf 9298077842039919706156) (lf 1564847) (lf 1564847)) (node (lf 12322848423588720623630) (lf 1157562556744679498) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 1639378441197944876) (lf 9002920919765170602010) (lf 1639378441197944876) (lf 1639378441197944876))) (node (node (lf 7674638256168252850316) (lf 918841536971112478) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8120639513) (lf 9372026963314640552008) (lf 8120639513) (lf 8120639513)) (node (lf 14295916741) (lf 9076743914961557405704) (lf 14295916741) (lf 14295916741)) (node (lf 13798732086666477846582) (lf 9002920943954426413126) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 10478164982626875817996) (lf 8043618169236979400728) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 516157) (lf 1157515273583230988) (lf 516157) (lf 516157)) (node (lf 122610245066907) (lf 8559982882616152113166) (lf 122610245066907) (lf 122610245066907)) (lf 69827243728991)) (node (node (lf 1384489) (lf 9371783745845017919518) (lf 1384489) (lf 1384489)) (node (lf 57729259986953) (lf 747686059164614682) (lf 57729259986953) (lf 57729259986953)) (node (lf 9445732885817342951584) (lf 1044926379994693654) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3162407))))) (node (node (node (node (node (lf 1597573) (lf 3424553) (lf 1597573) (lf 1597573)) (node (lf 57727112241161) (lf 9298077834343338311710) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455614661) (lf 891801247240732698) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892547) (lf 909834881834975254) (lf 1892547) (lf 1892547))) (node (node (lf 1207006483456327693) (lf 3162467) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 3288719377) (lf 7896026214343152943150) (lf 3288719377) (lf 3288719377)) (node (lf 14027448463) (lf 1108000964973576225) (lf 14027448463) (lf 14027448463)) (node (lf 17114652879) (lf 9076743924857162055706) (lf 17114652879) (lf 17114652879))) (node (node (lf 679963) (lf 981891932425502760) (lf 679963) (lf 679963)) (node (lf 12416622761) (lf 8855419052257054507084) (lf 12416622761) (lf 12416622761)) (node (lf 16443416773) (lf 6051171644292049518604) (lf 16443416773) (lf 16443416773)) (node (lf 136905775440055) (lf 9076743949046417866822) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 12684861595) (lf 9372080980121890029592) (lf 12684861595) (lf 12684861595)) (node (lf 96718788214909369626001440) (lf 1157536164304470028) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 138003407855771) (lf 7453223274187839537166) (lf 138003407855771) (lf 138003407855771)) (lf 17114816735))) (node (node (node (lf 11208302727) (lf 3440961) (lf 11208302727) (lf 11208302727)) (node (lf 128105521160357) (lf 9297933724652820332584) (lf 128105521160357) (lf 128105521160357)) (node (lf 8560262138234951729288) (lf 1125988427864424474) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577781959) (lf 1126010965704917014) (lf 16577781959) (lf 16577781959))) (node (node (lf 6346382602072256233604) (lf 3285391) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16174686353) (lf 8855337975369133785142) (lf 16174686353) (lf 16174686353)) (node (lf 5436448785) (lf 7453124191697502322696) (lf 5436448785) (lf 5436448785)) (node (lf 8255348851) (lf 9002893903664964468772) (lf 8255348851) (lf 8255348851))) (node (node (lf 2080579607) (lf 8043483056850111528976) (lf 2080579607) (lf 2080579607)) (node (lf 16845889723) (lf 9298122900026426048596) (lf 16845889723) (lf 16845889723)) (node (lf 122609976631495) (lf 8559982881516640485388) (lf 122609976631495) (lf 122609976631495)) (node (lf 113643749955257345633878072) (lf 9224471030620763357266) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 855771900802187406) (lf 7600896313666168111132) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1614019) (lf 891790796242821134) (lf 1614019) (lf 1614019)) (node (lf 16980353243) (lf 9002893891570336563214) (lf 16980353243) (lf 16980353243)) (lf 3252619))) (node (node (node (lf 92919001325703) (lf 3342663) (lf 92919001325703) (lf 92919001325703)) (node (lf 11678351498) (lf 9298059825442386935848) (lf 11678351498) (lf 11678351498)) (node (lf 8043708269824413548682) (lf 1157536166049300518) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136904835899561) (lf 8560027925209495666714) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 87420906365063) (lf 3375481) (lf 87420906365063) (lf 87420906365063)) (node (lf 16443220149) (lf 8855337977568157040698) (lf 16443220149) (lf 16443220149)) (node (lf 6107603027) (lf 7305604282303086018568) (lf 6107603027) (lf 6107603027)) (node (lf 13724936103172250681396) (lf 9076743930354720194596) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 14563877001) (lf 9371765723749927010320) (lf 14563877001) (lf 14563877001)) (node (lf 12685107357) (lf 9372063014101892137072) (lf 12685107357) (lf 12685107357)) (node (lf 8120901705) (lf 8560181039900245147660) (lf 8120901705) (lf 8120901705)) (lf 69827243696219)) (node (node (lf 1315079681447624741) (lf 9371927859933582409756) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 125907840311429) (lf 1157562552718147598) (lf 125907840311429) (lf 125907840311429)) (node (lf 14967070927) (lf 9224416950041839468558) (lf 14967070927) (lf 14967070927)) (lf 3375377))) (node (node (node (lf 9597722763) (lf 3391829) (lf 9597722763) (lf 9597722763)) (node (lf 1433647) (lf 9371927866530652176424) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 1044943976006484038) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584178253) (lf 9002893898167406329882) (lf 7584178253) (lf 7584178253))) (node (node (lf 82209907429036952849072140) (lf 3359103) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12819292327) (lf 9372026955618059157562) (lf 12819292327) (lf 12819292327)) (node (lf 64327403610181) (lf 7231871349203642138632) (lf 64327403610181) (lf 64327403610181)) (node (lf 1135041811574325428) (lf 9224480013630762303526) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 120409073885339) (lf 6198817661073102192664) (lf 120409073885339) (lf 120409073885339)) (node (lf 8523341855) (lf 945844441561317384) (lf 8523341855) (lf 8523341855)) (node (lf 67626072694859) (lf 909805195020648462) (lf 67626072694859) (lf 67626072694859)) (lf 68727732084797)) (node (node (lf 161631296618535) (lf 8043600158137004769310) (lf 161631296618535) (lf 161631296618535)) (node (lf 118211393151111) (lf 115454224113686) (lf 118211393151111) (lf 118211393151111)) (node (lf 2105567) (lf 891802890870751254) (lf 2105567) (lf 2105567)) (lf 3473693)))) (node (node (node (node (lf 106661890015364) (lf 3457327) (lf 106661890015364) (lf 106661890015364)) (node (lf 97318121824421) (lf 9298086841542593069086) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107132035271) (lf 945840589646340122) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241445) (lf 1107993268392067094) (lf 15638241445) (lf 15638241445))) (node (node (lf 112709673787531) (lf 3309923) (lf 112709673787531) (lf 112709673787531)) (node (lf 3288670225) (lf 9371864819434403758126) (lf 3288670225) (lf 3288670225)) (node (lf 14966972619) (lf 1157559260223012968) (lf 14966972619) (lf 14966972619)) (node (lf 139654084739278) (lf 9224416956638909235226) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 12147957893) (lf 918841538850160698) (lf 12147957893) (lf 12147957893)) (node (lf 16711622825) (lf 9372026965513663807564) (lf 16711622825) (lf 16711622825)) (node (lf 65426915254295) (lf 9224011624975863758860) (lf 65426915254295) (lf 65426915254295)) (node (lf 1144050661371723990) (lf 9224480031222948347974) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 8117414157133615939724) (lf 7600770212876601507868) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 2105535) (lf 1157562552583929868) (lf 2105535) (lf 2105535)) (node (lf 9224371956933029675162) (lf 9076536752677232869390) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 9445881521099733975230))) (node (node (node (lf 13356032135) (lf 3547567) (lf 13356032135) (lf 13356032135)) (node (lf 6789194545579406164104) (lf 9150404808059149271080) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 50033081294923) (lf 891802896977936420) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528037642313) (lf 1126015363751493654) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7527046286980775231620) (lf 3506545) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1523892) (lf 9371864823832450269238) (lf 1523892) (lf 1523892)) (node (lf 14027448521) (lf 693629111150755848) (lf 14027448521) (lf 14027448521)) (node (lf 8255332435) (lf 7748524313849688014884) (lf 8255332435) (lf 8255332435))) (node (node (lf 47830836387863) (lf 7526983229984559317008) (lf 47830836387863) (lf 47830836387863)) (node (lf 2056379) (lf 9371927891819419615318) (lf 2056379) (lf 2056379)) (node (lf 9076798002144061571270) (lf 7305649320498383061004) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 9445854497302812360920)) (node (node (lf 999903581619609742) (lf 9150422815860589019164) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1613893) (lf 909815644944941070) (lf 1613893) (lf 1613893)) (node (lf 14832803997) (lf 8560181040999756775438) (lf 14832803997) (lf 14832803997)) (lf 3449251))) (node (node (node (lf 110510650499205) (lf 3539273) (lf 110510650499205) (lf 110510650499205)) (node (lf 3288703013) (lf 9371864816135868874792) (lf 3288703013) (lf 3288703013)) (node (lf 1679437) (lf 1157559255793827878) (lf 1679437) (lf 1679437)) (node (lf 132506789159081) (lf 7231871359099246788634) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 113811198697611) (lf 3473785) (lf 113811198697611) (lf 113811198697611)) (node (lf 12416622757) (lf 9298077849736501100602) (lf 12416622757) (lf 12416622757)) (node (lf 7718232147) (lf 9002704737087451774984) (lf 7718232147) (lf 7718232147)) (node (lf 139104933028053) (lf 9076897052742051069988) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 32437673631771) (lf 7600977371862391160848) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091061) (lf 141302814277665) (lf 16980091061) (lf 16980091061)) (node (lf 14564384969) (lf 7748542315054057996300) (lf 14564384969) (lf 14564384969)) (lf 114248139091603013227069530)) (node (node (lf 99517413531813) (lf 7379454321087469649950) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412670170696942895236) (lf 141298250317846) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 17114587351) (lf 738675003700232214) (lf 17114587351) (lf 17114587351)) (lf 3490065))) (node (node (node (lf 10403045515) (lf 3424599) (lf 10403045515) (lf 10403045515)) (node (lf 1450159) (lf 9372080988917983051816) (lf 1450159) (lf 1450159)) (node (lf 990906280989769868) (lf 1157560357452955718) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 8389533773) (lf 7748524308352129875994) (lf 8389533773) (lf 8389533773))) (node (node (lf 114908697059469) (lf 3539327) (lf 114908697059469) (lf 114908697059469)) (node (lf 3825655861) (lf 8855365006862502707272) (lf 3825655861) (lf 3825655861)) (node (lf 119311307530437) (lf 7748515291257270468616) (lf 119311307530437) (lf 119311307530437)) (node (lf 66528440377399) (lf 9224281871739832057924) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 981886983952629915) (lf 9297870665461944008728) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 17114325179) (lf 1157559253780561928) (lf 17114325179) (lf 17114325179)) (node (lf 104575551798932480008470554) (lf 1107963581577740302) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 8389566525)) (node (node (lf 96218610196615) (lf 7527109338470707314718) (lf 96218610196615) (lf 96218610196615)) (node (lf 8486466154191170060422) (lf 141302814277654) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2105565) (lf 1098968476816801814) (lf 2105565) (lf 2105565)) (lf 3490079)))) (node (node (node (node (lf 13221568645) (lf 3506485) (lf 13221568645) (lf 13221568645)) (node (lf 97318121824393) (lf 9150566932148176764958) (lf 97318121824393) (lf 97318121824393)) (node (lf 128106595147913) (lf 1044923634571608090) (lf 128106595147913) (lf 128106595147913)) (node (lf 1099005867796758692) (lf 1044943972181000214) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 95117487743109) (lf 3309929) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879702697) (lf 9372080992216517935150) (lf 11879702697) (lf 11879702697)) (node (lf 13893165199) (lf 1157562559563251828) (lf 13893165199) (lf 13893165199)) (node (lf 139653413453998) (lf 7231871364596804927524) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 14295474309) (lf 1144046259834699888) (lf 14295474309) (lf 14295474309)) (node (lf 67624193450011) (lf 8043744299713359953998) (lf 67624193450011) (lf 67624193450011)) (node (lf 52232641372183) (lf 909804095509020684) (lf 52232641372183) (lf 52232641372183)) (node (lf 1144050110474928310) (lf 9224317903835385970762) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 34636696870927) (lf 7379454319987958022172) (lf 34636696870927) (lf 34636696870927)) (node (lf 2105533) (lf 1157509776159227918) (lf 2105533) (lf 2105533)) (node (lf 6241869853) (lf 7453232281387094294542) (lf 6241869853) (lf 6241869853)) (lf 1056889))) (node (node (node (lf 40133852274697) (lf 3260741) (lf 40133852274697) (lf 40133852274697)) (node (lf 8560118009301034123400) (lf 8043618178033072422952) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1486246156383649867) (lf 1044925284308811812) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1621361844068098088) (lf 1108019656671526934) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 43432789811215) (lf 3277173) (lf 43432789811215) (lf 43432789811215)) (node (lf 11363716799950966136868) (lf 9298122883533751631926) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16174948557) (lf 909801896485765128) (lf 16174948557) (lf 16174948557)) (node (lf 66528306159669) (lf 9224263839749136498724) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 5838921751) (lf 7895963147455695224848) (lf 5838921751) (lf 5838921751)) (node (lf 4094074925) (lf 9372081014206750490710) (lf 4094074925) (lf 4094074925)) (node (lf 1108007568621101254) (lf 9076536751577721241612) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 2056315)) (node (node (lf 270361) (lf 8043699236229295472668) (lf 270361) (lf 270361)) (node (lf 178126521434181) (lf 1157552657113350158) (lf 178126521434181) (lf 178126521434181)) (node (lf 6376087639) (lf 7748542316153569624078) (lf 6376087639) (lf 6376087639)) (lf 3178761))) (node (node (node (lf 110512261177481) (lf 3260747) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879686309) (lf 9298113868637915480104) (lf 11879686309) (lf 11879686309)) (node (lf 5167996941) (lf 945863684692525124) (lf 5167996941) (lf 5167996941)) (node (lf 8855486620552901755048) (lf 8560036932408750424090) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7600770206283894702214) (lf 3219847) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 31339772698647) (lf 8043735281518988918842) (lf 31339772698647) (lf 31339772698647)) (node (lf 981902380739748034) (lf 7231862342004387381256) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 136905641074869) (lf 8560172046994641551398) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 50031738724379) (lf 9371864802941729341456) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564735) (lf 88519813021704) (lf 1564735) (lf 1564735)) (node (lf 16711885013) (lf 9076743917160580661260) (lf 16711885013) (lf 16711885013)) (lf 139105067032763)) (node (node (lf 125905424130181) (lf 6862972508620426952734) (lf 125905424130181) (lf 125905424130181)) (node (lf 1468220762757857351) (lf 141298384551958) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 17114587295) (lf 909811792090447894) (lf 17114587295) (lf 17114587295)) (lf 3408153))) (node (node (node (lf 13624369291) (lf 3318163) (lf 13624369291) (lf 13624369291)) (node (lf 11745419407) (lf 8043618180232095678508) (lf 11745419407) (lf 11745419407)) (node (lf 44535523139655) (lf 1157552661139882058) (lf 44535523139655) (lf 44535523139655)) (node (lf 1639378441600843852) (lf 9224263834251578359834) (lf 1639378441600843852) (lf 1639378441600843852))) (node (node (lf 97316510998665) (lf 981891931620196380) (lf 97316510998665) (lf 97316510998665)) (node (lf 8120639541) (lf 8855419050058031251528) (lf 8120639541) (lf 8120639541)) (node (lf 134705007206611) (lf 9224281838754483224584) (lf 134705007206611) (lf 134705007206611)) (node (lf 65428660084791) (lf 9224317900536851087428) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 33537051025421) (lf 7527091320773662916632) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819226783) (lf 141296639590412) (lf 12819226783) (lf 12819226783)) (node (lf 138003542139083) (lf 7231817309306648477710) (lf 138003542139083) (lf 138003542139083)) (lf 1153060609606779068)) (node (node (lf 1035923583082487942) (lf 8855274911780210950174) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 48933166964805) (lf 141304022384662) (lf 48933166964805) (lf 48933166964805)) (node (lf 1777825) (lf 891803990382395414) (lf 1777825) (lf 1777825)) (lf 3260709)))) (node (node (node (node (lf 1351813) (lf 3506491) (lf 1351813) (lf 1351813)) (node (lf 128104447402121) (lf 9372026940224896368670) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107668906121) (lf 1098962980131733530) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638257831) (lf 945866977925742614) (lf 15638257831) (lf 15638257831))) (node (node (lf 95118293049477) (lf 3244397) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879686289) (lf 9372026952319524274228) (lf 11879686289) (lf 11879686289)) (node (lf 7583965263) (lf 9224002615577585745928) (lf 7583965263) (lf 7583965263)) (node (lf 16175145137) (lf 7305793448880598712356) (lf 16175145137) (lf 16175145137))) (node (node (lf 116558702772356) (lf 5829873768000938803216) (lf 116558702772356) (lf 116558702772356)) (node (lf 16845873339) (lf 9298140911126400680014) (lf 16845873339) (lf 16845873339)) (node (lf 103367511432038939215052822) (lf 6125012663782550487052) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528440393785) (lf 9003056058540317540434) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 52228882882575) (lf 6863008536317934354460) (lf 52228882882575) (lf 52228882882575)) (node (lf 1450145) (lf 747686058359308302) (lf 1450145) (lf 1450145)) (node (lf 8389369933) (lf 9076545759876487626766) (lf 8389369933) (lf 8389369933)) (lf 2105593))) (node (node (node (lf 1188989886728962057) (lf 3211591) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 12550774923) (lf 9371783751342576058408) (lf 12550774923) (lf 12550774923)) (node (lf 113813212455051) (lf 1157562554194542628) (lf 113813212455051) (lf 113813212455051)) (node (lf 128108608430249) (lf 7231862351899992031258) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1216014782356914191) (lf 3211639) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 1515701) (lf 9298276005921082507318) (lf 1515701) (lf 1515701)) (node (lf 16174948497) (lf 1125974681820774408) (lf 16174948497) (lf 16174948497)) (node (lf 68727597867061) (lf 9076707901557701165092) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10330573028833030774806) (lf 7527055287578597376016) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 8389107757) (lf 9298276025712291807322) (lf 8389107757) (lf 8389107757)) (node (lf 5973401625) (lf 7453232280287582666764) (lf 5973401625) (lf 5973401625)) (lf 69827377979451)) (node (node (lf 1319065) (lf 8043744272225569259548) (lf 1319065) (lf 1319065)) (node (lf 125908377215173) (lf 1157560353694859278) (lf 125908377215173) (lf 125908377215173)) (node (lf 8523604047) (lf 8560235084195285319694) (lf 8523604047) (lf 8523604047)) (lf 3244301))) (node (node (node (lf 7379454313395251101828) (lf 3162451) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12684992653) (lf 9371909852132142661672) (lf 12684992653) (lf 12684992653)) (node (lf 114912724082829) (lf 1157562556342026308) (lf 114912724082829) (lf 114912724082829)) (node (lf 1007723) (lf 7305793443383040573466) (lf 1007723) (lf 1007723))) (node (node (lf 7600842271574514024582) (lf 3391869) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11437512784544570728470) (lf 9298140900131284402234) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 1744981) (lf 8560027915313891016712) (lf 1744981) (lf 1744981)) (node (lf 1135043461982748884) (lf 9224317884044176670758) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 6107389979) (lf 5829873772398985314328) (lf 6107389979) (lf 6107389979)) (node (lf 4228309039) (lf 1157532865501102088) (lf 4228309039) (lf 4228309039)) (node (lf 16711884953) (lf 738668406630432782) (lf 16711884953) (lf 16711884953)) (lf 138555311210682)) (node (node (lf 1026919682631049348) (lf 9297942726354516951070) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 118211393167559) (lf 111055640731670) (lf 118211393167559) (lf 118211393167559)) (node (lf 106390194915959185433296928) (lf 1107970178647539734) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3522841))) (node (node (node (lf 42333143965709) (lf 3473761) (lf 42333143965709) (lf 42333143965709)) (node (lf 1433743) (lf 9371864818334892130348) (lf 1433743) (lf 1433743)) (node (lf 114912858300615) (lf 1044950569250865185) (lf 114912858300615) (lf 114912858300615)) (node (lf 17114734823) (lf 9076707896060143026202) (lf 17114734823) (lf 17114734823))) (node (node (lf 7674638256168252850312) (lf 927848736225869854) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416639157) (lf 9372062992111659581512) (lf 12416639157) (lf 12416639157)) (node (lf 16443416787) (lf 9224317867551502254088) (lf 16443416787) (lf 16443416787)) (node (lf 13798705064518622036022) (lf 9076707920249398837318) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 10478164998020239958042) (lf 8043699234030272217112) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 516153) (lf 1157516373094875148) (lf 516153) (lf 516153)) (node (lf 138003676356811) (lf 9002704740385986658318) (lf 138003676356811) (lf 138003676356811)) (lf 69827243728959)) (node (node (lf 26940786663461) (lf 9150485867354883948574) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729796874309) (lf 1157516374034399258) (lf 57729796874309) (lf 57729796874309)) (node (lf 942187) (lf 1098969576328445974) (lf 942187) (lf 942187)) (lf 3211559))))) (node (node (node (node (node (lf 1138823) (lf 3457321) (lf 1138823) (lf 1138823)) (node (lf 57727112224777) (lf 9371864810638310735902) (lf 57727112224777) (lf 57727112224777)) (node (lf 119310502125765) (lf 1157533966220705818) (lf 119310502125765) (lf 119310502125765)) (node (lf 15436906690) (lf 945863679390810134) (lf 15436906690) (lf 15436906690))) (node (node (lf 1207006484530069517) (lf 3195235) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 7583703087) (lf 9150404811357684154414) (lf 7583703087) (lf 7583703087)) (node (lf 122609439695047) (lf 1108000965712068690) (lf 122609439695047) (lf 122609439695047)) (node (lf 17114652847) (lf 9224317877447106904090) (lf 17114652847) (lf 17114652847))) (node (node (lf 150638596145174) (lf 981891932693938220) (lf 150638596145174) (lf 150638596145174)) (node (lf 12416622745) (lf 9298140910026889052236) (lf 12416622745) (lf 12416622745)) (node (lf 9003002018649834406084) (lf 6124958620587021942796) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905775308983) (lf 9224317901636362715206) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 14832345243) (lf 6420178592157042720796) (lf 14832345243) (lf 14832345243)) (node (lf 1564861) (lf 1157552656979132428) (lf 1564861) (lf 1564861)) (node (lf 138003407790235) (lf 7748371179367729233934) (lf 138003407790235) (lf 138003407790235)) (lf 17114816703))) (node (node (node (lf 13355786375) (lf 3473729) (lf 13355786375) (lf 13355786375)) (node (lf 128104447385737) (lf 7379517376979811090472) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560262142083443769480) (lf 1157562553523453978) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577781927) (lf 1044950569250865174) (lf 16577781927) (lf 16577781927))) (node (node (lf 7526974222789667537028) (lf 3375473) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12550856885) (lf 9150485880549023481910) (lf 12550856885) (lf 12550856885)) (node (lf 7583965257) (lf 7748272096877392019464) (lf 7583965257) (lf 7583965257)) (node (lf 7852679251) (lf 9076680879959936892964) (lf 7852679251) (lf 7852679251))) (node (node (lf 3691192343) (lf 6198817656675055681552) (lf 3691192343) (lf 3691192343)) (node (lf 12819325083) (lf 9372026969911710318676) (lf 12819325083) (lf 12819325083)) (node (lf 135804653068499) (lf 9002704739286475030540) (lf 135804653068499) (lf 135804653068499)) (node (lf 136905775554793) (lf 9224480037820018114642) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 999887088878043278) (lf 7896044218846057807900) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 1630403) (lf 891801246435426318) (lf 1630403) (lf 1630403)) (node (lf 14832853149) (lf 9224254820455253835790) (lf 14832853149) (lf 14832853149)) (lf 3318163))) (node (node (node (lf 110511187370119) (lf 3424585) (lf 110511187370119) (lf 110511187370119)) (node (lf 12483657866) (lf 9371846801737359360040) (lf 12483657866) (lf 12483657866)) (node (lf 927853687049044106) (lf 1157540564095877158) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 128108474212521) (lf 9002749782979330211866) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 96216999387271) (lf 3408249) (lf 96216999387271) (lf 96216999387271)) (node (lf 1482917) (lf 9150485882748046737466) (lf 1482917) (lf 1482917)) (node (lf 7718215763) (lf 7453178234893030866952) (lf 7718215763) (lf 7718215763)) (node (lf 13724918087124272185396) (lf 9224317882944665042980) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 972878685320454280) (lf 7527109330774125920272) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 16980091067) (lf 9372081028500401651824) (lf 16980091067) (lf 16980091067)) (node (lf 5973286937) (lf 9002902897670079692812) (lf 5973286937) (lf 5973286937)) (lf 69827243630683)) (node (node (lf 160531650773029) (lf 9372026939125384740892) (lf 160531650773029) (lf 160531650773029)) (node (lf 8412670172896167502018) (lf 88521021014038) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 17114587355) (lf 9076897040647423164430) (lf 17114587355) (lf 17114587355)) (lf 3408145))) (node (node (node (lf 10403029131) (lf 3424597) (lf 10403029131) (lf 10403029131)) (node (lf 1360121175547961358) (lf 9298239969427482083368) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 990906280989769924) (lf 1157552660871446598) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 8389484621) (lf 9076680874462378754074) (lf 8389484621) (lf 8389484621))) (node (node (lf 82209907429036952849072136) (lf 3383707) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16577454263) (lf 9298276008120105762874) (lf 16577454263) (lf 16577454263)) (node (lf 64327672045637) (lf 7748380183268449107976) (lf 64327672045637) (lf 64327672045637)) (node (lf 9298276040562678857908) (lf 7453376426261984362564) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 120409073901723) (lf 6862900447727854010392) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325111) (lf 1157540562082611208) (lf 12819325111) (lf 12819325111)) (node (lf 50033349713947) (lf 945833992576483342) (lf 50033349713947) (lf 50033349713947)) (lf 8389615709)) (node (node (lf 161631833489447) (lf 9150404802561591132190) (lf 161631833489447) (lf 161631833489447)) (node (lf 8486466157489772093634) (lf 115459526115350) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1826977) (lf 909817289648668694) (lf 1826977) (lf 1826977)) (lf 3490077)))) (node (node (node (node (lf 9463472261) (lf 3506479) (lf 9463472261) (lf 9463472261)) (node (lf 101716168335525) (lf 8043744273325080887326) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912455614601) (lf 945844442769276954) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443547845) (lf 1126007667169984534) (lf 16443547845) (lf 16443547845))) (node (node (lf 95118293049483) (lf 3342691) (lf 95118293049483) (lf 95118293049483)) (node (lf 7583703081) (lf 9150548926545760272430) (lf 7583703081) (lf 7583703081)) (node (lf 13893197967) (lf 1157560359734657128) (lf 13893197967) (lf 13893197967)) (node (lf 139654084739246) (lf 9076897047244492931098) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 14295441541) (lf 981891933633462330) (lf 14295441541) (lf 14295441541)) (node (lf 16711622809) (lf 9298276018015710412876) (lf 16711622809) (lf 16711622809)) (node (lf 65426781003847) (lf 693631310174011404) (lf 65426781003847) (lf 65426781003847)) (node (lf 1144050661371723958) (lf 8560235117180634153034) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 17044242358287) (lf 8043492070646436053020) (lf 17044242358287) (lf 17044242358287)) (node (lf 1548473) (lf 88520215674894) (lf 1548473) (lf 1548473)) (node (lf 9224371956933029609626) (lf 9224110705267177717774) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2105473))) (node (node (node (lf 891803995215036551) (lf 3178821) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 8560118009301034123428) (lf 9371765736944066543656) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 58829174317131) (lf 1157533966891794468) (lf 58829174317131) (lf 58829174317131)) (node (lf 66528037642281) (lf 1099005860212703254) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7527046286980976582788) (lf 3539313) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1523894) (lf 9371900852629469298742) (lf 1523894) (lf 1523894)) (node (lf 16174948559) (lf 747672307484508168) (lf 16174948559) (lf 16174948559)) (node (lf 2007157) (lf 8560181053094384680996) (lf 2007157) (lf 2007157))) (node (node (lf 47832447000599) (lf 8043492064049366286352) (lf 47832447000599) (lf 47832447000599)) (node (lf 16845856923) (lf 9150666042126304673878) (lf 16845856923) (lf 16845856923)) (node (lf 999917878962176198) (lf 7453223273088327909388) (lf 999917878962176198) (lf 999917878962176198)) (lf 9445854497302812229816)) (node (node (lf 1318945) (lf 9297996768450533867548) (lf 1318945) (lf 1318945)) (node (lf 46734412161093) (lf 1157536164438687758) (lf 46734412161093) (lf 46734412161093)) (node (lf 16980353229) (lf 9002902898769591320590) (lf 16980353229) (lf 16980353229)) (lf 3482023))) (node (node (node (lf 110512261111941) (lf 3162443) (lf 110512261111941) (lf 110512261111941)) (node (lf 4094009381) (lf 7896134297435675148328) (lf 4094009381) (lf 4094009381)) (node (lf 5167996997) (lf 1157560355305472038) (lf 5167996997) (lf 5167996997)) (node (lf 136904835670185) (lf 7305658335394219212826) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 96217938911367) (lf 3506553) (lf 96217938911367) (lf 96217938911367)) (node (lf 16443187381) (lf 9371864826031473524794) (lf 16443187381) (lf 16443187381)) (node (lf 7718264915) (lf 9076491713382424199176) (lf 7718264915) (lf 7718264915)) (node (lf 139104933028021) (lf 9224471005331995918372) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 50029859676187) (lf 7896125277042280857616) (lf 50029859676187) (lf 50029859676187)) (node (lf 12684992669) (lf 141303619682337) (lf 12684992669) (lf 12684992669)) (node (lf 16711885015) (lf 9224281840953506480140) (lf 16711885015) (lf 16711885015)) (lf 114248139091603013227069498)) (node (node (lf 95119098552453) (lf 7895963155152276619294) (lf 95119098552453) (lf 95119098552453)) (node (lf 8412670172895966150788) (lf 91262015512598) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 14967038111) (lf 747682203089190934) (lf 14967038111) (lf 14967038111)) (lf 3358995))) (node (node (node (lf 1171595) (lf 3490135) (lf 1171595) (lf 1171595)) (node (lf 11879702695) (lf 7896026213243641315372) (lf 11879702695) (lf 11879702695)) (node (lf 990904631520952460) (lf 1126008769299300422) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8389533741) (lf 8560181047596826542106) (lf 8389533741) (lf 8389533741))) (node (node (lf 97316511015049) (lf 878288798419763216) (lf 97316511015049) (lf 97316511015049)) (node (lf 3825655833) (lf 9150512912042392404040) (lf 3825655833) (lf 3825655833)) (node (lf 134704738771155) (lf 8560172030501967134728) (lf 134704738771155) (lf 134704738771155)) (node (lf 69827109511255) (lf 8560235113882099269700) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 981886983818403978) (lf 6715371531134182948888) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12819292335) (lf 1157560353292206088) (lf 12819292335) (lf 12819292335)) (node (lf 121510733439179) (lf 1125977980355657742) (lf 121510733439179) (lf 121510733439179)) (lf 114852675792889672658288700)) (node (node (lf 127004935774343) (lf 7600896314765679738910) (lf 127004935774343) (lf 127004935774343)) (node (lf 8486466157489704943750) (lf 134151224066070) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1810593) (lf 1107975676205760534) (lf 1810593) (lf 1810593)) (lf 3178789)))) (node (node (node (node (lf 1155205) (lf 3359031) (lf 1155205) (lf 1155205)) (node (lf 128104984289447) (lf 9298140884738121613342) (lf 128104984289447) (lf 128104984289447)) (node (lf 128107132035269) (lf 1157552657918656538) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908967) (lf 1098987168514752534) (lf 1908967) (lf 1908967))) (node (node (lf 95118293082253) (lf 3342697) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702673) (lf 9371765743541136310324) (lf 11879702673) (lf 11879702673)) (node (lf 14966972559) (lf 1157562559697469558) (lf 14966972559) (lf 14966972559)) (node (lf 1974385) (lf 7305658340891777351716) (lf 1974385) (lf 1974385))) (node (node (lf 14295670941) (lf 1144052856904466556) (lf 14295670941) (lf 14295670941)) (node (lf 11585104751533025091610) (lf 9298122896727891165262) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 65427317907479) (lf 945832893064855564) (lf 65427317907479) (lf 65427317907479)) (node (lf 2039929) (lf 9003056054142271029322) (lf 2039929) (lf 2039929))) (node (node (lf 52228882915343) (lf 7527046286976412385308) (lf 52228882915343) (lf 52228882915343)) (node (lf 1515697) (lf 738678859104550926) (lf 1515697) (lf 1515697)) (node (lf 6241820749) (lf 7748380186566983991310) (lf 6241820749) (lf 6241820749)) (lf 1056881))) (node (node (node (lf 40134926016521) (lf 3293509) (lf 40134926016521) (lf 40134926016521)) (node (lf 8560118009301034107016) (lf 8855274917277769089064) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1486246157188956235) (lf 1157552658589745188) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1621357445551554600) (lf 1126034055449444374) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 43433863553039) (lf 3309941) (lf 43433863553039) (lf 43433863553039)) (node (lf 1387172460931514421) (lf 9371909859828724056118) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 14027432081) (lf 945830694041600008) (lf 14027432081) (lf 14027432081)) (node (lf 68727329415253) (lf 7748542328248197529636) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 47832447049751) (lf 9150341744470226436112) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094074909) (lf 9150666044325327929434) (lf 4094074909) (lf 4094074909)) (node (lf 1108007568553951430) (lf 9224110704167666089996) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 69827377979507)) (node (node (lf 270353) (lf 9298077833243826683932) (lf 270353) (lf 270353)) (node (lf 178126521466949) (lf 1098966829294845966) (lf 178126521466949) (lf 178126521466949)) (node (lf 6376087583) (lf 9002920913168100835342) (lf 6376087583) (lf 6376087583)) (lf 3211529))) (node (node (node (lf 110512261243017) (lf 3293515) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879686285) (lf 8043744278822639026216) (lf 11879686285) (lf 11879686285)) (node (lf 6241755205) (lf 1157552660737228868) (lf 6241755205) (lf 6241755205)) (node (lf 9150634525732254580904) (lf 9002758790178584969242) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7600842263877932630150) (lf 3244411) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 65424767508519) (lf 8043744288718243676218) (lf 65424767508519) (lf 65424767508519)) (node (lf 117661972979906) (lf 7305649318299359805448) (lf 117661972979906) (lf 117661972979906)) (node (lf 139104664461525) (lf 9076680881059448520742) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3959676955) (lf 8043744265628499492880) (lf 3959676955) (lf 3959676955)) (node (lf 4228341815) (lf 141296371154952) (lf 4228341815) (lf 4228341815)) (node (lf 14564368537) (lf 9224317869750525509644) (lf 14564368537) (lf 14564368537)) (lf 140204578660539)) (node (node (lf 810742502202318980) (lf 7895990176750040891422) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 179225630408775) (lf 107762944606230) (lf 179225630408775) (lf 179225630408775)) (node (lf 761945) (lf 945840589646282774) (lf 761945) (lf 761945)) (lf 3424537))) (node (node (node (lf 1663115) (lf 3375457) (lf 1663115) (lf 1663115)) (node (lf 1433767) (lf 7600977387255553949740) (lf 1433767) (lf 1433767)) (node (lf 52232104534087) (lf 1157559258209747018) (lf 52232104534087) (lf 52232104534087)) (node (lf 1639378441600843820) (lf 7748542322750639390746) (lf 1639378441600843820) (lf 1639378441600843820))) (node (node (lf 114910844559497) (lf 878297595452440606) (lf 114910844559497) (lf 114910844559497)) (node (lf 3825541145) (lf 9150566955237920948296) (lf 3825541145) (lf 3825541145)) (node (lf 14832804051) (lf 8560235080896750436360) (lf 14832804051) (lf 14832804051)) (node (lf 69826975031351) (lf 9224480030123436720196) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 51129237069837) (lf 9371765728147973521432) (lf 51129237069837) (lf 51129237069837)) (node (lf 17114325167) (lf 725164211797442572) (lf 17114325167) (lf 17114325167)) (node (lf 122610245066955) (lf 7305604285601620901902) (lf 122610245066955) (lf 122610245066955)) (lf 1153060609204125884)) (node (node (lf 1035927981128999046) (lf 9150422816960100646942) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 57729259987013) (lf 738678859909857306) (lf 57729259987013) (lf 57729259987013)) (node (lf 2105553) (lf 909818389160312854) (lf 2105553) (lf 2105553)) (lf 3309861)))) (node (node (node (node (lf 1613957) (lf 3350935) (lf 1613957) (lf 1613957)) (node (lf 97318121808009) (lf 9298275992726942973982) (lf 97318121808009) (lf 97318121808009)) (node (lf 8560262142083443769540) (lf 1157559254988521498) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 2023655) (lf 1044946171204288534) (lf 2023655) (lf 2023655))) (node (node (lf 112710479093893) (lf 3260781) (lf 112710479093893) (lf 112710479093893)) (node (lf 16174686381) (lf 9372080995515052818484) (lf 16174686381) (lf 16174686381)) (node (lf 5436465169) (lf 639585915353808904) (lf 5436465169) (lf 5436465169)) (node (lf 16174948529) (lf 7453367401470543560740) (lf 16174948529) (lf 16174948529))) (node (node (lf 116560313417880) (lf 6346382602065745772560) (lf 116560313417880) (lf 116560313417880)) (node (lf 16845873339) (lf 9150666037728258162766) (lf 16845873339) (lf 16845873339)) (node (lf 119311441748167) (lf 7231817308207136849932) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955258445950943288) (lf 9076843034835289964626) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 52231030431767) (lf 8043600157037493141532) (lf 52231030431767) (lf 52231030431767)) (node (lf 2105521) (lf 747675612126429198) (lf 2105521) (lf 2105521)) (node (lf 8389369885) (lf 9224119712466432475150) (lf 8389369885) (lf 8389369885)) (lf 2105585))) (node (node (node (lf 84122371432583) (lf 3227975) (lf 84122371432583) (lf 84122371432583)) (node (lf 12550791307) (lf 7600959370658021179432) (lf 12550791307) (lf 12550791307)) (node (lf 120410282221707) (lf 1157532867514368038) (lf 120410282221707) (lf 120410282221707)) (node (lf 132506789388489) (lf 7305649328194964455450) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1216014783430656015) (lf 3252619) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 16443187381) (lf 9372062982216054931510) (lf 16443187381) (lf 16443187381)) (node (lf 1728595) (lf 6051225685288554807304) (lf 1728595) (lf 1728595)) (node (lf 66528305913909) (lf 9224281854147646013476) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 84628054252200188107210760) (lf 7527091316375616405520) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8389107741) (lf 9372063002007264231514) (lf 8389107741) (lf 8389107741)) (node (lf 5973385289) (lf 7748515293456293724172) (lf 5973385289) (lf 5973385289)) (lf 68727732068443)) (node (node (lf 1319057) (lf 8855419025868775440412) (lf 1319057) (lf 1319057)) (node (lf 117111478853765) (lf 1125977980355747854) (lf 117111478853765) (lf 117111478853765)) (node (lf 6375989279) (lf 9002956941965119864846) (lf 6375989279) (lf 6375989279)) (lf 3293453))) (node (node (node (lf 7379454317793297612932) (lf 3195219) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 97318390243469) (lf 8855419032465845207080) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793849541) (lf 1157536168196784198) (lf 121509793849541) (lf 121509793849541)) (node (lf 876619) (lf 7453367395972985421850) (lf 876619) (lf 876619))) (node (node (lf 9346855575561) (lf 3416479) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416639143) (lf 9371927876426256826426) (lf 12416639143) (lf 12416639143)) (node (lf 48933972369477) (lf 9002749773083725561864) (lf 48933972369477) (lf 48933972369477)) (node (lf 1135043461982748852) (lf 9076843010646034153510) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 87421711769739) (lf 6862891440528599253016) (lf 87421711769739) (lf 87421711769739)) (node (lf 4228309023) (lf 891801246032773128) (lf 4228309023) (lf 4228309023)) (node (lf 1794139) (lf 747675606019391502) (lf 1794139) (lf 1794139)) (lf 139654822838458)) (node (node (lf 1368103) (lf 6863008537417445982238) (lf 1368103) (lf 1368103)) (node (lf 113812943986823) (lf 111061479538710) (lf 113812943986823) (lf 113812943986823)) (node (lf 1827037) (lf 1125984577425457174) (lf 1827037) (lf 1827037)) (lf 3375389))) (node (node (node (lf 42334217707533) (lf 3490145) (lf 42334217707533) (lf 42334217707533)) (node (lf 12819226791) (lf 8043708252224643252268) (lf 12819226791) (lf 12819226791)) (node (lf 14027448523) (lf 1044950570928767058) (lf 14027448523) (lf 14027448523)) (node (lf 17114734799) (lf 9224281848650087874586) (lf 17114734799) (lf 17114734799))) (node (node (lf 7674638256168252833928) (lf 981891931754414110) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416639145) (lf 9372081006510169096264) (lf 12416639145) (lf 12416639145)) (node (lf 14564368581) (lf 9076897037348888281096) (lf 14564368581) (lf 14564368581)) (node (lf 13798732086116386258998) (lf 9224281872839343685702) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 85837127663781805736280076) (lf 9298077831044803428376) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1056831) (lf 882794047046451212) (lf 1056831) (lf 1056831)) (node (lf 122610245001371) (lf 9076491716680959082510) (lf 122610245001371) (lf 122610245001371)) (lf 115457138711704186634616894)) (node (node (lf 31338833174565) (lf 7600977379558972555294) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259970569) (lf 882790193923629082) (lf 57729259970569) (lf 57729259970569)) (node (lf 23757471850) (lf 1107976775717404694) (lf 23757471850) (lf 23757471850)) (lf 3260711))))))
set_option maxRecDepth 524288 in
private def p32858 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e64560878f0bca0e841c6859f067e17740bf8385033e05240d489eaa0b31e643cf8abb0f362b042fb85ed0cde19b45388aad20d6419c82c847100f2026c0518945134206dc148859f067e41543e387ab0fc20602835c7990f3a2afc2f9839b05f6417c834cfd312ed419e3cc879d157e2abc3cd8ac10d76419c5b58b6d0c121b72833c7990f3a2afc55785410f362b0435d878f0e4a23343d7880711921eb43e4879f157619b4556866f14e217dc2f6839f072a417482a847104c60eec20c81c1191a082c37381cd145d415603c809b128a06dc82a506587b2418e1da90619ea220ea82fc2f905f628bc02b8976a0bb0a3c1488a2f00aa251282dc5f307363f4a82cc7990f3e2aec3cd8ac10772415e3368aaca0ab12a407450538ad631ca828c8c7209f237c46e504d8bee0e841cf809b01fd412e35d85410b321c94824c4e91fde231a823d03f076d411630b8652a0871e843f781caa0830ec481fc839207b1fe40e5503b9f4e079a81cc7f7206f21d441b50358c7a181a819c6290c0d122e3cd879915821e7455f8aaf0d761e7c55d862d155218bc517804909151f763d987dca05f073411750038092013c0064aa38bfe20bc544c8d31109122e3cc890b09162a24039800d18d61e642fb85f30022007c5b68c5908420fe45544a89983e1e6448585e507420e7c1cd8395071a2fc40d489eb031e2ee4037800d0022400c7f2897689172e243cc890b0bee17b41d0839f072a40cc60f818d1342122c006806f1772405c07d89eb128a053403d80b3154629c411c8a88891740cc5c487990bda0e541d0818d134217dc1cf80030022007c80180ff205e25dc4a2810d00fa01ec5568a7108d2122c06b8239055140ce3cc879f15761e6c560890b073e0e543378a7104c60074818c0730019400e5c487990bee0e841cf839b002200745b680ff205e25140198a2f045a09d4801502f97721e642fb83a1073e2db407e80df128940b619782aea0571aa42ff50298c223da2813c61f0d19409631083eea047019c0064f6188a23d823dac8d30f693e7e4018f9f07b14086036800ca03f192c399501d8536073411645b58f2a14ec2da85dca03714ec3ca82f106ba1bcc1c287231fea20921f7c3a707dd403e259900e9fe73fcc0c050198f321a3a80bc38d0bca06aa0b1c1630019239630583ce8eff17743bf88e510ed40260dd85a72011405640882b8a02706ec1a283670745404630681daa01f0ee421050098b8a17ea7fec3a5095a17148048ffd0bf610ec2a983ce8d431e7c25c86a0970307b41164b7f96fe2e041d1500d8bca179c1d1500b8f3e1a82804c5a10b460f3a803c43b0931401641183849ffb12b47fe85faa00708b411b861d03f140061d283cc9fff073411b4ffd880e12627fdc3a707be00327fcc06701493fde3d988829feb1eb44644ff38bba1f8446f88789fe306ec2d880a303193fbe46f886490ff1ec443f85dc91cb239c4724fed9d8e159c75f4feb846a00b42134fe98ab21cc27f3c60b079930f619282e5055d193e3278732987730ec61e83a29fcb06f47e985f307453f8e30e86069fc30d2414d83a29fbf184c2334fdd8b5e1dda7edc02d00193f061d28fc09fb3155c7e94fd7858e046a7eac1bd0ab6051a7e9c1bd028d3f460dc836b03493e0e2ff8f8303c93f3e31086069f870cfc7e14fcd8c3e181a7e5c6130c0d3f261d4844a9f8f1e0c30f87149037239c40d4fc5865a09221f3c3a707cd3f0e3c9859f070a060441188df0fc13f0627d84d89f7f22fc46b4fbd874a10241f34fbb80d2096c0524fb98c22181a7dbc8e710d5226646988989f6b0b440ee4fb38c3e1c4a3e8c8a50fa128e61cf83950042006c1314a378bee0e841cf809b01f528c63cf879d147228c43168a369f631e6c3cc8faf865a1d6a7cccf9907ad3eb643a88429f57008c06a4fa983ca07247d3cf790ff53e9632f84389f231e7c3ce8f909f473d641eb47a98f52200a7d0c80307b63e7e3d488448f8323543e04c3983f608141018b6f1872004c0ec4f9d88f23e327cdc79f0f3a194432983f103f60f5c0f28f99908621d44004f978c2e19427cac3f107ee0fec62d8b6f002a0f2a7c9c01d00192ae63cf879d0c6218cc55c485f90be0f6a7c8c6310c662cba7c7c0151e89217e41e88d510bd3e3632f8f659eca17fa429c8bf10a51fe63d487f89f170ea400d8461079d3e263ce879b05961b7a42ecf5110b93e1e27183b690c721d44314861914a21827c2c5ff1f071ff446a88869f03080c0e44f7f88aa3dd27bec6010f3e1e742fb85f30c36108432d4f7b89f21b727bcc8d30fdd3dde00f84fb02453dd632f8f738f4e10da79bcf3710a53dc63ce879b09fa1b727b7c04301f93db607580231ed7019406b4a938dee2a4a7b4c79d0f363d9e16486de9ecb223442b84389ec7113c7b0c4371ea60eca42bc87510ad3d7e618820318e91e9e42b85ff0f4e22327aec4391eb70f6c7accf3b10a13d5e2278f55886e0edc7a9c84f1ea3234c4174f4f8f3a1e64294870c9e9b1ff416981e89e97302c0808be29e930b6c0f34f4780ca3d16011800c9e87113c1db4f418d4617fa79fc5ff07b63cf64438f3b91aa20f23d2c7a5111322242ff4f398a5e1c3279bc8bf11113cd646a87fc9e671e7c3cc82770d1d3cc65fe810117a93cbe313870e9e5b0e7c1cd81eb045d) (ReplayFast.packedGroup 6 0x3145468a0706c20be41c24c4d8f4618ac3ce879916221e6c589878f0216045c4c08a9b0a92237a4bbc5f707420e7c1cd804112ee08b246fc6bd06720adc392881111be231a5a7c79d0f322c442f9839b05f641644c04b0988320f2a575c3b7159f40e40e44abf80de3d12557c0170cc70e7c15a87990f362c4c3cf8b0d072a098c33147a3856a1e743cc8b110f3e2c345578a4d0c5e30dc3d1865b072a0e7c13189130bca0e841c68017001a2bac0a48acf189608045b58023157d2bae15a87a30cb61e644898395073e098c00b800d0f3a2c443cf8b0d155e293431785e507420e3460b81830656029c0b480c503592b3e3ce879916221e7c5868aaf149a18bc60b85e507420e340148abf97da06a45da818f140d2aee0198b6a955f0ad43d1865b072a0e7c131879912260e6c11b822f004a2ab6007800c952f063c5da42b58f321e6c589879f161a0ad433147a19e7a17fa15ac25b05691c7e3ce879b0dbd0ad60e0879d0f322c443cf8b0d056a18b43178aeb149a1e844aa871f036e1e8c0e68a9b0f3a1e6458882f50f362c4c19c879f161a18bc526862d15d60ae440887ab0faa2a5c018805713022aa62a48140952f18ac2fb85f3073e0e6c21382350c523cca538c5f70be60e7c1cd80491fd51e8e3cc879f161a1e6c3318b128e3f1e643ce8b110f3e2c3415a862f149a1e6c58986bd0e3e2a6a3d0c5f707420e7c02a80fe856b29c4306879d0f3e41143cc82b515361e6c589879f161a1c7e0e686638cde29f22ebc60d0f3e1e7430e82130ca50ad63ce879b056229c430686df0f321e7c586879b1626198c3ce8b1105ea0ce435e82b114e218340e0878f056a204440987ab0f5a231c47087250e3e175c2a2876f15d61aa400e85ff03b618f444387a3107a1ff444287a1105e1e743cc8b110f362c4c35e8b4f067229c4306879f161a17dc1d0839f0ca619440fd822704260fc407f8c4d12aa07940f382910766406c62c83d9081231aa538c7990f362c4c8148c8d0ec63ec46484a398bfe3cdc21a4a2f876627ae81c81c693431f8446f87d48f5f1ebc4544977805203f24a2cacf0e862c22485c00f04c5196e1cf839500d2098a32cc65b0c021962426cb6116ba0fdc5b54827915621223e3c39f073608bc11a819f80263d120bfc79f0f361e645608abb14e21e643cf8abb0f362b0482b87990f3a2afc0bf897705f606d42458aa90a8a1e7c55d84a71216213403c80a3013626844a2829120aa1f1c3e487cb0f561eb43d787e10fae209c43e819f027d213648587990f3a2afc3cd8ac113d61af454b817f12ee0bec3cf8abb09162aa43168545094e17dc2f6839f072a11c413183ad038207342018a2f109a0a3c10587b3101127ae3cc879d157e05fc4bb82fb0f3e2aec2458aa90c5a1514253879b15821e3c2fb85ed0e4a19b44668aad0f5e2124485840313d60eb4238490b8f3205fc4bb848b155200c401a904d128905fe48587990f3e2aec3ce8abf09162aa431685450f362b043c7839f072a28e4557811102162a5c4d0833905ea1c940bf88c704c61eac0e09014955f242c3cc879d157e1e6c56086bd02222a5a51cc7990f3e2aec3cd8a71158127ae03c87990f3e2aec3ce8abf09162aa43168545094e1e3c17d872511921eb40bf81b50f92268404b8945052203a20bfc0790f321e7c55d879d157e122c554862d0a8a1e6c560817f0cda251404d8aac92171e643cf8abb0f3a2afc2458aa90c5a1e6c560890b155e1aec4f5905d147229c63378a70a0bb0f347f3860f191927ae3cd879915821e7455f8aaf0f3e2aec2458aa90c5a242c2fb85f30bda0e6c3368aad08ce11c403580790cde29c404d80a1014625144d089eb05f20bec5178977001a41660228fd289171e643cf8abb0f362b0424590568a771e743cd860f0db9122e3cc879f157614ec517848b00621e6c56085f3073619bc538904d128a00cc8344fdb8c121e743cd86dc956f005c006453b891600c43cc879d157e1e7c55d879b1582242c2fb85f30bda0e6c337906b14e241344a2905908ce11c4214842100d601e405080a30c56268429d817f0d7a2a5c7ed901c8a771e643ce8abf121614ec55b83e3001905fe3cd879915820cfc2cf879f157612a414881b70f3a2afc3c783a102fd27ae3cd879915820cfc2cf879f157612a414881b70f3a2afc3c783a10d7615040bfc725118e23243d587ad0fc21f2443d817f01ca17740a481970162405c4f550598f321e6c560906b0f3a2afc3c783ad07722abc35d85410b3241643158725118e1eac43284eaa0b3122c01885f70be60e7c1cd8427046a00b431486e784ee07e2245c7990f3a2afc3cf8abb0f362b042fb85f3073e0e6c82c862b0c5e28bc2458429046e19bc336861314e22ab40e683b9152e1b9c35e8b6c89171e643cf8abb0f362b0482b87990f3e2aec3ce8abf20b218bc5178055128a015c4bb804f0092417c82e890b0bee17b41d0839520ce11c423683b9077641bc2458a7100f62684838c18d00ea0032245c7990f3e2aec3ce8abf0c5e28bc3cd839f072a098c24581cd0dcd41be3cd879915821e7455f8aaf0d761e7c55d839f072a2e2433786e714e241b60e68262a0cf1e643cf8abb09521e7455f8549036a242c03c80e90f8e1f243e587ab0f5a1ebc3f087d7104e21f409f819f13420244006419f8f36)) (q (ReplayFast.packedGroup 6 0x4bc0bf41978f321e743cf8b451f86260c2a481b500f21e3c2fb85f30bda17941d0838d035a28740cb81ef0e1604b459883e3093214bc59088dd1ee2134c27d8b3b08ce031c216849b175e3fcc15a80b5138e025c4ac4f7180023f0c3cd87990f3e2d1c3ce8b45164e047435d8183183e063c5dc48dd8bee17b438f8f710c1e119a385c7990f3a1e7c5a28fc313060bec2a481b500f21e6c5a3878f0bda17945f1813d20d61f5435787ab0fc223740c0876f138e1cd40c1858f179215ac59d41ef8f321e7c2f2838d074206b450e879d168a3f0c4c182fb0a9206d43cd8b470f1e07bc230870b166204b45c8813d0faa1f5c3d587ad20ae20944e38183014602645e48a8112b2065414483848e171e643cf85e5071a0e840d68a1d0f3a2d147e1898305f615243c785f307c614bc29a84bf0dd21c2c35784fd0e42412459348698f6221a2385c5e50be61e643cf8fc313060e341d081ad143a0f8c29a86e90a5e1e745a282fb0a9206d403c879b168e24543c7906b025605fc833870b09b240640f8802f0062050482687d50d7a41a21f1c79f0f3217dc1d0839f07ca009c1f18b2101fa2bec4ac8035016a2d4a0f7c7990f3e17941c683a1035a28740038fc3130624540f7906b025a2cc422380070f321e7c48a83e520ce1122835c7990f3a1e7c5a28fc313060bec2a481b500f21e6c5a38bf1027a1aec35e87d5164e41a654e87ab022e1f840c089c6a0cf1e643cf85e5071a0e840d68a1d0f362d1c3ce8b450be614bc2698583164e1aec60f8bb9031e2fc20cbc7990f3e17941c683a1035a28743cd8b470f3a2d142fb85f30b6e16fc2dd8b3b16422cc41f2852f0932134c2c1843b164e07bc35d8c1f032e2ee282fc60d0ca120663cd87990f3e2d1c3ce8b450d761af4593811115391ece3d98818902f239c40b4fc3873e0e6c1ca838d1fca003c03c879f0f321e6c5a389150f3a2d14034800d008a011c7be803f004629a432c8981143a256417c8b4d17da2ed4146819b031e3f0c60b8183138d41762c687350edd41667e98982887f1e7c3cc85f70bda0e841cf839508d210fc0388075087a2cec07d818d202e2c844ac89c7143a02d40a78b94a0af17dc2f687e1030201e42384c8398d62fc43cf87990be61794641852f20ab1444598504d85f61c8481cc141119e406e44087da806f18c401b49778f3e1e6431182810d1d060619f818089371e7c3cc84a309362c82426c977109a314c1fd8c5696070b1c09049818f3e1e64581862d13012c0e3cf879916062bea55dc62f157540562f683a1072a41c408e4feb8fae232c43d4fdb89ba04727bec5f30bca0e841cd838d1fa6008c0d64f6791ce1faa7a2c07700193cde047800c91cb007c4724b5d828226840c048bd91aa22f238fc71f0c063e224dcc067202d1c7e3ce879b05963cdc06382b503de14ec38f80110cb51c7e063871f189a2d744bb85f30bee10844dc4f378c221b7a4bbc84d07fe25da5aec71f189a17cc2fb8421018e2d746298c5707f626e2626c5f30bee10843cf879d0f36182432c8f67104526e63cf879b0f322bfc3368afa8e3f1e743cd871f0c121b7c06381ef074e0ad41688b4f002e196a15ac79f0f361e6415a89b9168d2d3e1cf839504c60ad45034b11802e2c36035800c955f40e41da4a4d81fe256238fc1ef018e416c38f465b8cb600324c0c63314d11e8e30881da8e3f0e9c2f683a1073e0e6c1ca871f046e0b4400e861103ba003408d808f00e6063238fc5f70be610a43ce879b0f32244c3368b4915fe2614536862d0f4507be004853b149a2abc38f810b1302031c1cf839b161a08dc11a81ef1f712c362fb85f3085219b44894b038c5e291a085c79d0f36042c08486e0806f00dc5b54aaf92aa1c7a4c0c79b0f3217dc2f983a1073e0e6c4c0802b01fa3f4c4ad898512aa2a6e3cd87990f3a2d243cf8b470bee17cc2148aff0c5a00d45b549818f361e643ce8b490f3e2d1c2fb85f3084225544c08afe949b00940138a4d0c022a363ce879b0f3217cc2f2839b071a0b2c15586e105d613f479c4a4d949a1c7a53ec79d0f361e645a486f3166929363ce879b0dbe045c36e4a078f361e643cf8b47073e0e5413189b98ce22a0a38fc0010e3e0b2c091471f80021e743cc85f30bca0e6c1c684fd0596046c4dc905b004e14bc38f86010e1a0bac15542b58f3e1e6415a49b9873e0e6c1ca838d004a3f924c0c62d109a315c4bbc3f918cd244e3cf879d0cb21e645a2898314d22bec31987a380722daa15ac66d0ce62a02063c79f0f3a1e6c3cc8b0d1626244c15a87a3155e198c3378a7d0cb6031c304853b001a25dc32c86531efa1b7c36e8043022e029a4bbc977014e2556304879d0f363f6c08b86de90471e7c3ce85f70be60e7c1cd822d08421874328453b8a0a14ea063c2b50f321e7c586879b162619bc53e865b155e244c3ce8b11001a031c17c8b4f1499031e3cf8799161a1e6c589866f14fa198c063809712aa12a414881b7030601e43d1862b0f3a2c443c785e507420e346268b030a821aec46f8725183e2a6c46488cf02121eb43d889810f921f6c09e80e5031e06a450340c7955e0ad43cc879f161a1e6c589866f14fa196c489800d0cc601e43d1879d16221e3c2fb83a1073e26e405381b30b3e0cfc0c087e112ee1eac526865910460a3c02180fd018e) (ReplayFast.packedGroup 6 0xf3c27d802b190503860cb879b0f321e7c5a3879d168a17dc1d0839f07360e541c6818101fe3f944ac898301c2031c03e8b51006629a438f8b890d7a2a7415a81ef873e0e5483640e18bda03840cb85f708d906063cc879f006207bc59382b913061e6c5a3859f067e15043ce8b450a920602331cc0b08aa2de215cc54101c21e6c3cc879f168e0cfc2cf81b3032e1e745a285f70bda0e7c1ca8111153a05f43f187ad10260ae40e082631f85150607081970f3e1e642fb85ed0bca0e841c68149035228740a6814f15ca2cec2c58bcd1306206446e84fb1712316463b846908a2031a0f7c0e10f361e643cf8b47067e167c3ce8b450f1e17b42f283a1071a1aec2a081ef029206a450e814f1676163c2c58735097e1dbc47087ad10ce13a20f7c7990f3a1e7c5a285410f362d1c35d80e1067e167c0d981970bee17b40be87e30f5a219c27583ad08d2031c38f8459171106060d982fb028226840be40e18f321e743cf8b4503de2c9c2a0879b168e1aec0c080e100ea052419f859f036605cc48a878f002205f4006811d0fc2011402387ab14d2260446382f90e4907be0c080e10f3e1e643d88b3b0b0601d440881970bee17cc2f681ef0a0e11c438f41ef8f3e1e6448a85f30bca0e841c68015001a008c01381ad0a5e2874598812d130620642828c8283031e7c3cc80e1029206040f78b2683031e643ce879f168a0e7c1c6839507363f944c182fb0a9217dc1d0819701fe25643cd8b47067e167c0d9878f0be61aec0c0817d0f561f8c3ea88c70f5a05043928867006a18ac2758afb075a10a20f7c7990f3e0e7c1c68395073620447f289830bee0e840cb80ff12b203843d88b3b0b0601d448a85f30bca238c0068a810cc600cc5348a71067218f429781ef166204b450e46638f321e7c2fb839f0742065c07f89590be62d44144807d201e198a540c7990f3e0e7c1c6839507363f944c185f70742065c07f89590be6179457d8913006a0ce45b3852f20aa2d82471c7990f3e0e7c1c68395073620447f289830bee0e840cb80ff12b203843d88b3b0b06238c57d803502062d9a526c82f076d238e3ce879b0bee17cc2f683bf0852141c08c86090dbd1ec62af80e100ea05cc0b7832b01c107be2f2838d074206b43cf879d0f3217cc7be802b0052260c297870d03dd14ee00f800c81c3065c3cf87990bca0e841c681a9143a1ec459d814f0b6e2de429d89830f321e743cf8b4505f615243cd8b47067e167c0d981970f1e17dc1d0839f02fa1f843d587d510f205042ee803101c2293229dc7990f3e0e342f283a1035228740a781970bee17b440c8c1f0e3e14ec23847b18f361e643cf8b47067e167c0d981970bee17b45ba9051130620640be8c1f0fce1c7c3d888e3150211c2828c8110f321e7c1c685e5074206a40928a1c979b1e643cf838d0bca20441d081a9143a1e6c5a3879d168a1e3c2f985ed0a920bec096812b166205fc26985310b1a1ba439a8bcd0d7a0a9c54e4bcd867e167c3b790510e412dd6080881095030cfc2cf878f0bda1794357860f1ee24172408c19716ea1e643cf8197072a0e7c4088263150209445e6504b80de00327e1c46d0c8d20460e08fc30f5620443cd87990f3e2d1c19f879d168a0ae41638a9ca09301c400642b98d7a0bd415c41818f321e7c2fb839f0742065c07f895910ca1f843cd8b470b3e06cc3ce8b450bda1aec2a0818109d601f41d684710cc53f0e3cc879f03661e745a287d51f86260c2a482fb02793f0e3cc879f1f862a7440c82cb17e13fce59886f302fd3f0e3cd87990f3e2d1c3ce8b450d7a0ac40cb85f70bda2fc4370871f1ef7141423848078fb222ac4034b5d836a2d722ccc79b0f321e7c5a3859f0b32271c08b8b269ee31e743cd8f7a9703232c3eb40cb8bee0e841cf80cb01f926e64118ab692ab20941c24823874201944dc4197832e1e7c3cc89150e17005c034800c8c8f0ad4063459d8c1619421f1c79f0f3a1e641cf839b0c2e19443068b810d1d0e063cf833d8f321a3219cc00700021e7c3cc879d0bca0e841cf839b071a00ac01681ad046a08b450e861b0c1a0f8c3288b311ff604b459080b517210a2600380010f3e1e642f283a1071a3fec0158b2116a606b405a8a1c832f1e643ce879f168a3f0c4c182fb0a9201e43cd8b47122a0e6c1ca819707020cfc19c833d138e2a745408183022e3fc404b80c712b2129446f8031006a00cc57d8a6914e240740e688e50c8e00b441141978f321e743cf8b451f86260c17d854900f21e6c5a3878f0742065c2ec859f0b3216744e38b27018e060c08b80a301322a7454089590d7a0a242169017143a1c2c392862b11be00d40198afb14e229a246fc1b5028203a4464c7d711961f22385c1b51192233c3d687b10f9220943ed80e5070a066c09e442d8f361e643cf8b470f3a2d1408b8a9d0d7a260c2f9802b004600a4807842d15f6255401a8b6c832f1e643ce879f168a3f0c4c182fb0a921e3c0cb802b004600a4216862b0e161c8c39286e90d5e07bc835470b8f321e743cf8b451f86260c17d8549036a01e43cd8b470f1e17cc2f283a1071a231c46787ab0f621f843ed8181027a271c0c181a9143a04b4598852f097e412c46f849b964e045c54e442d8bee17cc1cf839b046a109c48941ef8f3e1e642f985e507360e3429a82eb1662))) (q (q (ReplayFast.packedGroup 6 0xbec2a280e10c5a129c3c785f30bca22a445688ab110223343ec884b0e4604fc20083df8dd2146438f41ed81c21e6c3cc879d1692012457f862d074217dc2f9839f073603f44ad8147130a00d40f68b6a870331d424c8479164507b63cf879d07c61962024c79f0f361e642fb85f30bca010c4ad838108e60f7c24c8049084e185c0f6901880930e041ef80e10f321e6c021895b09520a440db879d16921e3c1d085f30bca0e340188049008e06b45368985144218bc17c85490d3222a445588cd0fb21c8c09f86e90e4907b613280430f3e1e742fb85f3073e0e6c21384210c16194c0f6822d0c7a1f843f18f9b16b6037c5be47e396c2037c5c147e18002001c12d8461015118f65d58f9b174112763cc879f0d250e063cd879916461274021895b074217cc2f2839b071a051c0d68985144202d45a9803314da29c431e8380893b038424e87990f36010c4ad8291036e1e745a4878f074217941c68031009206b45368a210c5e02d434c80e70f9722b43e2c8810f99010e1d085f7073e3dba020c79f0f3a0e842fb839f01fa010c020865881cb0a4425480e48e4b04b438fc53516691c463ce879f1f2d1aee3ce87990c321c322dac95b157629b22b6c79b0f32208c033806514422a5c60b408b801a022c046842d885a2a0a23dc2f905f629b402b8984885b1e6c3cc80e1057319c458940938f361e6448b85f70bda1c7c0498f890c02183c15c8b1108cd024e049879b0f320e842fb839f0736000435d847b005a00ac013822d01fa256c3928609085911ee3cd87990bee17cc7c486010c1e182420f8aff109a0094546437b95820ce638883cc8127024c19c8f8885a3004400640a3821a0032049c71f0f361e6448b80170126028c00641a58c1205ee30c860681471c7c0d2846101c21e643cd809b12b612a414880a31392005c03c879d1692245c168842b01c212a40db879b0f321e745a485f30bca3df4510837b164610ec5a085950b6e053c0bd87df0fd2239c4168873110615b42da84bf166a0f94297437b81c212a414881b7016a16fc07287c511ce216c23d42d1930a046c08e82fb0a921b6c46f8031006600d454d8a6d206a2bfa0d2c0e10f321e6c38f809b12b612a414880a31392024c00b8079122e0e842f2838d05a206940a48ab70fc218241bd87cb164605e40d68a208f971e7c3ce85f70bca126430b83df0ca10dee1d085f30736008c0158147189a141408e4179836e02d42df80e50f8a1f2c47388ab0fd61f940d1837b02f11f863cd87990f3a2d2407083a10bee17941cf839b071a1c9401b8025004608bc24c81ad14da2c8c510862f016a2ed20d2c7e103490b463ce879b0bee17b416884670a0a1b823f0c79b0f321f8c5a083a10bca0e3431587e1035228823f1c5ed0bca23742c547e181c212a414881b70f1e16540a7817b0fce1ec644087ad915a1a620d2c79b0f32245c006879b0f321e745a480e1074217dc2f2839f07360e343928037004a008c117849914da2c8c3178bb5034a1eae05a8a20806f03843cd87990bee17cc1cf839b046e109c536803715fd1c963cd87990f3a2d2407083a10be60e7c1cd802d004e08bc0a38a6d1576261235dc6111f691666070879b0f3219bc03d89c88a830e9c00a840b079513ae3078f70879b1e6c3cc8a7d079a2cd224dc8810fcd10fe30d8428885b1e7c3ce861b0ca50f360978bf2857317dc2f682b90c0d065e0cb89c51362056c4c94197832e27ec0a78ade86730e7c1ca861104c50ae630784708513099434941ef81c21e743cc8ae90c5e28f20cbc155029a28620c0c60f0c0d044e310868c8217078462540e18f3e1e642fb85ed07420e7c1ca8915032e03844e3818d022600440c0810b0e3e07bc013800d00da10fc07d840b00b507be1ca81970bda0e843cc879f01c2271c0c0871f022600440c689150bee07bc006807508d907be3cc879d0f3e2d1407089c703de06040858983036a044c018878f0a92413437485f30bca0e6c1c6802505d614d47f94181822607bc2f68197072a0e843cc879f01c2271c0c685f70bca0e7c1c68181000e008c01380fb1772320c0d68959143a02d459084990656160c0b84181872a065c2f683a10f321e7c07089c7022600440c689152061044e0f7819702260ae45c441138302065c2f6879b0f3a17dc0898f7b0dc1044e3cc879f01c2271c0cb85ed0226042c0c089150bee045c1e68289202a11b2144c7990f3e260c2fb839f0742065c07f8959067229a4489803305110f363cf8799032e17b407089c7022e2c9c2cc81130f3a2d14085898305f615240c081ef122a1e3c2fb85f308e20eb430784eb079a219421387ab0c56231c39241138f3a1e6c08981150dc10ae60c087990f3e17dc1cf83a1032e03fc4ac81ef0bda2db406f8bb90572007c23842b98f321e7c2fb839f0742065c07f895903de2db42f6839501c2271c0c6806d20b6260c0198a69030224541cd800d005210b4581822c83031e643cf85f7073e0e840cb80ff12b207bc2f9839b0e3e2db40c08a69006641620f7c7990f3e03844e3879b168e1e745a286bb0d7a126a0c0c7990f3e17dc1cf83a1032e03fc4ac86470e3e1e6c5a3879d168a07bc54e86bd16da2e2406f8bb90bda065c1ca83a10f321e7c07089c7031a01b438f8b89018e24541cf826308b200740e88c59001a) (ReplayFast.packedGroup 6 0x1e745a482fb169a03843c78b6b028201443d887da807f00dc1e8879b0f321e745a480e115fe129c3168545013a100442488ab0fb202445a6803f130a0bec0a0403f8f321e6c01f8a9f01c21e745a48aff0c5a02740488b4d094e151401b83d10802211c465887b0f1e0e842f2838d022204240d68bed16522724510819d0b36177201fc09d01c21e6c3cc879d16922bfc316809116d6013c0088b4d0126323461b84a70a8a00dc1e8840110962204414803f122e1e3c1d085f70bca0e7c1c682f5056600340d68bed0ada28840cd80fb070a0a444ad40918f3a1e7c01b861b007e1e6c3cc891707da19640708aff094e2d242a283d10c5a100442488ab0fb2212c44088ad1052233c04983a10be617941cd838d035a28840d8809f0a5202445b6814716de261438e814081231e6c3cc85e5071a0e840d68a210362013c01f879d1692245c070878f0736004410e800d0cb60bac5418ac105160bc41af8385056a094c19d824f162627240488b7a813f1e6c3cc879d169203843c785f30bca14c4374872307061a6204ec79b0f322bfc1d085f70be60e7c1cd803101fa256c01a81471309023e5dc8bb50e322ef2027c04f0f321e6c2fb839f0742023c07e895b036e007401b83d1007e245c2f985e507360e340a381ad130a288401a8aff013a0f7424e82c7001a08fc156409d8f361e643ce8b490a920bec049839b071a2cd409685bb17e204f43e988e710d61474374871914fa2fb456085d705d5013e047879b0f321e745a483a10be60e6c0a389850a920bec027408b8a0e138c594404f81c21e643cd85f7073e0e8404780fd12b612a4148801d007e1e745a4813b11be013c315862d0c5e2a6c57f808b14d9013e3cc879b0bee0e7c1d0808f01fa256c00e8037007e2dac02784090091023e0e0879b0f321e745a480e10062023c028809f00aa014c53689850c5e0be404e81b50a92201c0a0409f811e00dc205809900a200c400e803f0f361e643ce8b4901c2256c04f862f14da015c4c282fb0a92237c024c0790f361e6448b85f70bda012423889c900fa2c4a04fc7990f36256c0db808f0132014401881c10f3a2d24070878f0d3222a445788ab105a1f64404809d14da015c4c282fb1551027617c820a811f00c401b83d10f361e643ce8b4901c21e3c57f84a70c5a1514200884b110222b4047895b05221a62047c3a10bee0e7c07d8037009e03843cd87990f3a2d2457f862d003a00fc48b800d0ada2fb2027c79f0f3a186c82f40418c4a3d3a01bc7990f3617dc1cf83a1008203f44ad804f006e023c30e8f32811f023c3cc879b0bee0e7c1d0804101fa256c01b860b0f3e1e741cd822d2089013e04e87990f3617dc020803f122e1e7c2f985e5009e109c30b868d1e8a1262027c04f0f321e6c2fb839f0742010407e895b0f3a2d240708aff0c5a027c5da8b6b01be2e1a04fc08f0c261c42047c04f0f321e6c2fb80410f3e1e742f98421011e2bfc426860d1f2d0276027801f003a023e2fb879b0f3217b42388a071625013e01f879b0f32245c02789b91441013e01f879b0f32245c00b8b0d0f361e6402789c900f203842fb839f0742010407e895b09520a442f685e509322c8c0bc8149029e2d047d8858e809f00fc3cd8799122e013c006809f013a10b2027c7990f360384047809105722a0a020c79b0f321e745a480e100620104316862f15fe29b4028805700aa26144ad82fb0a9212a402788de811701e43cd8799122e01244e4859900fa2a0c58981cd07720482024c3a10bda0e54024404f80f203843cc879b0f3a2d24020862d15fe18bc536805512b612a402b89850a920bec0da804f0bee17cc315841f00a200c401f8917074217b42f2839502821f5c46587c901ce022c006811d202a063424c815f0f562c8a045c0790f361e6448b83a10bda0e541dc8b1300fa2724024d031031901063cd87990f3a2d24024847b00920144020841901321e643cd808b12b606dc018822711021f340748381115e20b440487db0f3a2d241478a6d00ae2aa44c2438181c21e3c34c428f80f21e6c3cc85f70bda0e7c1ca820b038211c41318b1300fe2a0a113c04901320144070878f0f59022e024803f0f361e6448b83a10bee0e7c026808b01f50266018879b0f321e745a480e1074217dc1cf85db0bb212a4251895b162603ec02a80530136026403c8a6d130a2a0c4e482f906762d72020c5f70be6012420f801500810146070879b0f320a3c1488a6d00aa256a024c7990f36012401f89170022016c00685f7073e0e8403480fa80931e6c3cc85e5071a0e840d68a21007e245c3cf879d0022010432c822700a2256c006804903db2e6401f879b0f32245c006865b150609440348b7080931e6c3cc85f70bca02d45918077093101063cd87990bca0e341d081ad144200fc48b85f7176a319c5f6818f182e003403a8380807f1e6c3cc879d169203843c783a10be617941c6804915fe129c316854503da00c401381ad144201046338bed07c6261401f804512b629b414882f90d3222a445588cd07be1c8a1f1c1b10f361e643ce8b490a8a0384316878f0be6179417d812d166a14d437490390e4501063cd87990bca0e341d081ed035a28840d88027006203843ce8b4900922bfc31684a70f3e1e3c020865912b6011414889850d321e6c3cc879d1692)) (q (ReplayFast.packedGroup 6 0xb6c5f645d98b6a2ed22ebc79f0f3a28ac516862d144d16d65d58bbd0f3e1e742f985e5172214d416d851915662ac4317862d007d16767c281e68b332ac42b6ca290c5e2aca2a2c5f30bca0e6c1c6853505d6057a28eca5114a618b451f44eb8f3a1e644c08a6a82bf1e743cc815e893b14645f6415f82be127437886ef150912763cc879d02be05fc3798a9088f73e840f4442d8c5a296a212cc93191213ac62d44239f0a07a21f1c88f0bfd0f7e44385fe879b1814284850f09b631ca0cfcc7500c618147af8205033e2d8a1c1cb4314ce18cc57c438180c618142fb85f3083e3e3c213437b8e921d0c01b433987360e3415c42f580320762178d02b191d0ae617582ae856b10ac331856b044d0a3e46a8f4d055d08fe1fb83b2844f11545c640638bee1794037807700c6089c3cc879b0eb61e7c11f8692851724f44a680b91259089e1d0806f00e6405c034839f0bee03ec03b80030c021e7c3cc85ed0bca163c30b86230c3e188424c869304ca08ec11f846d044e0a3c1458c7b188a31e432e86a90bfe221c46a87fd03ca07ec0ec8f5e851717b41ca83a1031a0a2c15a82b90ad624ec4a8808112490a3e037807300ee01a43cf87990bee179431084990d2608ec11385ed08da08fc132861f0c46163c1d09017051e07ec1788c7b188a31e432e81e50d523e12178c5ed072a0e840c682f105172de45c68b8b05162e0a178c2b5057215ac1788a7f1376020458042b998e211e422a8b011366053c4ff42b5984e301c23c8455018e2c043a48ac8851f01bc039807700d21e7c3cc85f70bca188424c8693047618043cd82270bda11b411f861f0c46185c2c783a1202e0e540c6800303b20a3c15a8c0b18f6311461881971ebe0944512873d14450ad615a82b8851f0a3c5c142b58f3e1e6c15a856b05e22c6c58e866f14fd0bc605a845514010ad61cf839b072a0e3463882b518750ae65bc8c0717f20ad623c845504a229da147cb79170a2e345c5828b8ad61aa47ce42278bee17b423685e50b1e1e7c3cd8b71175e2e545e2856b08aa07b65838b050cde29e20e7c5ff1e7a0f5a031c62109310186031800100c106760d982f70281066e36b860682f30a7407d415f950e2a4c54741478286048208ac3ab02e2136c2e781ac808b01140a3410f884617c4212410d8956401a04fc4b30b4617ea04ec7970d31024e25d80fa812300543058b08811f177c2f1846c811715342e584ad0bf5014600e901080930eac27e84d880730bec2a485dd1fd604f201bc0370072008c037879b0f32245c16840398f321e6c2fb839f0742014407f895b036e1e745a485f30736051c4c282fb0a92012446587d700722bfc01a814080731e643cd83a1073617cc0a389850092232c3eb85f7073e014407f895b0f3a2d242a482fb036e00e45368033028100e63cc879b0bee014401c85f3084200dc015806f122e3e4c01585f7073e0e8407f806f0bca0e6c1ca838d045a09d406981a90656015e131824080931e643cd85f7073e0e8402880ff12b600e407084a9052206dc01b80b10be617b43e480e701ca00d40198aff14da11c42108b130c8e00ac5a781cf0091014601b806f0f361e6448b8017001a005c01c80370f361e643cf879d0bee17cc1cf839b005600a42108aff109a1964116860d04b60b1c0ee4039806e007c037879b0f32245c01c800c807f3e7c0f3403987420e6c01b85f30046051c014803900ae182c3cf879d0bca0e7c1c6803f05d6186432986bb045a14bc16384fb024100fe3cc879b07420e6c01b85f30046051c4c2803900ae1e7456083390f3a1e642f985e50a6a186438740398f361e643ce8b49122e03842fb85f3007e014401c862d0c5e2bfc5369003084d00e6028803f0f361e6448b801f001a00dc3cd8799074217dc2f9839f0736008c0148b6b084e08d40a38aff14da00e44c2405180de00da027c275049100fe01b802b006e1e6c3cc8917003e412a01bc79b0f321e745a480e1073e0e6c01b804f007e014402b8bb50c5a18bc57f8a6d081608da02bc79f0f3a186c204859c80a300fc01b80930f361e643ce8b49074217dc1cf80510082023c02b895b01fa00c420a809080af00fc027805703da1374027803f17322e8c3cd87990022005c087811516a62dc44c289c9006a00cc03d89eb0769015e049803f1772013c02880370f361e643ce8b49122e0e842f2839f07360e3459486bf153e135c0d68b911442015c008810d16a6261401a803302562bfc5368ac107ba08b40f5849c80af00fc02781ec80a300fc5d1809317721e6c3cc85f30bda022c5d9403f806e0e842f9839b007e014420a814700ad026600b902280af1e6c3cc89850f321e6c2fb839f074200dc01f8051082a03f44ad85e507360e340d68a21016602d454a8b2307ba2cd435d812d079a2d5c560803305d607ac5364053802e0482028c03f009e00dc3cd87990f3a2d2407083a10bca0e7c1cd838d00a218bc536823700aa015c4ad8985035a288405980b5152a2c8c79683dd06f5014601f879b0f320e842f9839b00a22614029814680a31e6c3cc879d169215240284053807e00dc3cd8799074217941c6801100a6256c0d68bed1442063c05a8c17164601cc7fd4051813a00c404c8050813b013c3cd87990f3a2d2407083a10bee0e7c1cd80fd046e16d2028c79b0f32) (ReplayFast.packedGroup 6 0x313c31086891f620ae4059406382163ec40cf80b10086187c0f08c970c4231b430b8c8f0d12099403186050f3a1e6c1d082b909d6057c23c8c79088e0bc480b85d7047228dc157838305a607a4401881f111e1094216817f0c5e1cf45224425821612fc1fb85450849175e275810b1f62325c25f86010f3630e40f2865d1006207c44785ff0d4a1cdc21283f714890786021861f0c2e1eac7d88c9104ca078444388d50ffa18f215cc61f07360e3415c85d68f570e3430f839b0f560ae619582b88f573ec402186210c3e1a242eb80b28e231c6437e46338cba3d02216c9fd016a252a0afc79f085a057c319862f15d9057e3cf879d163e18c457740b389d617cc2f2839b071a14d417580b302bd175e08586210c3e185c03186050bee17cc2f685e5083e14d426d84d70b1e0ee422340438c42185c021444b840a079a021c0430f3e1e642f985e50c3e1a4c6478535089515163528710889731b4239810b1f62325c0cf84bf0162181430085e509b6135c08684dd1f2a0f5c32e883b107a234c46a882f110e17fc35283b50849010e310804285e3160c225404380861ba42a240438c2e18843cf87990d26010c178449d87b6122e37e8841079b229446042f1988611cc178851917a90bc67d88c510d52310c1ed883d11aa221c38840438f3e1e64349804305e10efe45288d885e3319c7d88c9108e61ba40f0888711aa20f424e83da83c3197417840438742067c058806304920cac80b86e907360e341e682eb008613ac059c6f70bad010e08586050a12135c0cf80b100c61e742fb85f3083e0efc006804301661bbc379848a81671eac0f089e70166250a3d5c9d1016624da1e6c5e50dd217cc29a83cc8daf081401f43cd8dd21e741cd838d0dae0bac1e681e10de2296a085c62102151c962b48a0e8b33009c006410b8c46042a28ec025001910b63cf879d0a390f363cf879d0b3105fe3ce87d91461042e30f810b18da1c940858c6d0be61794296817f1f62325c0cf80630c0a17b42f2839b071a0bac2168689079a11e463c844b0b1a1c7e19582ae879b1e6c3cc85ed0bca2c6458b83cd0e7a16341958ad0885b2fcc0cf80b10bca0e841c681ad00c609244eb832b031e308a0bfcfb1192e32242f985e50a5a067c05880630c0a1e7c3cc83a10bee17b4132824504921a4c19584990b1a405c61184490ad228dc50780b312ad057e3ce842d0fc9042e08586891f6217cc2f2852d07360e3417587cd00c60abc3cf879b0bda179419582390b1a3f240af8a6f156219bc55a415f8bca17b42c687990bb61c7c3d58b2c82170e6c1c682eb0742067c058806304920cac1cf85f70216091412d80fb1f8a18047b485f30bca14b40af83a1033e02c480b85f30bca14b43ce879b0fa605fc2b686ef0f622af4638876318d51f4e3f0865b85b62fac0828bc88c8f196c621456d928202cc4f1410b8bca018c2f6839b071a042c13286890c8e091c196832b0b1a3f2417585e5073e0e6c30b822f0be614b42b647ad889e3dd22b6c7cd033e15b46258bed18ea0b6c633847908f515b63ce86d70fae15b438fc5e50bda16343ce85db0de21eac595464787360e3408582390571176e3238c5082170e6c1c682eb021510b63ce871f1f2210b2085c0631f8a092419582450c2e17cc2f2852d02be067c058879f0f3217dc349849900c618142f285ed0b1a11243f5839f073608bc08585d70f59042e08585db0f3a13ac37886f70fa5042e3ce87990fde13ac0858a468fd717dc2f9841f07721faa3f7c6f10dee2bca3f5c601073e0e547c58262833f188c0cf47e9812a098a3f2c71f15e618bc52047db83961f1e2ff8a890fdd067e310819e8bb7176c62547ab8f56414c60947ab8ad2159460540e18f3a1e640708b3f0c5e29922dac79f0f36038459c873d15b1067e3cd87991f5e16d430f819e8e2319742ff43cd8f361e6458b8b190e762c521c0cf9903d1067e13e871100c6092419585e50be614b43cf87990c2e1a4c1c08473091e067c6388c6d18c6301c62f86a90ad219847b2419f8c0a018c3e385e50bda16343f2819f079a1eaa0cfc60500c61f1c3ce819f1896311c5fe871f0ad22cac3178a56879b1e741e6850f1902304c275856b0dde1f6c57b863114c11eae3d58c228fcb322c0828c268e23181438887e509b51f9e79a88308fcb018c3cf87990bda179413e86930492123c195858e8e8f2a8c1db47398ad63d920cfc3db107a235442888870fca13ac0cf87450e8e17fa0cfc7e509d6067c2ff86a9087231e20cfc79b0cc21ce40cf8a628fcb305c63a87e38cc215ac21c45b58c3e16d23a9c7530f4b1e9446b45b597420e6c1c68617176a0bac2da47e1988e04145fe47db8f3e1e7457a8b370c66297a3ecc62f158d1f2639287c918d91c963d887248faf1e7c3ce8b2f0de22ac23e9cf9114b51f363d887c998c6144c5ed47b18a1e14645f5471f8f3e1c7a3d6cc81020a305a3d5c10519111e3e0828bb2851311cc144438389d61e7c3ce83830e7a28c4570863315890e0e3cf879d0f360e0a392cc890a222fca38fca591f222bc2275c79d0f3203844c084eb0c622bf2388c5f30bca14d236bc79d0f320384599862f14b91aee3568c888d3321d41fb88370765198e44585fe8cb70b6c5ed45d78f3e1e742eb8ab9154a18bc553464785b62fd231ec1e90bb7)))) (q (q (q (ReplayFast.packedGroup 6 0x289e27d84d6944b13d426c4a239c8604046f4482188f2208250ece810202389a410c82107ad281e22789ff911217fc429903713fb10dc2af84d913d713741db487585b607a437f826510e9216e46585ff08e640dc42d49e78c3622c24f1c50909ad255e284895693af182c4e8c3ab1393185c30349c7904e17724e2c5710af217ea4dcc54d09ad26c634b8676934315c44c9c4f709b1261616d85da930716ac26c498189e613624acc4f909ad255e2af8424914b22242ff8853206e22924a6c1031b99252e0828e3c9287041471f49419f5a0f6249ec1031ab924ee0818de4926f040c70149178c3a09bc10b81f4922b18243034913880a0faa473c61b08120faa472c201038d238e0818df491c300543c748dd89560f2a46cc1031bc5235e16d81e8851f0a3c1ef48d587e213743c7481d88e621d23f6c7ed1039234e3d083d89197113c51c48c79546175a460c54f0e5d22fe0818de0916b185c458c3a50c16181a457c01100bd22b67a98434915708047c148a987ee0f62453c311055122961db84c5086d20ae4158780913b0fec1ec4893886a11cc1f583f10bad22461ff8cc48d8f1c64363488f88f23d6c21a488d863a0ab2445c4731471221e2ae8120910b113c7c3488382063762440c6c10cf521f6311826f041a07d243dc371035921e606f808690ef0ac43714873895e21ca43ac7790d2921ce151900a90df081c0e3486d82063852435c1051c89219e08181051bb121960818dea90bb0a040fa485b87d621361f883b286a30d443bb484b84ca212634b8690908f20cc3f0867a90870e940064181874a060241ec71907be22f437e4837874e18847dc482f820a20b60818dce905721fc4754829820637f2412c7610d2e19d2411c32f0559208621a881f87e211341e5481990ba0eda409c4550869204615682b10fb5203617e82ea9017040c6fd4809855a0ac40e5480788f20f6a402c183002e048a0dac7af0bb900e60da803885e301d4178419d8a860672022c30b0089051e008814690071e7480f4723860a3f82327c79d0c9d06ce3ca872282fb06cc0be47818f221e02390c7950e4103a60db80e8828306d40a0413d836a04f209fc1b5027d1dbe3c9876e8ffb220443747ed91021fb23ddc81f0f751efe43a87be8f7321d43dc47ef915620323f5c8cb10d9041e47381068fcb229445a47e1917e22723dec8bf0f791f6646a88928f6f23543db47d791a622c23e9c8d3112117fe44685fe8bbb21f42ee47cf90f617723e6c8790bb90e1643b85dc867b20a41c241078f9e041a0d8c79f00860cf20d0c1b10341068e0d881a281cf06dc073410d8b8a04323e4c79d1fd105e60df8178812706fc04940e5836e03923e1c3a511c91ec6182901c8f5700647dd478f874a3f9a3c6c79b1fb903fe0df80fe81f306fc07c40fd837e03f21e5c3a5079503ee0df80fa831b06ec0c644478752111a0d6c1b9035906a60dc81a887930e941e443cf874a0f3a26bc3ab09ad13561d584d4878f0e941e343ed874e0fb21f4c3a707d10fae1d383ea89b30eac26c44438752110a222c3a9088911261d484488eef1e6c3bb47338f3a1cca398c79d0e611cbe3ce872e8e5b1e7439641a78372069a0d5c1b903551dd63cc878c8ee71e6c3ba47718f361dca392c79b0ee102461d280908db70d3c7f846bb80ee3f2232dc6231e6508261048385104a191e46588048c7b0e142ee8ff7105518ce41083848be70e14416882a8bb7080c0f345d98cc2143c2b28f5c8baf113c1d9454589ba0ed2296c267114e239c40544eb9e761fc226dc6a90d7510b644285fe81bb01bc13a802901b9013e037804e883f1e9c21c855f083e10961d584da883f142479f43b1a0c20f621d0cf5908710e0e13a802903f10e0641d88d314990ae683183d683a70fdc1da417fa0c20eca08ac06f01b902ce02187990f3e1a3c13e85f70d1a179424c80b302fe01dc1d0838d0b060cac08a417f82fe010c3ce87990be6179479c419f87ee0ec20bfc04301660cac79983388233010c3ce87990e1e1c34169850908f502ce3cc80430f3e1a34347826508e63ccc3ce80b30e1e1c3416985091e6211ec603810117b5042e43a87c28167010c2fb87990f3e1a342f2868f04fa12641d4817f0c0e3ec403b826508e63ccc2f9839b071a14d417584db09ae0aac157810d09ba0ac436d8239016618343058119022e02b4085879f0f3a067c1f8865903f6074c5be8c2b187e116457541d383ca20044018875103e210c44781d303c231c43198c6a83c314641ed41d397e218cc5fa419f833e2df461581d3187d067e0cf8c2f18a62e0c0e9c45904a241020cfc3d7070220f42ed82db11aa2fc4443863281671b6c1d09017033e07840e9810b0bca17cc29a80b30571074e1cf839b03a608ba15cc79b18ce324460b8bed191a063c28c8763142107862fb85f3077a107a0cfc39b071a0bac2ec8ba082ff010c3ce87990be6179479c879900861e7c346868f04fa3ec41d0901704ca11cc799819f0be6179429685ed0b1a1f240bf8c89192e2fcc611818f0e49067e3c78b9482ff1f241cd838d05d617cc2f2852f033e05fc3f0419f980e2f6c323818f13c505fe32d847a8087010c1cf839b071a185c311861f045e0bac0afc2c70555042e611810117e5010e311804280c70cc43ad40438086185c0318c4b0c3e) (ReplayFast.packedGroup 6 0x3f221cdc44d072b11cc223438d96221b1219cc6770cea092c2268b2a856b010450b428f829e26ba113c3b7206e22da0f6c2b10d910756364903d117106c656783b4823317041b2877e81c316140b540d189a6162a066c2510cf5032e24d817c818f08140f240b388e63d92054c51905b600fa031c9cf149e02d449a40438d5217fa01bc0b3074e00dc584404195ba05344e14037806e2c0c0318c7900860104639810317c5010e581803700c631e43cf879900861a3c132868d08e617dc2f2849918be25dc08c8c4480c7196c5818037188a1e64021879f0d1e1e6c031875b18f61aa432e8265051d018e581803706563d2a01bc03700c6005c0544063818e018c01b80690f3e1e64021868d08e62c0c3cd839f07360e541c6875b048e30ec125865f01962c8c648860b1116317421a884f1ef23d4444c81cb11020eda065c0630cbe1e7c3cc80430d1e196c62880c7073e0e6c1ca838d187602cc132868d08e62c0c1018ae31f06200457d88570c1e222c21a40a9818e018c3cf879900861a3c32d80b304ca2c0c2fb85ed073e0e6c1ca838d0152119c305860f1f62314457d8c911876080c32f8f82818f00dc0348b030bee17b47ef801904b602a412340638f3e1e6402180b30d1a1e74063806300020f94054870d0195018e01b801700c5032e32d8338815300dc03480b30f3e1e64021868f0d1a180c11c80a90b32032a063c6610e6a1e7c3cc804301661a34581879d0bee17b422684670782183c06383e50e1a135c26d81b0818f17dc58185ed08ce0f14031c03700d22aca01bcfb1019a17b42f28b0300c6163c2fb846d0cbe0384063803701a1031e06380cd03a900de066879900861e7c3468473006e28e2070c0c70c1a184430980cd0bda179458180630b1e17dc236879f0f32010c34781d1047207540708b3283ab02cc3cc80430f3e1a342398af91471031e06685ed0bca2c0c031858f072a06342fb846d0f3e1e64021868f073e0e6c1c6826301a2031c61d8c27171a094413e89970356053c4e940c7872a0e7c13180c70f3615ac39d8bf914f609445bc40d18f3e1e6c0f640cd80c61e64021879f0d1a11cc11382b501a2198421c860f08aa2e2435287a680c7018c1ca839f04c601cc195824680c72c0c2fb85ed08da1e7c3cc80430d1a11cc30986110c1a034406380cd00c6323464a865f14961cdc51c406380c6075259ac899109d018e0668b030bee17b4236861301a2292c06386110f32010c3cf868d08e602cc031865f1471075630980d10c1a1e64021879f0d1a11cc648865f0d4a28e2066c65b019903461cf839b072a0e3422a844f16fd03363cf879900861a3c346860303aa03440668f9283ab18341cf839b046a075458185f70f3e1e64021868d0c06179424c80730b312cce3cd8c8d18ae305c3b1844f0ad62c1a054c06901511af642b87f68d631ac435e842d1ef20722598c45114712c3e7fa87ce961740dc1da4a4b8f3e1e743cd8b0b149618bc5874b2f80ce060c0564b2d8cd60eda318c631038d073e1fb81ce965701dc12384490622157c3a84b298306048a593c7e10cf12c8e648860919290e061c083da9643080401f4b03960602ca58fc0750b0611224efc9f113be04bc4b34b1d80ee091a58dc07704912c660358461088d2b9623c8ae4962f00b41f642f584b60bd258ac3650f012c4e1d5860694c7004c531488b98f6113c62e41b1911606c2588c7d708592c26021860695cf141480040638f361e6439b806315f52b8e10181e494c708440ec45b58f52225a1bdc2d303df0ac415540e18b6a07bc1bd80e09477009c55645b58f3e1e743cd85b506f61cec5718ae70c5e28ea2dac79b0b6a2c243178a630e7a28d2584c79d0f362cf439e8ada960b40fc1d94b0380861e7c3cc84890d191c46351871096031a9c27184d095ff009c1f64afd804e0b4226dc4db15f7325435186a7192e01046454af995f6325c0208c8b0d4e2be257dc6a315f340a464a47cda09e1f32551caa307692bde57b86fe8df71bec57bc3cd0cc52bd6039833104912bc6195824895df40ec0e34aed87be1f6431c4ae985563cd453b4ae59f4610d23ddc7bb10891d161088ad0806f1cfc3a2803695c30fdc5174ad1804a07d20bfc3f702fd2b2683083d682ff05fc1eb4ac786061cc2562c18d06960482560c34503192af62d0858e957700b40fc4ab98aa6152c1f34ab78fc2222231ac7190c692ad628783da9567180c0064ab1858e0ab2554c509154f137426b484d909a2a5a552c78705d52a7e72681011be527f622789fc953b17bc2334a9b86920a4c1d14a978c420faa54ac75f0eb6169451e4a939826303c1d14a918e3218e2547c4e30d912a3638c86c4951312d48054a8786de0aba542c1bd0bde06ec2fa8a838a0e0472540c2c1111929fe1e687fe94cf18745334a7d8d2e18da53bc2d303cd29c623c843494df0fe46654a6d8a1e0f62535c5a908d929a625783ea94cf084c0fa45d787fe175a532c2c90555297e30083ea91c31064470485b889e216a52ec2d30555296e0808e3e94b338fc0808de4815f04046f140ab815e000c0554a5389b2135c28f89c494a312044894a4d9aea04046b04a478ebe1d641a38776948307ac32c4a3f801e017a51ec34d0eed28de341865894630c0c3974a2b945610e2516c481081a0faa515c55f09b1)) (q (ReplayFast.packedGroup 6 0x32245878c8b029a16fc2dd8193124a26ec4de82dd050a1a2c3848998991706fc0dc892f11920a14509868113b132260df81b91912053449788c9093e284c33f8a08991306fc0dd89251192127c4df867f13751d9e2f783930e6a1dcc0dc81bb19121d9c4e14c89829a167c50b496b837206ec0de896b029a258a587c79505f6152458781b2990306fc0dc81af037606f44f9894915ba26a44bd8adb0f26167c17d85490366233446787af11922b6433f8ad30b7e127c43f464b8bf20e74325900a856b06e40dd81970bde0e4c39a8773056a32040dc89f30376052c4d442b5837206ec3a4873d056932060dc81bb0e760a3e14789f898f706fc0dd8393073a098c034801b014d200e604845516ed19163688732842f0ba415582e90f0631ec311870f205a3f1c184864519021d6419285c31006085c3698607075200241d5858b03f217bc641c26f0745200e2e183090a9e188c0fb81f3000200b4137852f0746134c56746458c461e0c1748c81064a31ec38786cf042e07cc13783a30bde28f210bc62305d21e0c3878fc70a9e1ccc640832518f60a043228803042e181c81383a3201a0ea41d385f90931320617482ae98f70c74603834d055131e63ad82af055a0dcc4064c779896357263ac29304c531ce18d82ac98e30c641564baf98b62eba636c60500464082635c3f711a5319e2d3818c98c70c2436a873281ff0a7407f4c5f84fa092262ed025169a2a5a62dc3ed095a0fba334c6690d91316622484ab1f91315e16082ac98a700541e44aff88162bfa628c32b1561313e1958b1c9683138c36345e184f209ac1d1443f855a0bf415743e98bc2178c1f7843f07d11e8e1b381dd16821e8a529c4ab0f32109452984d8885f0ecc21783d6989b0c9417382ae9897003c7a34c478c3222c23f6c02b01a9068e1ad83170fda068a622c251038d310e3c19026987f188c13b8690987706fc0dc8faa98733e9c0e34c37840228ba618cc0507f22d62617cb5504022f2a615c7270dbd309e3b186a5156f2adc33d4c23837e06e40dd80d301b2000421d80a6834305f40d08f670fbd307e0dc81bb02d62f1a60bcb8112a9304e30487270cad302e26e82b1023d2d7e1ff83f716bd301e18e875a97fb0c1417e81f694d30ffc38c83b514d218e206dc2c700a103462d085c301a1036606c800701b52fe618d83a297eb105401383ea97e7016402f84bb02f12fc61558341055d2fb602f80590a9a12ec21c48c9852212a404e453785f6152409f88c901cd14ce29b85e10a65129625285970f9d08d617f829503d608d22eac5d503592fae3518af6835706ac7e882ae83570dc459e81ab0b9210925f1c5530a960fb25edc629005a16442c785c50a4a0fba5eac7150e1e148c39942618b4e163212fc25f04c20e8a534d03711291a863508a6920152f36014862310b92f262478446978b153c3964bbd8f6a00ea5dcc21100260094306861d14ce076c5318bb583ee0dbc17e80369767184c0ed4baf88520fb25d5c3790baa06aa5d1c5a50ee52e861228003000e2e840fa48738c4621ca5d0c60103b12e6612a8b988477084c3068003000e076411d8a669733096430e82130c1a08e453381f300020d9c0ed82fd07450bd612d82f4972b12bc341824504aa402a17ac245048e1e7417a4b9184b611c25c6c5c70eae1dd25c5c37706da2c6a5c4c36f06ce2c6a5c3c5d1170b0dcc3ba4b7d8d1a1a5414cc29920152d362e18b4c96f711441d942f58032096c17a8b7b16fa07723e6c7cd0edd2e0e132824496fb0d045be48ad88a222b41db4b7f963a09141b48b7d852a0e8a5bdc25b00320bd418281dc96f3109426c854b0a692dd63b1874e953700b454d4b71802608445b642818052188c14081f896df16a421c4b6d83b20d240ed4b6b842618740ec800103ed2d9e01683ee88df01dc223446b88de17ac2354b638e1e1c542a7873296c30fe41d94abb8c522aea5aecab30c712d1603782750052188c5a2804e96b716042124b5784920d0c1224b5384d20a8c14f81f5000e09125a8c21d15a12d3e3118694969b153404f4b498c5200b45a4431f863e091a5a4c1f5168609225a3c45f080e10e25a2c1f5168709141b38b4185fe2ce259fc2491672091259ec3710b9e06b259dc36b03592ce614d834307452cde109861d0cad2c0e0148b02965706fc0de802500262caa599c1b903760cac0b44b2b84220162591c1bf03722c0a584c01d037606f47eb4b0384ea034a57dc01702392be600f811c959f06ec0de811c95673eb444a4a9b8c520faa529c54b149f172c21c4a4b8c3e1e0c38648738d1e1a5443981f494731604224416786d617240b381a88fd30a743f446f39e6a3cec1ec86f303cd27163838a30935f153c398464f8c2e2452186c30d0c9d265e2e6897786e61c243ba4935849209141a1829d04c5222e15280fe8b6b081431c85b503cd220648a87768f4f1574399479f8b0213623cec069048a0da4123479b8bd617a42ef8007000200a4016852f0f321dfc2d385ad09b11e662d185a909b11dfe05680a7053a03f2391c5e9031213dc091811d060e3f4a32dc06b08c6111a01bc037153517ee01b8a528bef00dc4e2409f806e027a045c037011517b601b8ffc8bcb00dc80444db806e1c8a24dc037202510e601b85fa874700dc1d143c58dde0f6a1cfc55f08e6) (ReplayFast.packedGroup 6 0x27744f4868b0e12109435d8a930aca3022065c1b9037e24cc14881af01960cf2071c1bd037225b448182ef05f627a415a8a1e816f09940df81b908e603a201cc035037206ec0b681bf072617bc01c8773184a02dc0718a1713f224cc3a48a210d0219fc07280e913b9038e1ce85f9037217bc1c980390ee600d40dd816d184a02dc80585e707161d8c60d815513e623e439d80e313f505562f381b907161d0c39e88ff1432038e0d28774816f27d45098743143500e63af80b7037206ec1c985ef037a038c07289011416286c34280390eed03960dc85f9073a402c33f88fd01ca283205bc035037206ec0b680e30ebe11cc0df81b90bf20e740aa900b0d0203645c98175126602dc4ee4175837e06e41c985ef0eee05d405b88ef01c905d647b864e82ab11cc0df81b9126205544ed80e981b203a20aac5ef072606e450d8777120206f40dd86870071038e3b0875c808306ec0df81b9123a00d40b683930bde01044c887730ebe038c3438685130e03644c680e9816e2e4a071c5ef07261ddc0dd81b911e606f401cc0390336047a020c1b90376263c4c4816d006a1d843a1875d184900e636c8606806b00e40ae8034807300d40dc81bb0072054c4c4403982b200d60dc81bb02aa27cc01c8ad9006a0d941b081970d022a2a01ac1bb02aa26a40dc89f3121e17e41ce803915b2402c0728041067e167c0de897b006a2b6c2a482fb01d206fc4a480e3035e05d40cb85c10f0223ac476887f0be6127c1428ad30d062a2a0bac1bf129206e44f981af0d0219fc5458ad3050a16fc24f863c8233170458a40e5872617bc3278776807306f40aa897b006a2b6c2a482fb01d2243c0dd89a9037e25240dc89f3073206bc1c985ef073a0a44254803900821ddc08c80e5066e0cec0ba8a9914ea237c36c8031006628d40e687b11fc608da08cc90f037a25ec0df8949037227cc0ca819106c20d7c29b8a8b1542193c0188033046a28d2072c11909520a4431e833d02ee1f1480d80e5031e04f208cc291023100e6148854905f60cfc01c81198332064c19e901b027900e619f859f09520a442a482fb0c7a064401c403581d2055448781bd12f606ec4d481bf129206e44f980e30bea0e640d783930bde0c4c01a82f705de0bcc51a8aa11532192c15a8ad9032e12a42e0819d0eee1cbc18680410dd22b0c2cf8547023106760de897b037626a40dc89f3035e1abc36a86cf15aa01042cd85430f9903a60aa890f037227cc0dd83930bf217bc1ce87970f221e4c56c81970082402c33e8880806b05541c28313051a06f44bd81bb135206fc4a481b913e6038c2fa8399035e0e4c2f7839d067a40144aa87c5203600d4827864715860dfc51a8033033a2b541be87770e660104315864904162b640e084a90cde03a453a807904c50dfe0aa838506260a340df894901c6192c1bf84a915b10e1648781b913e606ec1b2835f032e0ad45504313837605544d481b913e60e4c2f78337067e2a64189804086ff06f44bd81bb135206fc4a481b913e617d40d7833d200a406c827803515860c341be8ad50b36150c31e8193027900d680d854700690df635786cd0082167c3b7428d837e25241468291146a192c56c43138d9e1dda15ac5f507321c0c398864f146100d601a814082ab05440aa428f80660a3460b814082b7077c1754155837206ec0ab898e829b0abc384842481c7179c0dd83930bde0e2c39a8773056a1dd430f815b0e061c04071815512d60c4c0a6804111ea26f44cf8137051d0c4e0dc85ef07261cd43b988ff142e2794507812f051f1d8c1548bef0da6181a0aac1b9037a17bc1c987350ee606fc0d781bb0bf20e744f9894915ba26a44bd8ad715421e4c2cf833f026e14f42dd82ef06be1d8c5f7872720162b6414884a90c79038e39a85e707161dd437485ef07261dcc0dc81af037a15842b4856302aa0dfc147879301c6053c3b389df13e214f409fc7cf0fd6146a071c793037206fc0d781bb131224844ce89a702560bbc1af853d0a3621c47db87690fba18cc1c280e3027d05560dc81bb02a9056e15a85ef07261cd43b981b903760c4c1be815582b605543a1899086fb1cd42f3838b0eea1ba40df81bb102e0df43908767029e2484254849f135619fc4d2472186fe152417d85ef07261cd43b9828f0f26158c2b081bf035e06ec2fc839d161e21fc31588cf20161c843b2863d0f2a053c490829113551e560df81b912560a444fa437d8bde0e4c39a8773051e0dfc2f3838b0eea1ba43ca837c902f06e40dd89f7029e26b2147c1b903760a3a3cac1bf03761d9c0a783611242266c254868113551d9e0df81b9125612a424f89f50cfe27ba1bfc1b9037606f44af814f12cd0df61be837f0ac615840d7854910fe233c3ca43138e6a179c1c582b50eea1ba42f783930ee606fc0dc81af0bf20e740de87672016233418989f312922b744bd8adb15b21e4c19f82fb0a920a4440b87dd0be6064409e4313837e06e40d78313062a25ac0a68a15142e24bc4628a12919b06fc0d781bb037a26a44e189c1124a258c4df8313062a23163c982fb0a920a442f9881791a21e563b187208ecf1cd42f3838b056a1dd437485ef07261dcc0dc81bb0c56320418983150ece1e544e0814d14291e564b586e9037e06bc0dd879505f615240d988c5119a234440b87af0be6))) (q (q (ReplayFast.packedGroup 6 0x308a0c9c61903250cde014885c8467183c00f8ae6846308cc1cb82308667005c5974281968a0a0218bc60d16d50c4e0378b22861b01bc58142fb8c1a2cda17bc277169d0bc60398af0856b1884516428f87560bc2022c1bd00890a362aa8c62851718a45b342878c362fd2142c3790ba9094e3148b1684172cac5dc41ed80e62cca0e8c30f0f4d07362a789c4835f12f444541a386da2e320d0c3a90c0d0676379863883370ffc1da4199896203ea0cbc077089106561d3903283232ff4155418f863217820bec5930bbe16420bbc51907b105d6143809c82ab0e4c2f78776829b3fbc3ea40e3885a1f5c36440dd80d6112205bc7830ebd02d60378c5e815714a42124041891e3f2201cc4f909b100d681b8fdb076d00ce019814d037206ec0b6803501c601040df83930bde092c0558b77016e01ec4da89a300721cd43a18773136d00e601c814d037206ec0b6803501c601040df824b01562ddc05b807b136a16dc4d18253184a068c3af80b504861a2c4d940b7837206ec0b68035029a06fc12580ab16ee09445fb825301c6010401c85e7072617e42f7894712a216dc06e8c25034602dc3ae80b1093220dc3bb40dd837e0e4c2f787350e861dcc4a940b7807206e40dd816d006a038c020814d037e25442db88f1128e092c0558b7704a22fdc12983930bde30940d1875f0eba0a2c0bb8776806706e40dd816d006a038c604865f008200e40df815517ee1eac5bb803302ea30943ae87610cf6226c4508f350f7e215c21a808708e606e405a80b7172603740f28bfa82eb06e40dd816d006a0534071804118120e641c9839d071605d41d589110aca2a4a0bac1b9037605b401a80e3008205340aa8bf7006617bc1c987350ee605f4604865f02ea1cd40a681b9037605b401a80e30082179c1c587630322306c3ba86111f9905f639a85e707162b34539890d146606440e88fcd0ee905de3438fb8806700d40dc81bb02da038c60481bf029a197c02080390bce0e4c2f7801d02ee00cc491894712a21654199817d06b616dc3ef81a1103604ac0968317127e253c39a87490e8625dc3b9895a82ef05340dc81bb02da00d40718041007206f44bc897d12c20d6c2ca8177066605f418b881b0fbd05de1c985ef037a1cd43a1877312fd00ce0fd81bf037a00cc5ac8059000e008c0138c1f17263014096888e82ab05340dc81bb02da00d40718c090cbe010401c8b4b037e06bc1c985ef037a07040aa877718361d7461287630cf62b344db895312fe29ec45088a306b60ccc63d90370ff230041d981c70a8e0bdc1474155838205340dc81bb02da00d4071804102aa1d746128177180231ec53c8a7b0e8629ca0bbc035037206ec0b681550eba30940a680e31812197c020818f02ee19ec0c8c9450e761cf45654177837206ec0b6803501c6302432f804102aa063c33c86970eba30940a685e707161dd40bb81911ef210b43a0873f1595064e30487270ca1064630f81c703f6064460a886f04062d645fd827715a1064630487270ca5063e0df81bd1142228c81b87f91e860ecc0e381cb09ba0fc40fd82b100c21b945ac860907fe30520bbc1550eba00d40dc81bb02da30940a680e31812197c0208acd02eb2c1c3a58ab682ab07040a681b9037605b401a80e31812197c02083930bde06f43b087730cf61d7c45088a3206e1fe40aa8c011e86302c0e5415598f606043438242829b06e40dd816d006a038c2fc85ef08da119c03483a502aa183c0a68c250ebe181c3438248829b17bc07185f908ce06ec236801b037e01a4052824b037205b401a87ab17ee302432f804102ea19ec40881b9037605b41cc8393073a0e2c35486ad0e821cfc39b8c211526053456f417591461fe44044155837617e42f780e308da119c00d81bf00d2029412581b902da00d4604865f00820e4c0de877718361d7461287630cf6227c3f286a5159e13740f6811a81d315947b940e5986230da071c0770892113458e824b16361aec1d481b9037605b401a868b0d12122413b875f180a2fec61286070196306c308860f0c122fdc6008c1504062b82065c65d184d00e606580390d761a2c58d4039837206ec0b680350196038c02085ef07261ddc01c824b0486091c343800b00d23ee45bb825117ed010660481bf03761134401844f01561eac63d8c00807306e40dd816d006a0104065803901c6302432f85ef07261ddc3b081bf0bf203943d5806917ee0924132868704ee19ec0c08bfb1136119c79a88fb15c6193c60a40e58f063084604865f0bde0e4c3bb87610bea0e640dc85f9073a11b447d89d30c9e098c60a8731106e3ee45018c050c462adc316862f0dd61bb401f8bfa81c71d7402040cb8ebe01060dc81bb02da00d461280410ec6306c01c866d0bf217bc06580e513e623e44f689d50e76038c4fd40e5837217e42f787430e7a23fc50089d91432038e343868b0c0e183c35d8466819706e40dd816d006a30940208763183600e433681bf0bf217bc13280e30e861cf447f892f1402286405b80cb1411038e13281b9037605b401a8c2500821d8c60d80390cda06fc2fc85ef13e623e449589ed0e7602dc4fd89ef01971a14303860f1636119a020c1b9037605b401a8c250bde0e4c3b9803900822d2c2f38399073a0e2c50b89f90b2a1d241998a210eea038c065835906ae) (ReplayFast.packedGroup 6 0x17723e7c06b075a18042448fc9088e0f9c30a844d082218fc20a83b70d221a3441882650b8e3cd40f2809f11ae30ba3a4cdab0a26358a390c7df00d618045dd8db10912196c7e483e70c2a1926208863f0872171c34641418e361c8432484bf00d61d243e784891f92111c22683b710623cd445e87d10cba05023e8c60110e91f3e5d3806b0f4e1e563ca84488f4f1604340474980d61d1c2268447163e122431646498fbe01ac3008bbb1b8e36c4244865b1f9215dc2c084390c92372a390c06b075a1c843a48dab0912111c30a844d050e0edc65388311ace080479a8f488e4336c46e084891f92111c2af844d1032134238dc7df00d60eb43008d9d173a364c244865b1f92111c30a844d076e20d46af88610dfa142428983e71b2e10442bb84388dfb157c6cd8b9d09a2365c2bb85810872367c324c7250a3e2ae43b18b2482731e4c0aa81390e361c8437e87a70c9236fc3d5c7231b6d192626e87d509ba19241e885948c9336d432f86491acd1e9e1e887a68dfb1c8426e83d10f4e1bf46df89e30f5636fc32e879f1b911eae30086630bfe0f8c1e68fad0f520f6c23988751ad51bf61e887210f4e13743ea84dd0e420f443d387d10f561f3c41d8841108a3de41e687a90dfa1f723efc06b08fe117422347dd8cba050426c46fd80d60b6c37e88d70d7e09940e5824b04891f3e33f806b07b60f6423983f90cb63f2422385770b02117421c865d0f9e32aa3d5c7d10cfa197433f8d670fba0f6c1ec847307f21eac65347dd908221141e687a902311eae00b806b0cb63f24223857d08ba1eac21c47d18bfe3eb43e887d58a12146426b8d668fa319fc035864907b60f6423983f90cb63f24223845d1ace15dc21c8c9f0f9f005c3d5c14502411e9e26e85951b811c8626e84e30e411316227865f09891c8600b8105165235f238dc4dd07a2366c2718d970b2b005c3d384d6873f0ed48308a6c827304e46e38bb70da636dc035839f1b7e16542ff865d0f2e37222cac06b0b2a14646b5439f820a1cfc6be41398f560e7c09c87b10e361c763e686848e3717fc1f187a91f5a1b4c15582d303d2099438d85191ac91c6e30083db103a2faa09cc7cf02721c82133c3f920c904e609c85090a3219746b38b5b1add04e632e806b0b2a20044618119027220c479d83db08e63f240a0cd670b0235ba09cc65d00d60edc2268d67147235ba08cc60105b6235c37e86ff03ce09941b1871b0e3a1de410081fd04ce1a5440787ef08e6406c47481e10282046442087d102711c8603585ff0e8e165422685090a32111c23f80dd00d6111c2e28d67171e135c2b787208f9f01ac5dd8dc10f9e19743cb8dca8f9f2eec03585ff0e8e1654226850901ba111c26b856f0aee11fc390c4f108710e7e1cf87208f9b0cb415647b18da636e21cfc06b0f62143c3e6844d076e20c441a8f3b10c20f6c1cf84d08f9b01ac06e84470abe11cc42f84d08f8b092c5c147b1820635b23d5cd9d173a1b4c6ca806b0f56365c3d8865d0f2e367a3d8c6d31b2a01ac2ff87471f5a1134223847303c2357a3d5c1050e7e35ca3c9c1551b161e4c3d584dd002e048c6ae8183020235c23d5c7011b0601ac24484471f92113449e83b71b0e40dc2c085ff0cba363a3c9c3d11b1a1e4c6c387a309ba2a9c00b87a7824213642a885c30a691e8e380806b0dde0e023cbc58114721e565298fc88c930b6c30085ff07c62fac7d687a90ef20f6c32488d68ddf14245ad84251b1e157c32e87630cc61f941df86c30dde1d321c0c5950bfe19746c7858114723f242268473070116567d690370b291e4e082873f1ae11e462aa84d68f03168421c45d5802e048c0c185d48edf04146be47698da636da390c6d30e411d9e013841507d91d96271874b820635aa3a4c73f0e8704143a0c1031ab51cfe19582ac8e6f14a426b466983921afc31c45498fce0ed20aac54902a9164632f89fc82ab01a429b815509ba19fc2c8415580d214dc33486cf02aa1a12334c0690a6e1cda0eac73d03aa199e1db8839106a1fe43f2866903950756335866703a91cf633183e30e8e1f943fc86c90ce6072a39bcbad0b21055618f81548e47197c503472182063592262c4c51ee51c063698d848dd7130c1da46d58a2231aa2a3c66b0cce072c1ab87e50fe905563c1832d0a8e05543ad45479f8a0cb413d854705511b4e32f86cf889e1d1a366c5650cc2113c7b946c784ca2b8a345c1051af51a1e1fb8aa28d0b197432f8dba8d0319746d9466d9b661d8c336467f837a06ec08f467d8cba370a337c7170e2516fe3c185be8cdb1b2445b88b3117240dc3f08fbf0ff20edc19c86710395192e1fc820103610c7e12e831e8c9311cc13286948c8f118c21c462d9ac604046bb45d59af217060808d668b7f01ac2c08a3908c6291a2ddcfd31faa16de2a883e68b3f046c7ec81228a9315240f68b8f02022e4a2cac3db07360eda2a4c06b0a6e15242ca459b85c20aaa2cac06b0a6e092458e82a904f609742a34593820635ba2c8c2ad0a930aac19083190a8f0b841d1453784ae09b412244a587360f6a24fc36717f111b63128bd4870b00ac5bc437f8cbe232a0dbc1b709490df6310869086f318443d1436580ee2dfa1b0c405168d0d7e03b893486b72d2455d4359802e1c8a1abc6a7151d0cfe3518a8c867b1a8c363433b80d6)) (q (ReplayFast.packedGroup 6 0x5c07e87a3150a1e9a1f2c8cd028201ac15886030c02142400b800d07ca3f24223855f089a118c22e83b715d620d443084d10f361bf2466c06b118b180c51d48b99b6e138c6da47ab8002009c07e47a78a6e0e8a3d1c321055e0dbc124479b8402329a3b2c3190692091a342c32d152a31e438482ae898b3f2422385c30b461632243cd9b09c6365a0f8c4870c8d046602281f10231119e184873283e301a40f84381860e0dd62a88fd283e30eb4262868509ba135c30180170e1600941ba838108ce07c21c0c017159e0e020d8c3ff040e06c2377c1bb037e0292342c6850ed201a434282b10c06005c00681d5004a22e20f8c2bd03e1119e2fc81bb08cd03f61a58349119a03f2342c685176e0e02364c48d0ee91a162df868481fb0e441a5834901fa0292342c06b098a0ac46c58b970f2e363c071c7630cba038a262c4c511be180c34287651b6a113c32f842d1ea22d846b38ca70202009404c8d788d0b1a145d88381857a01ac1c08b1d055e092417280368d8b111c2e2858c8d0b1d94262466d85d207ca262c5170b7e05020f8c381049207c4157438186421e6a19cc27703e50c7e18c83491639046602284c5067204643d581190cda0e043428069063e197c5d685370d911a163368381056210b47bc81cb049601a4340c32d048d0e0626e84d90abe0ac4342842d0cc63de41df81cb04961a14034824706220c545e083808cdb137426c855f11890e06034879d0a6e0e0412346678396196e33d87e10fe5046626e84d709b2157c28482b10b02196c08c8daf1b661a043b1842d0cc63de41df81cb10061d4208cc4dd09ae142426c855f0b02196c26e84d90b0201ac26b85c30a120ac41d686150232366c5db8dc90cba10b41f185ff1ef21ea47d681cb07b6092c2398447048a191c1328d6b0a42235c6e3411989ba046432e84d90b02160c6c08209820235ba08cc2b109ae13642af85c30b06160431582090a1210b433183e30bfe3de41e683bf0f523eb40e583db049601ac2398447163a0c4408c83158ec61d4208cc5091782191c2908d6f0232372a104c50917362e7c6b98d9f0cba1d8c21686630bfe3de43eb83bf1f5a072c0e486c50ea20f64127824d05f20c541fc82088cb7362c6c18d8f0cba1d8c33185ff077e3eb43a883d906220ebc065824b16390ce602284c50672360c6d7865b174e0ac403587970d0219b219cc4c5008a0ce433382b103aa1da2364c2bd065a3f1454383a28ccf01141588d851b161e8c32f8d8d085a1f5c46286c90abe1d843b1889f1b1d0ce619c84c487030d0415e83a286730114158838100d6199c5db87971b9219743a3842d0cc63de444c83bf039619c433983388ccf01142dfc2b103a90e066c5806b07021bbc6c68547085a19742df8d8e8a8f3d443eb83b70d9211343b18a391b1d131602285470f260ac433384c51b6a197c2168f790396092c0348d67048e04041958d78898b138c2628db68ccf1e4c3338bb100d61e9c474867c8f4f0b0c15e8bb100d60ac42168f790396092c122879d0edf09b41d1466780d61e4c27186668e7b18044044667976e0ac44748dc90cba10b47bc81cb0496313c3b74547808a199c38085470f4d199e02282b100d623ac2a38bb11b7e22044748dc28a8f040c1588d6b0e7a151c33348eb80d6180c6c38d83020a040c6b88c7719420fe41da82b9206e11cc2ff8fc90cba161c6c748e9857a0cb47e28b1d055e06261b78036815b062405648df9b5e138c6d5446788ce1dfa466c0ad096e0292323c45d0c8d232e1fc83d8918f0d9c46348118c022042463c3691575204628f8be309ad01164088044918b1eb46c2481180d2204245ccd831b0a328432f83f9118d204600b8875055a0aac16f8321102122de0808d7a916715ac7b948a39f923164527489f8f061d62445c02503ed220632e873c8f3701a44084375804a1e6a0d6c375035921d60de81bb0235217e2d485a309a921761ee8a36906f147c2088252904f092c81e481d8d3612cc32c481b8b4a1c9240bc27716ad204618c8c830632091412b83a2901f1de43a748098f061c3a297c6010e261c3c2a885cd0a5d200e125831116391fbe13b81f48fd712247e48c5d088d1f7617482aa8fab35cc0808d5e8f63357416d87108f27362c2718d868e930f8c3fc820111ca1f147c1459582023572286c3f9076905560828d5a828324f46c341398b4216a422440458282055409c85950a1a19fc26e83ad008910c622784308e3b080c250459589ba36bc27185951b55011600b84d700a6048c292851f031210e430a8481056a103434d8287008a3f4c1878658828305543c981410272196c3d887d50e921b4c16d871d0bfe0f8c81b87a9076a079c1f881fb04020ab41558017194a0d9c01382eb0286017a3eac6d31b291f461018a908f4f1b4c6da47498da6359232dc6d31b51128616d81e714fe1c420a0c13902aa0eb4300806b0fbe050426e84a10912196c7e486150cfe19241f385c30e921432324c6010c9119fe26e867e8e9310e42eac51f09ad143628685178e9636fa286c4dd09c61752250c4dd1b5e138c6d584d700a613642a884018aee14d20a0c1390f2605541d6871b0282142439087cf0e92358c28482db0a2e143420087a7084910065d28ba90bfe0f8c3a390370f520ed40f384a10402080c200882708ae) (q (ReplayFast.packedGroup 6 0x1a061a780970d0217ac0c64681812e05e225ec29704890de625e89f682db0b241bc41178c520842036c2a7084a136408b816d02de01b459e437586020dd2056c06b0dde10e432380ac83130bf434081891f8928e6034876518e128de17082bd055528d615582ad05fe126a519c60909fa136426b895f0b86279429a4a2d823604842d6818c9443186c3034a1f8b42171c21c4a1b84023ea207bc0f70452106c030476f84f61dba50cc62316a61a3a2b4c5691c96390c2b28e408ad33fb42b585691d6d09ce03b832104e6092250bc0211765228e09c88a2942b01dc122459b8576166a509c5a30b1d2826504817c941f0ba43138714901b0abc40682ac941b1d8c7234a0b8a6614c42a683ea941316342d1846e94070a7404b826293fb1a543498617201527ee0b489f986e20aba4f9c20d13e5174e06985d301ad16ce2d9818c84830cac039824093ef0a9407d49f586420cb43ba49f384aa09a45d049f180020b24155837986f20ab23bfc4d70002183c4ee40c9814e12c4064877e9147152c45149ed876e094481f49e98b42152c2e1843893bb277480049e5910e1b8a4f1c451086d277e0c180a693bb0f3c5a684d893b740041e5854b16dd27661fb842e8f8b080447287c503c92756100870093a70fe459049c58d462d02027c06f009d0846012821085eb01a417a48b991e222e23d5c02b0f55001630680049387182461549878c12261a209c6250825248631186e684470074111453780d214da3cdc07512411d9e03a879a8627186c3b34281850200a418945b7801e03ac011805c8ab7156c2db44118822027a4e0c18302d126fe1d48f44937b01ac3f549bb84ee188c0fa49b7972a1a3a2c5c58b0eb526ce15186a0935b265c43947e78fce066a4d5c489152d26a600e801119ad269e1018aee934701dc300827d091e0914348846f053e2a224cfc48920490ca601483130651267625c854d084103f630e80fc9117187410e888a809f1874027499b874e2bf24a9cfd30bd20632342c06f048d0ca60378684800b00140048952809f0c4c13a804f066e0914194821b167126661fb874992fe3eb481b87489103092c440411987ee418c08c499187ee080c01f498f87ee2c2c4bf49538c3a254a4c3c7270db90c5632e831492ff1fdc400871a834318640d0497b8ad2159c77f45138f521c6a250c513094112ee25d842883b3084c0ec49799d6e198476349258c4a2492390c2b10e421b8a4bbcac70dc525b674986ab129125ae4a786ab1c71259e22c83b28f270ac43c94963831a047a43bc71710ed24d62af893484232cac108435b84ee0d6a4afc7270dc5256e12d81dc8ffb1ff440a49558ad610da3a2c32704810a4e78a86a91e2508465b887450422298c0fb81db05260dbc5fe83a292a7299c10981db176a07624a8c6e50dba0c244d7494f9c561aa471649499d0a1aa474349479d8a1aa47634945889a11ba49fc65f1ead24d6226819688c7116412884628a8b0fc42a24933889e24be32f892a8927092c03d824504ca02ea241c493090610e2495d03710ae224a2c5c5a50b152496295849107dd24862c384488e37080c38d41f18db21d6a0a0c1f10afa15d40a040fd81fa1d9a0f8cfc903e21122209c52308260fb2486cfc9121a111a0c5c18b023d04560b38114921f1c5c3bc870c921b10ec54d8b4d0515240e7ac843692030c0c39948ff86d606a21d0c4790742201a47ec329049123ee6cd860f1b2123e610e8bcc91ef23dc30686111c5d23de6f586091bd923d647b860d11e923de72286091c8d23d63088e8882330fdc08c48f38f7e1fda478c6110c1e38f2477cd270c1e347a476cddb0c123762475c251207923a671486091c4d174e2e981a891bf11641288088919b2334309860f1bd923366f186111c1522e672386131cc922061018c3915c51e9e3d3842c8f4b1e9418a409380b2024c02f485d853e402a3e7c459047d1e9e7a8823e8f37161c7e4467d87f219f23c9c7610ccd0e56226839507ad1da61fb884510721d261eb839b047d1c8638b86388e37071c3e28ae28e2703ac052422384460b340eb47018562072237ec20314ed1a16300827507060cdc5a1804e8cfb2b245b0467183ea07e417f82368cd3081c334463187f20f5a231c5ff111210b481b87e11ef2118c1d945939066214c2194547964e20ca243c203040e339a231c6310cf10d661fb8f791ea21f4c0e3823f0ce218da08cc51107b1011608c835900890f962e28abc86b300b4301870a81fb00b4143821d15a207dc0e6885c81470fc42848252808b04640228069014603f426e84d907ca135c46283810a4a005c1ac811d147a060c342858e88bb1a6c32c43e589ae147c29284d900d615bc4628381028206ec57d414180d6191c21c847d088d03f6158814101460ac403580fd118a0f942448fc9088e16042268aeb040232a44408caa87cb07546cd40fd80d6362c5cb87970a8e363c32e842c81470ac430180fd08ba1e4c24388b9002e197c2278069085a3de47a881c9076607ec10083f107ca009c051805e88bb03f415881418ed2075438040fd8562050446680fd090e0f9410081c90fe23cd40f28265090e01ac0a086010e9219742448fc904921a543ab85930cf90f9665384e3195103f61f283ad07a2180407e830905fa1c4c38d87cf0e4103f61d688cd00d6) (ReplayFast.packedGroup 6 0x1f623485e70bde065c2c684bf092611bc2398085172601dc61283a9034617d41cc81bf03720e2c5fd807d184229ec175853505b615b423d407d96122fdc239861f00fa0f6c7d6897f182a245460d845904a2032a03ec085037e06e40dd81bd026604a44b4891900fa25720d1c1ed0345247e0818c5490eb0404612449398c2124c60247c1810a06fc0dc81bd125a049448d46ef8562410c427467f89ba3d5a234c101010908de13b8b1a826302140dc81bd026227840928974826302140dc81bd0262049c4b4422d80221472072c4dd1ea9035613b8244810b02145f781bb037a07b45e3810517ce0b2c27e811e817b005c0df81bb152502ee16587cc810b06fc0dd808516e6005c03480a70dde00d405d40858cfe02145c781ed178e04145f387ed017a01c40428b8f045a0ac40f68bc7020a2f9c3f680bd091e06fc0dc8c3b01b203545aa82650052286c5e840bd97ae2f1c03c85e7037206ec2fc85ef17be11a422880e51316054c05e8a0081cb2f7c2288bc70bce06ec2f7814b02b226d405eca830b1d021604280bb97ae1fb443a4085846e02f423980e5123e07b42378077178e113401a8245076e099441888330f821ef405d814b0109247e1d68079037e06e40dd85f90bde2f7c23484511532248a11bc1bb037a137411b8be709c62be45eb423781ca06fc0dc81bb0fda2f5c0f68bc7046e1164491814b125908de03c85f90bde11c205ecb0903da2a2c0728bcb045a0ac40e587f70f7e021c05e8bc7046e11645eb40bd81ca08b41588a8d017a07b45e38bcb04a206fc0dc81bb1252052c48f40bd9796092c0e581ed0fe21fdc5e387c10f7e02f40a58082951b06ec0de801d023903960dd81bd01be2d54008811d01ca2c24545c2511795039606f887509f62f5c22c80e490eb07b443a423789f608da072cb550022039433f487597ce04145e3467f96122f2a249c1b903762a3a116ca8d17ae08b4545845916e508b61168493171e19fc5468bd7037e06e42fc85ef15162dcc2348875076e00444198b550f7a037c0428a99925a052c0f68bc6892708b45c7867f151a2f5c35785f5037617bc0de811f1516141c5b98875076e000c008883110662d543e087bd01be21e4042824b048a124c132814b017e2f1c239828e845b2a3454c8bd7037e06e443a80030002004406a8b5508e608b4228848f17bd08b633e822d17b12a665458b729527029c01a86ee951f160c03a816a951b007c43a4a8b802e21d2543c1030202303a409c65f10252a160808c0095070cb405a4a7f865a0aba53dcbc70a32308253cc1bf037209f40694a75840207224e6c001200126567cf81e8921721041e6871083b318340ec47ed837606f427d8af88f1f0f0c26c443b84020792210c4090f1d0f560808c088677084c30e81f286631c642da430d865e16140194239874e3f3a116c1bf037212543f641a3980204045eb40a18bce06e40dd85ef02d605a41988588806b0f5403b83ad0bf217bc5c8824b089a06e40dd8035014205ac0a7c14f002203920a7c9cd17ed03960dd81bd029d0286125844d037606f405080e5029f21d408e82b109ba411a072c035075a17e42f78b9107260e7448540a1875a17e42f78b9107aa10ec5e5822d02022fda01ac3ad0bf217bc5c88393073a098c1ea814f087601dc1d483ad0bf217bc5c8824b089a028400680e5005a068c01a8b5916aa0a3c0818b64806b01dc1d4800d005a06ec0de8239061a00d43fb430d91ca07b45fd423997ee2f2c116c28f020630ca0d1c9cd037606f40808bd1185e21d408e82b109ba2baa072c077049606fc0dc81bb03460c3419d823902d20394116899508422732072cbfb16b203945fb41a3834628be03b83a9001a077c0174421884206ec0de82011fb62baa0d1c1a316aa07b40808b58834701dc1d4800d0496068c4ca49cd82022f2a0d1c277034526566208b6110721fe461481cb08430ac443a41a3875217e41ce8b1b13fa1d5c0d18fcd0c3e1a44017900b0c8228ba1eac3ad047b17e454e414f837206ec019823d02d608e41d685f90bde2e4412589950142108422681b9037605ac1d486bb0912053a11bc10517cd053e2398033073217e41ce89cd07aa193c8058237029e188c347832d145f179c1c5866d0ee90f5623983ad0bea06ec2f781bd145e29d453c83f9076620c479d83d50a1210945414a79988230b46348c6f05d219743b182ab0562199a53ac4730cfa2f64529810318c128be1968032939b00cc0ef814f0c9e19f41968c2d18d231bc47287630cba196a4cac3ad0bf217bc5c88393073a098a210cb59045b04045aa414f873a0e6411685f9075a17d421081b9037629d453d8a79145e27344ca8a43029e2fda53dcc35186e312253cc207040a30a253bc6250c0d29ce1d48a72935700b44d54a7596be2da41fc8c6489ff13fc281843894e7008c82442bb85760aaa533c5cb0a61221e2aa888694c7141430786e293f30fdc832436b86d627e2336c6270cd9294e21284d90a96172c29a49af8b8613624c1c7710eee15c44c147918e6226bc3c841f783ee0a540fc437d805a09bc0fa82a306f9293e3b88ba3144a1dca523c68f09221dd2507c3070555155e2a8855709ad153e7978a0f08cf153c23345678ace3c1c2b58e6c8acf159c2b28e7494770a5402c49f786ce0baa168c02305a1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29ee0828e1294f30ddc15d826f14e7315c0dd42bb85be0aea046c21d011910f6003800320020f24300843d07d529be0008a5f8c4a14a421284d714430fbc62d85c50b422f8c0de4345868a05942d9455985de04bc09e414180d605022a0c5c5095606f21b6c25503760db41bb82488907156439744178c16005418988e10a820a1c2a585a90b96105c0de44218812186c305852907da0f9c0008421090610922d5c72712be16ac36f40058c1a00147f14919874e28820edc36703ba076c17f83608183184c108408d8c3a2b4401283a508320054048805d096e1474060808d123128a635185fe923b187c48e4a1f88f20f5a3d2c65d0d4a1e92500c32d13d30ab450082ae8f93172c4f4470589b2135c2b78521037918ee18187050c75058e30786e30dca0e9400f823302420ab4091830f068e16cc25481628c7718ec3e44a1b8d461c645764a0185fa2c6c58e8b89006d22ce33088b293e31e0c6218b7d0d3e2a224b7c65f12dd27a600f83cb200212ac27f49e18b6204723ddc7bb0079224644883f714dd22464488e6e93bb11643a349db80ee12f24e7d03b0391272e22c82510ccd24fe21284d70abe137449f416b82d62cec0b749bd8d22243c08949b5936a17fa4dcc479083d259681b8964936b3eb481b83d9135b142455383b481cb135c2af80e4931711e40bf497d8cbe113c3d34975889e2b924b9c45904a22c121cdcfad206e0f5c1cd83b2872b0f7c3d38f3b072925c611f83b307fe33c22f6c5830bda1092076c0ed014d1cde27d87368347068c212496f84a21f6a4b6ce2312d314a470843b187ee0ec411f496590ae16424b1cac50239258613b89ad124117b62c180750bd925761fb83b10f9d25261ff820706b220ec1ec492d80a6258a0f8c2a703e112b62e28001021a0f24256849909ae15bc04545ed8bda1362494c073205a062439f42899e763cd41ed828903d1248e15182ff0375247e1a98122923b1e0c347491b864a1d7c1b982ae92330a5c07d490f86ee1dd2486c489029e188427984ed026206f40038525133d1f2e1b3836081cf23243e580e691e71fc479d8806806700cc53248dd89fa135a463c30f0aba3f4a254c0471fa904de2d484b30379026e25b809a825b1574187872e825712a40958971026e25ba095c12b025a28a2254c9cf12ca04bc4e540e78952039a456c52708490d061a08369037503a635680e891471ab42b28f6490eb01cc1ad47ed870204721f4c02d056a20dc0de852509220fa23f5c4ed03791f0635587a114d9179e27c85e68f37134c3724797820a32b23cac5cb0b9a1a52317c5531371120624081bc85f32abc0e5429185f218bc0d940e78522039a3c0c01f09f617da3bfc585205a01b441145cf80e61c7c39f832b05e20af4123836f006d0a2e314828b18b617140de44838b8a16842768483037a07b446e42198b92173c2124215842a08640dd476f8b9a14d220bc4ab082e0f2a1f2c4d707ca1092380c4f90bed192620a802700b9191e4b686ad129119161c78305145917de2fb84d68c8712b425c8c428bf70abc15588c7068206ea0b6c20514d100ce019816c8bf300cc4f845f7806627722fac0330edd17be01989da89ff00cc27f45ed8066228a2f3c0330efd17860198794831300cc0c4456d806627a2208c03308210016019800486b700cc1ad42f580660bd226dc0331219120e0198482828300cc0a044bd80661e5a24fc0330c8d124e019864888d300cc4de443980661faa0c7c033031d097e019825e87ab00cc24f43c380662fb21d1c0330bc10e760198b4c873300cc5cc439380662cfa1b2c03306c90d860198b38862b00cc1b04037806600da186c0330bf508f601985f6813f00cc04f408b8066022a0f6c0330bd906fe01984da837b00cc21c41bb80660e8a0dcc4e31ea9020601985a10c0210e450f85c50e2a02041f383030c8619120d1c0330c020fbc2e28c5b09ae20443c041798c0219743b186a50cc61f941df86c3121e1d320a7c45b02f2000c2234131806604c40bc84471f920ee44f483e6810b00cc098817911ce0214003814e82f3101422d84470796001c52f414f93d23f22098c0030786111a020c0710081026e04d80fe824b17f445640e181f605e425e40ad8cbe10da050c8f310f1021630d8fbc81031894386403383da00ca03fc65d0bfd01f600a8a72806b1a9418a403380fa1fb403f8033034600d42fa85e70bf217bc2388017015901fe11e803280f713f416586e48067021403d8a85006601ec042830d123d01ee019807b0f36065c2c0807d950e021203dc46900f601f401981b9037601fa03dc033037206ec03d807f80e60384050407b80662a0c234808518122e4c22887c101be2c245ac814f049601fc09281bb037a25840df81bd12e601ec48d407f837e06e40dd807f131601ec496407f837e06e40dd808100fe247205ec7f90e0100ce2348033034607b403ecb7700d202f2019c5e70bde01f40f6858f0066068c03c8393037a0e6403784691812114409882a7145a000453c4399810a0e6422883d4873302141ea85e70bde163c019839909262e4c2b5839c892701e40428393037a040409887c1054e037c516801116b10e7604281b9037a2804092897c873321d4042407d83da01f41c5c071179101f6237848900ee01e403e8277048a0e4c1ce8b0904c5) (ReplayFast.packedGroup 6 0x242e48588a897431fe43d485b4973f20c441c8f350ff216d6101891f0bb502f62da863905a6225c05e82aa94d31f4c7bc83ff040e19a45344b9d8c02009c20783eb0962004402e4b9b820234aa5ccc42d147b0f8c7bc87a914792e5e354866107c51fae2bb856f0fd6135a0c5c2c309ee062a5cac9e5172713ac44e439f89c60e7a5aec20707f62d7444e4b91804a2b3a094c12900792e3e0818d12971b1e0c55e4b8980ee17825c3c34d0eb12dfe0dd84f701ee06f20fbc77903ed2dde0038b66883b155c20e805e96e72b9c1da49ad89b21824156875506051c1e101870715ce21144d64b4584060b6c4e74b41857e2d12423c65f1e86113c42349838756069218ec38707220c745a0434d93060d344464b71816e227c18e898282c70b2c0b14a47865602d21f7c99707dd248e30081bb06fa09bc0fa8923148d0c1613b82e90cda248415582af060a001c190839287df2e1c1f74b6f858631ca5b5c07509792da6284855f07412d9e29481a296cb1fdc40087c48f230c444f447078f521fe451e430389ae0aac37083030e0e1e425afc6110c120b2c02488dd168e2b0415582ad0b86155c3aa85350e0e1b825adc8390b212d6600d846507912d56182834096a30bfc18282aa81f312dc07c4b4f88b209440508c4485430e24150409b80ee01041c5848f016a09f40b38245013603625a6c25b01a92b4610a8ad0941f0c0450749c180ce2702586c3a916192d2e17489f51693090c0df82ac968f13ec27e861482c30c8451b81ba814f3dac06c800111fe058405346fb80ee09145ab829f10ba1f7c13145fb8202390a0fbc7190d461bea0c8c02d03ee06442fd4b45911a0aac5a1c2df03752d06157875d055a0d3417e81ba967f08a40dd43ed880e147c1f6492588c20e2a150c2a10ba5144e3fc85128b1724943c1858b016d1fb63f68122967b15bc0de422d8652180c008822d004a0874445849300d20dbc1348093028606ec59dc2c318e1064e2278f43076613741f8819296731b7c3728555158d2cde35288b296670fec10287d903392cbe10089ce95371a74822408f8b46023c2c7428b8b422f8c14541dd95360ab206dc01d0c1a0b1c55880db05561f2c0ee42cf859e051a0cfc3f7033e2aa41ec49e5840e0722280c50113c920f6351883c9533122454c4b2b8cbe3d8a09ec543027927c630f89f084ff188c13f436d84b20db2074c66101d1153e174854e965300ac82540c9800e032214dc29b205d29e600e8a788f93102c3e441638a0a058a218c65f08610a2e016828a93f70c8c4fd437d8c460df258bc305162d1c0600b87008ab314f42ac4a878d4e2a1a2d5c6090b55030600a80c0822f004c08b4b2787523f32528c62114a128661348a1894c70b2c5314af18632315a027c029009d0846009821092bf18244af47ab800e1eaa3e5c2ff0f951eee24a8af08eab0d1c3aa45418b46150209bc553026d124e30e8b508827009c209440d881a124a29dc3fb040a1eec44e4523874a14ea07dc25111c9016e07d805a895f12bc34a43c38a4606f207dc1bd0aa203ec07c82a107852c962478766964712142f24b21847a109258ec75d0b8e1d6a1b4c369006d2c5e14d8ffe962b168c2e181bc852f0a5c0dd4b1182023a12412cae119de080c6724193930e20940c94b0f8c4a14a41f349419282010a585cac50af606f2567c7dd05d2189c567428d8556135c7d987150c320a32564c5c30a6a17a42c7476585fa0a9c3b285f504910c6e53f818983121f320c2c185063605a23f6c7ed09ad0afe15f82c503752b0616582ad11ba13f4024811f00a62b242d38ac096131604221407180e200ac21c439587ee0e5214ac29512392c1e0dd825f043f087c0eb4b058bea0912581c3ab1bf22bf60828afb8b9e373a57cc32b13d12bc60158a9695cb178c5724aed8046019407585d295cf20e43fc88311e6a28f60f3891f86f607223c6c02d0c5207d2380c1831ff116be00183fd8c1e1c02179c233003e0f242d78a3d123e1e320a6c3f307fa3c0209ec2f309d2053409e4ae5891a2df2151c2a3045d0ace159863c95c3335475182051d292b7e0bb8fad008515761b881ba861f157418787308eab1d545d14add873a170c00d84650bdd2b6e7ad843295b3116c0de4a9d953a2ac256bc203139d2b562aa828d158e0aaa569c6ad085915b6221856d07dd2b3e0fc82ae829f11f40a74acd89c641920fcc1f703f22ff41a04acb858622320edc60d003a076a564c4d302ca047a562c42509b22b0e2928abb89e606f2557c6a316220cf2550c01f0c262a761638a9b83b60aaa54cc99f0c42001c1f38137088d1e6e3aa879a8dc7231c3714a938c021b8a21ec4d70a4a13640038811087a15bc20281bc935b0fdc4d688a894cf0fb453383ea8f1f183c27c83c70f1e4002547c5830bc12a3632f83a09147116c27f44918cc2228a240c49109011f260138aff0f920faa545c66108f2228a542c2cb055529e61638ab1001a0aac30181da910f0aec16382ad0556167c4f9849a8a5f0b2c3ee407f8d4a01fa0e8c1d10a5d1eb62b587ac90e7170c2c7427f84fe21cc1b981f88e5b221c39642e38c4e083c17181f292eb197c4ba4a6d87ee29b21bbca871e4a1aa479141eb85760ddc53c826f03760d041a18a8503d600740eb4a878d5a1aac7954a85857629e413783410555)) (q (ReplayFast.packedGroup 6 0x8143928509113a00fc41d884505a61f4c3d482ab070e031c34b82650596391c352891d1c951c9646e84d70e1a18ac72386a51c96155630f8783149615542d947158e1a189429480ab09ae288400388dd1c8e1a9418d8e4a8e1b1b6c72486ab1c861aa4725870d1c7e1c5471e85fd07fe13f426c879f0abe3d8c72047158c1e08e2386c6ab1c861ba436d86a91c960fec386883b1ea21c5471e85af06351c560cd83b309ba1e7c2278e408e1b0fec0bb8dcc8ddb21143d4883b0fa6081422586ed0c711b6e72486a31c8d07e60fc82aa8a93079c1fb85488d3f231c09046799f42079a326c1051c59189e392881b130116ce38689010e290d4e1a985b2880f339c67b820319b50f86382857709b1022e00f8a2709f6022c1e44307803e13ec51383c90816007c20384fb0a4a0f2420283dd07c22b140de85a7060d17be2b789808bab11bc0f681968b9b111c224847f0629101e2768407078e0f2400088108b53007c091451d802a147223ec0151085110e2a58aba87130e4c1228b570712098a0a0c51f0a4a151c221851f08fa2b0c0a04443829e0c54221458d80362c321b0c36113d10d960de81390e090d865a8831906420d841b2457d8c1e25442d280388aeb06ec2fa869f0d2112ae2029001078e0004255454d86122302255c4ab12250f0e29583c28a8f117c56c41f7865a0abc1568a9505a607da298c44d01d1136e1698a7e898b00542fb448990b22d6a072c52901ca02aa145c62909ae0a2c21242998c4e02ac294828b09ad04c628883a080e32be403884bf0262122431080770d76282426285e30b8e0f9c34a8113053218fc48c4469904a2b8423482071da9134e25f86ad12d510f608181051bbd10e60818dd088230404707430782460c1c08e43cf8206377a038c48900e21aea1dcc64d136501c603b807085eb059408d41378a8e0eca038c3b90912111c2d18071075a04dc2f183cf05ea11c209bc489088e168c09b81310a6216321e7c439004e01c409b83b90912111c2d1844d09b618842e185c70afe0f9c34a83f1081a09945118b27076620c441c8f350ff20f3c58888d70813040472943cf9bf21f1465b42f58c1a0bd21dcc489088e168c09b81310c420e7457c858c873b171c5724381818e212c1c34141862a1362038c071026f05042448621157204dc0038fc90aee134c54c41418262122431081410bc60e0454b8b0f000e0ee422343818bc604c4244862109721a4408984d70a52243a0a0c14109b10c562bb8b3c828315dc2b7838080e31224237814109121884038899f07ce001c2598e071f92021418a80f98b8e2df2038c14102621024244862100e238b46b38e07029e021458c857d1c4e2df468b89ab152e17342f78df9000e009c309860f1f9203e465b82311c52206c06f82050ec624e21c0c5d5037904de244862107d6267c29284d3026e110a0a0c4890c420e040a0814f073a001c7e484470aee15bc18a81bd0a3e0f9a1cec90d0812122431083eb0872267c21e857d079d050609884890c420e742238443000e01ac2bb856f07d6267c2a68529028212e44de439d82621224310839d133e0f9c00384b31f9215dc20881370e0a15d45be439d8262122431085290a4a147c1ce8a97000e3f2458a83b9896a26f21cec525073a04dc26c4381891218841c083b91f92001c03a83eb133e16a42bec621010a0c542e68ae48aeb243c3ba869107122a221dcc381077214c62bf85a304d50ee61c085a3026218842c685c715ca02142d44381891211ba0a0c1bd08e2170c2214131891204c43108447000e0fac22185750afa267c2a681bd1612190c298413182820af424487670c4205041dc830708120e045868131023a1b6c3d5806b1609177e08185bb820a37422d8ce070b530404730456d820238aa2adc1051bb9141e27188191601121e24381c888d308045704387840a18da1c0c621091205041dc83070ece10241c0800702623f242ba8962860f0c1c2dd43818772050424487670812267c1c3838113c2258a1dcc4890c42009c143846907d6267c2a684b308160e1c3cf83b913e214c21dcc5df08e105064468140870f18841f583b90ab504c6310848915720ea409841418812122431083a9070e2ae40a08131800e12f47e48131088e04e42be8507153214c432789f082831884204838709120fac0a0814f077215b20a0c62108120e1c2448ab90282267c1f5855b1612110c2b6857d0c86282a2adc62107d612cc2d484708813000c0008438870f12243b381210246156c0a0818d18ce16c42214085891210243058085139a239a107c1011d0d0216244808481cf039c33c405786de0d9c1c4838700ad0836106820f0375261e74381011c59257e1d281630a0a298c1658c4b118e014a051ca1b014620f23c9c95f0f26261a5e0c44f0cf52eee16582ac97730c840dd4bb5976a0aba5dbc325055e0ab41b98bb583e22a5247fc50f100d09e6351837684d7173c500858c806f09ac13c803706821a1210cc21911fd0d2618c8348970b2e144fa82ae9767180434786910ba21dd21a4c34904852ec62fa869d0d1d0e8e0138b6681df06ec1d180ee843f004c12a821e81df008c03780ef0ba52eb65a88b3e97530d643fd4ba7840616725a4c31916912e9618c81ba910f00744434357865a0ab43ae82b10ec20d5a145c02d0515) (ReplayFast.packedGroup 6 0x331c72f83ff0dad0ff673b80c31cd6080c4c885db007e397c3ff83fb079a331c388801507fa39ea275c0d11cf2030c7358e510a1239dc16982ab09d6397c2a586130aa639f430f8b128aa72064728454b8aa639f430f8e770aa639f406882d31ca20aac2848e79018639ac2758e5f1c82080c2a584671cf60abc3878fc10d370c442af87570f4a39fa2a9c50901a239e41698e51018639ac15584eb1cbe3904101854b1cf61c746ea454b9cee0aac15880c31cd6183c27c85f7002a07245c98cc689d70ac4454883b1ef23e041638e4081a3034472f828993ae39da068c0db0c2e142472885530a9639f473b85210a4e13ac7208e7b018639ac14484dd01a22dc473f86a50ec6197442681d507be10b45cc870910850a2673b854b1cfa142472885531cf63904290852709d6030c73589d3198e136441281cd05c20b9c38482890d4a39fc1a6823d180e2cfc22e428985ce0b8473b84d9018639ac4e98cc700220a242f5869b0b1e247456585f4851339dc26c80c31cd608f40de8e7f0b4e197409183df05860a2434e81ba88bb106c22e44eb9cee390473d80c31cd6394416982ab17e20ac42758cc7104a136426e8111109a1a9473f8c4d16fe1ca4404484d8b7e0aaa412c2af062239ec2af87a514fe39fa2a5c54b1c811dbe096854d0241152e72885531cf61a8c37480c31cd6142473b881913a6331c41284dd0a9603440ea82b105561dbc73f89970cba1d8c1ef842d1732210e1448899038626c23b7c76f170d209673b84d90dd2030c5648e770dd227445db8a7f05d60bf40a344eb919613ac53a481985b637523e7c6091625154e73b84ab8756193a0edc2cb002228ca08bc2d31509030e73b81db0516076c31481171cbe030c73c8e770a1214a40d88e7b1cfa18a401683ed0dce0b4c41e8a510cba2b1411e8e7e83b7394473b81171cbe030c51381db070318043c041db9baa39e41d581b11cf61f3c7e58e40836314a4292851f0c1e13e42be84ab0379045e0618e77075a06c40ed8629005a0e0412981a3022e2ebc2a984d68703076c0d880c31cee14a473e8509005a18a473c82bb0dce0b4c17283811cf620f432e887d1cfe1f9e54081ba870318a41d58fb883b7030c73b8e5103b618841c046b58fce112a1c0ce7909ae109426e8a210b42009c66383ff033620c42788f350fb212041c041db836239dc2948e7d03b6192600e803283b7076c73d41b19c82030c32481b10c5218947288e7d0d5239fc6ea8e7d1cf21eac5a241b19cee06c4145802d0532147c29286e71cfa1aa43518e7f1cf61e7c40c840f198d06c673b80c31cf23944101882509ae109426e8a21004e331c1ff819b036213f44188e7b0fb21ad431c48259baa14a473e86a9168a39fc3d5c2b10f9919263108e771c82030c73c8649051600b414c85090a3e14943738e7d05a60b9416f87ab1cf61c4445d819514d2331c20789a1124609dc1a48c708f5739e401686e70516149428f8e411626206466388250cba1eac73f482588c6348403488c4903300c41ba8ac08c9339dc6ea80c31cf20eac7288607173e192473d87cf09ae068c26e80270336331a3e7c5090a521c7473e46499cee030c73c8e511baa192473e852911b9192610183ab168a0b6c7a482b11732269c40090370c0e26b426e8b2c8333275c72f40c39cee030c728861b005a1b9c16f82e50516149441b81990d5e245c15a81bb01fa06f41ba818a8187030c06d8e40818739dc0618e7d0a5202ac26b85a109e20eac2408b0f081a3f32061cdd503be0b6c0cc86af0d46030c6638201165e2e64158865d054b1f3473f41998c360eac48a8e7a818739446ea82db0dd20e9c013831300220a1c20a85990f9e0ac42a689cf03f6192432c82a501861c2c0cc47cf85560ab41b382eb05fe0c0445741db9ca21ba41d3801d058e2ac4155836705d6076c1c782ff060239e40eb8121023628b426e8f3702da009c66347158c122462382c4f91cf516661d3859889df197c635438789de39040388e3f070e085a277c6af11ea23c438a8e3f0f9e25f40638cbe870f0e1c2c08e4b0cba15bc2bb86af11ea23c41fb88191a361f7c0de84ef0e0a135c7248509128120664ae850911b90e1e35788f511e2109426c8509070d1f3e35788f511e2180c32f844f0e4a35c46258d1b0f9e20c44198f3b10a610dc2af8217084a142445447158e2a206472186ab1c921abc47a80c7197e009c478844f085603a4725832d0b15206635788f50e2a031c65f802716ce068c40885251c921aa472587ab881e1e7e2b88a24881f009c0de8481081e2a5a392c3f712e91c5639288f1089e197c35788f50bfe0dfc81b84730bae32fc013884c8e1b14a4055870d11ba1c54392c0711c811c5631584d70c0210ac2aa8abd07ca178c3c48b7c8e1b39143058e3d00e23904072c65f089e0392297c4730701119623284d68a23142428884d71c85131632f866288cb085c047c52f011d0e362af8a8c811f38f447080150a12392c1c685210a4e131445c84d900fe3eb41ec83f118a62c542328547011d0e3671e85f71c9639243548e451c7a142430788b9141a1c6432e838d06f620f2297ce3d002a0e9428484d90abe1604720865f07422afc6b8438789ba27e2063c0c7042f253472140c7818e38ec38682171c961a942978e46818f1c5471f83fb0e1a))) (q (q (ReplayFast.packedGroup 6 0x3cd445e87f91ea2306460e83b30dae39c428781e907e60f6c37f847706c620aa36bc6bf13361f1466646bf800e24ca35ac1031ba5117635580130cbe10b47a8869f110a391a19dc33b0c923a1219dc33b0c92398219dc0130676394c32f84ab08ba395a19dca7f06760b4c009869f0c9239b4741865f089e1a8c51483df10ae3cd453881e91af209940378fc48d3f182434dc60700160622329c3ab0c9e1b6c391433b8026194c19d86491ca50cee19d86a30e2a1924741433b8cbe0f8c21685ff0ff23d4442b832d06760ab42c889d51991194e721864996260cb42a6cbb7101913be3558e3d1c8a38fc28784ee89d7113c245c20315ce08fa1acc3591c8511764b28a2887fb0e1c30343698cbe167207bc0f705550d6658983870c290cf60f78b448677113c013892a866308042ce431785622cba17dc06904890b9e61e8b4085930f8c2168aa30ff21f4c26e872103910a9628788ca851b2a8455841d984020f8c2ce87f905a607bc4f241cd8a0a0b2c09041998a1e0fec44e8ab3152105ee3e380fa821f007c53182cb0a0a1a7a07bc2b11f01004e00981031ba903461fc839e818708041ef842d1e6a3de4060c1e7011b0dec53a40338c1a05ea009c0c10332034473b810f002600cc73d808d084a135c55884f101ee180434d85b2818303440878e7d039a394406186230181030e73e80c31cd6375428c8e77033239e404684d709ba27e472f41cd818639ac6ea8519033239e416d833c821f39dc04684d709ba331c087822d060a0b4c72881991cf21ad40e6410f811a39dc21284d701a239f40cc8e7915aa076473d8719051a394431180c31cd6331c73c83fb1cee023426b83ab1baa1464579810f077a181a146c0c31cd6331c1fd88190661076630882c914ca0ab43aa8b388333036c06840f7803a2a72068c0d11c8202340618e6b1cee135c26e83051ca208b416980f71cf2080c27d85491cbd03de73b808d09ae07340ec8e7b01ee0ac41568311054a023473b84250abe1e9207bce77011a034411684d703b239ec278819905c20b9c14686a51cfe2c8456581bb01ee04443e6428d9cee023472084d703b239ec26e81d4845b109426b828d0b8e2e320ecce7701a2023426b83051ca2137472080c31cd6256472f89830459066606883051c82331c73b808d09ae13740618e6b1ca20734100850d0c9620c41588ae881a30344720808d1cee135c0cc81cd89f6397a0ccce7d1cee023426b84dd018639ac0e68e7907ee06620e6ce7d03b2331c17d821d039907660ec8e5f1cee023451341d9818639ac73b808d09ae13740ec42fb9cee023426b84dd018639ac1d589591cbe375428c906507ee39e430e891483b30fe40ccd0650a323752068ce411cfa394404680c31cd639dc26b84dd01a239e410184fb1cbe20642a440d19c8239dc0cc8e7d1ca2034440c81d903f608ac4e782b104bf0aac4fb82ac83b339f406881d9039b39f473d86a3011a39dc212855f09ae13740ea82b109e20aac1568a31062211743d281cc845b39e410181f987ee2dca0ecce77011a23720e6cb211cfd03460618e6b011a39dc66382011032079c400903709ae034426e8e790d6a0fec72f83310e09034604680c31cd639dc26b84dd0a1a0662046c08d01a20ba40fc408d862e14240618e6b1cfa073473d808d1cf21c444618fad113a08b2046c08d04be397c0108613039a034430e821303b2285c5b6854d0ca60a7c06881f905ca2d0a12fc1cd1cf639f4046831701a214240618e6b04be082c4858e7884bf073473d83ad1cfa023418b80d10a12030c7358cc707f2232c832884109ba0f34388801d0ede39e4306861d0426194c4ce82fa839b1924046c0d10a12030c7358e41011a39e40e6833b172a097a19dc2b10fb9097e5c88cc6839b39040468e790a12030c7358e7d039a39ec38c8b5d045b331c068802503f20b9431182770fde2d2456841cd839a397c0468e791c82034428480c31cd639dc1d584f90b5e183c116851d198d08b65ae88771729073606885091c82023473c81cd198e00940618e6b07ee39dc454906506d220ec26e84d90b8614d42a8895d06b234840fd8a3e839b030c4a48e6a811b03440fc82e91c82030c73581f901a2187473b833b043a023472f825f039a0da4116865686d314241f8862f20ca14d426e89ae867739dc73e81f9198e0dd419d8e7b03321a8c0618e6b062e14241fc84eb1196419435f848a86772b0473b431785a607e615582c703f10a2619d8369062d07e615582b1055e034428480c31cd639041fe8e5f051207e21fece41055e0aac15880d10a12030c73581f91c820ff473d82ab05620344284888b198e13ac1828e7c8cd7137483245538b4e163a275c0c31cd60fe435188cb10763cec7bc8f5107be072c33583b287fb0aac15882af01a214240618e6b04be07e673c8b95198e009431181f884bf39dc068861d0f9d034627580d11cf239442848e7707fa390412f8e5f0a97184c3c0425f818639ac2a5833d1cfa166c1fb803f03f60b1c558815f03ae0d9c12f895d1a410ff673b85091ca2034473c84eb067a39f429080c31cd6080c4c885db007e397c3fd83f107f63de466384fb1f82314c58a8c4516b2348219ece77018639ac1fe8e410a9600cc73d890b0e22397c45d86130fae17dc0ee84dd05620cf22a5c0130042) (ReplayFast.packedGroup 6 0x43c53182cb0a020b3c39844778c1e1f240874417820e1aac0dc81b1011a004c20b8477079e19842b2866310c214c4662801f09d514c6298809089d71aac287894111aa134223bc6ab04020f3c3308b9706621fe40e482b105a61aac330866310c2159415483110ea61bdc26884dd01d211343e14417882e11dc0818cac88ef1aac2ed83ce820f06e404681b1020e004c27583c785ae0da627d87351f810b5e18384fb1f821e6426b85250b1d0a0e27c878f12b20f1c2e18a12820f182c00983690cc21aa423b89d71d062e5c331842d0ff21ea43f288990ec6041c664841911c2024426e844d0d8619d438b86970ca1041e1008f491822303410088ab066223940e4835d05ae0a0c19a81070c6511de23b83690d52004c330860b074a15f473686d7199200541ef85ff1e76215c4108abf1af11b5e35485db8cc2030a2bec6a90026198430584f90072256447085c30a12163c3cc83c707e2030c4a08cc488ef0da435480130cc2105c4eb8cc904021c821b4c60b0f023a1a0dcc94d0362023472181b91c8a392c35480130cc20bec72387190cc61f94506833f0d860ac426e82ab09ae0b4c39442fb89f2256401c857d10e506e672189d7011906c60d881b905f6100c74542fb837206c400982fb0d5629fc19682d303120ab403482b108a6080c1b4445392de349217dc1b900260bec3248e811d06197c0fb44038db629fa1fec3fb14350bee0c0808c83c70d5c74241b9916202320d8c08d002639244588e450cbe0e941fe81f71c8d02ce0d88958811b004c0dc81e31cce39a471e8e4d0166176c73485651cce1aa43308bff180618ac56986631ef221840468cc305f639742ec850f0f8211dc23a84d10a7e03a42018453138d0236354808c8167078c7338e4d037239a435480130cc238f473080b31cba1b5c7318203172e16743fc891e8daf39841d58e671cd21aa433083df1e761b5c2af84250a120f6c40384731aea09f434a879517091b5e3548f9d1aea02d448a83110f4a3992059c0131cd202cc2edce6304062e5c3d48f491ba102ce73486a9002619846e882db0166157c212851f0a4a0cc46618993081d02ce6e882db1cd21aa400986610662330c0598286867b1984287804310c60cf21a0ce8d1cea080c1fb850f073e00fc08b8e90867b1f0426883af01d1078e0dc81e3097e191c00986cd079d089e11383ea86070ac415483110ea61bc437b8a61178a295a17dc287044f11cc248408d811a0cc20f1c1b90026089c7498e491cb23a140f18e7305f61c1c74542fb9d0a0eac17d86a5122a3a3a17dc44f1d0a198421685ff1ea2215c5b08a71199e35fc1d584e1189634a20f1c0131d26198472c81e31d16080c5cc86a51d1e2a1416985db15ae20041589037055a3d0c18c84dd149e0c0a0f1c0131cb2113c1d58e930cc224547478763067a0b4c24481e3199e009c49988a117821c2c1288d2883c708043fc87a911ca03ec0f1824b1a52099417d433d85560abc15889cb0cce34a412580690a6e091415e8340844f0cf41138e528b3333046b983ab1896138468e42278372396c113801286b31984503433d8372004c19e82d306b2390c3238e870cc216645d38e808b3319841988cc90bfe215c2168f5107be22f45cb87a90b3239b40f381fb089e29c41d98d7907e216dc6918b311ee609441e98ab70e761bfa1acc2d30372004c1ac87c70dae1c14354884c8e0b3a343828e7504062ea236bc65f140e1aa474686d7040620043fd90371ef2175c62287108f8f004c32f81b9075620943e3484d80261eae369876f89ba1d5626c87359592135a388ccd10f5634aa19ec1b900261d5419e8e4309d73a047438203172e1ea4388433d80261cd419e876f0d5239d42758e8c8edf0cf432f876e9087113c538476f8bfe215c1f187f907560aac15884e11f0229d46928e6f1996312c2278a711af50cf632f833d07c61fe415582b109c23e0453a8d25199601a43b747ff8bb6332a3aac1b900261d543ff86471d0e19845cb83df085a17fc3d48f3b1ea2215c2cc8e6d089e2d845388cc91af239b46eb85330a320b6c0f088d7155611cc1328f6d08d520ae1288d228b3319842ff86bf1bae0b6c1988cc9050e1664239800f1662348a3ffc0130ffe0eac412c9150861206612582428fff197c3e3c5ff10ae10b47a8859100251eae35f876f801e16623aace430e6b0d6400947298a1220f2390c3df1e6a1c467a48dd68e0b176c746433d8d52377c19e8e8c8daf377c4c28e8c8d3f114411f44318d461aa474843599c96089e33086a9140d06e653f82d30372089c7318e3d0dae3932113c1b914fe089c7248e590db63a2a113c359037229fc009822708621a7a36dc2d30dad089e72284ef074e0ff472384e3065a062415680690562346c4e28451044d1b5e3d58ad688bb11444c5435994fe06e41ac845d0d3f185434d44e188a227fa26fc2031731117600984318d360cee19682ad05620bf436c81f1058a1d741b985f50376157c121829f04961a440e584730fee215c21841b994fe0b4c009833b0372399c355865f07be22f434f832d03120ab454a80690ef2347c37f845509963dca0dcc1b906af040c6ee41b985a61cd4009845d0cbe113c34f84df1cae138c0dc8f430abe20d43f2835689bf113c32f86ab0da60f7c1f1842d0bfe138c26f84e11e76)) (q (ReplayFast.packedGroup 6 0x20472a8e53011a0204009810f13ae3932087c3ab034a105a047c3a50c1e3f32040c08f0d0a02041d28013021e00540ec8163039a197c34b83df085a3cd47bc8abf03c616d44a641e39cde3a346bd85651f3907361968a7f055a06241588069039a100c4a641cd9c8a3a24353845282c70204087808d002a0e9451b823302c60734254870a83b30204087808f0026102c01383eb08e612441e7810f004e020420583eb0f92023457f868503b228dc1518295045d0766209840b173a0f0c2818c5305e6150444f410f811a023c34280810026253415f810f0662197c34b83df1e6a076466887ff0aca0b4c51b82af03c62d8a0ecc69703b10cc6087865f04060cc466686a709b61672198c57d01850afe0098ccb0cbe043c74486a701850a0e00f84fb1f82135c3f685270aa507162f385af08f900e630782830072109c4ac4127816614a405584d709da0afc55e40bd8a5211b2047c68501020234009808f0662060405e8e811d06080c2828e870cbe1404331859d077e0b4c3b18a37055e2d8c188880e817b1a140468081075a0e9400984eb0cbe02f400a812704062afc0e2863308ee1a946c08479146e1b3c2338d2a88ef0e947e683ad002635f423c8a370d9e23bc233cc450d7a204a0e2c42d0cc63e0c2ce8f79077e09941698c45045a0aac15782b108ce0c4458981c50e1e092c3bc824500d223bc5ba8d2a877b1a946be42bf8b8e16ca093ce8d1d1239bc35283df1e7613ec7e084d70a12149c1ec858f07e21e6462940bd8026020404684eb0cbe1a1411884770406189c05e8cd1199a1a942168f79188a28dc3678c98817b0e947e68203075a076431982bf07f602f409386b10d6629141de8a54824f080c36b88ef04a22bbc09381350a7511de7468e8919961a94061446d8aaa135a18bc2d3062d109e2938521084e17ac2c74331811a0204342808f002611dc1988e811d06080c2828e870cbe1404444859d1f7e0b4c51b82af08da0c443bc8b74866314a405584d709da16cc2e385551579023e0098e431c8a373434d8e3f0d9a391c198865f1c961a941ef8f3b075a13ec26b8511011e227465f433186621b3630787808d370e9438686068d2f1ab43538e908d0b22d404045b79b021b4466842bf9bbe1a946ed41e386221de43a94081810210e404081e300260afc1e745ab820623b215fc6ad0d99020615f808d03c638f404085b71cc6080c0098e690cc239841d58b990d4a16ac73245b788523982040ce611c7a0eac73480811cba16dc35281a51cc916de00986610756030c44485ff1986214c7d68fcd0c1239942db84551a3e312c3678d7505c2201c284822c8b6f19840658a7104a235d46258d1e857f004c32f82bf0b6e390c740844f0d0a122c7364685889e1a14664802717422e7c42c88928d0b2e7c2eb45b7857e078c04684290b6d196e22783ab0bfe13844be903710ae34945b08a710c6a332a2dbc3ab0bb20eac2d5cb5f1f990afe00981e3011a1a5c721865b1cda3a1c32f85b70a0206e412582511a4601a430487270a6e091c3ce82bf06321b7c2d587728b6f113c2ff842d206e215c44c8b61076629c40c98cc907e235e4741806f0196092c1288d23002216dc0758685048a08a45aa8a350149196e743865f074e113c34d8e830ec6196c664802712662284385882b1781196e100865b1a461b5e51b86ce8cb7094432d81c68d9f01a429b8a390f4606ea34dc3a703491a5e0f1808d0d2e0204009865f0d36113c36789830dae1b6c3528ccd089e0eac49f85090022223c55f8d7c8db7334422783ab127e1424008888f157e360236bc20115ce2d82368cc4b1a551b3e1d581a50c651a6e3918012810314a41d5842509ae0f9455e8ab90bc602047e646978026197c0098e4b075618ac50386a511ea3f32328cf791f0118d66258d7a8c6739d43528e708a033a1c3528e82885314a421284d707ca2af45108b0f1572178c013842883c7078c21c8501020e0cb45dd86148bb318547e6457d8d4e15f21bdc2031f020dec2ce450183c6162c00985010af9162e30481068afb040c6ed45018cbe138c35386ce83c7023400981e30afa398472185011cda3a04101844f07ee08fc0bf883108e61f6453e8c428afb078c2be8b1316be18520f8c7cd03e229fa2bec08d03c62c4c29484d70c2a1b44525453180de01a46b8845d1a35078e04681e30a0b0cb415687831529140653f832d0312001c2c544eb8662023220bca7f044e1c2449f43318f06089e1a68fae83c7023400987270c121f3c7308e430c0e002c0dc824b048a09940f18f3503d20b4c40441e38cbe20c444d81928373113c32f879309ba211c82387610562270a083c69b14fd023608381b1011a19241e341b1905a394a083c1b1020e02341e381e2820f06c408381b9011a004c20b82cf044e0c0c1988b970f523d24355866107be22f456987d31f0609946ec8ddb1ba618d438c85d90a1e1a5c37c84730ef21a4a198c20311050c0e7488e751d1a143c19842278372105c009808d0362041c25f817d06060b3c00f84eb172e15943fc85010816009c11345018462333466587190406072453082b10e5913ae6688e911d1a2bfc28483318e3a377a181c1b9082e02340d88107059e00c41188201097e05f43558013079e19845cb856506621fe4169830303910b3e307801f0a0a) (q (ReplayFast.packedGroup 6 0x4c601c821680ab013c01c804391063a0201cc0390c3e00a201cc0290072010c02a86231cb21aa472d4055802600a401c80430262015210ec6231cb104c633086231cb5015602180f10052004c02a825300720f1a02ac21d04d1010e01486010f0200e409880431cd21aa47334043839a03c402182030072015473983f715ce1dbc1da4055839a03c4021820300721aa402a8e74826307340788043040600e400984df0cc23a4c73a8e6900ab0fdc0548dde808700a409881cd1c7e00e47258e490d52004c33080f1009e00a430280431c7a0bec7238719085a0f7c3eb8b33197e119426e8a0d0d85010e3548661039e010c1ef84791f5a40dc5998d7100aa32fc6258d1a81e300a40278601044e004c01c804f1d1a1984014861f0c423a2c73786a90cb500e60148013007203c414a86230702393214ac62304d20cb418d80b500d235cc22e8d1c81e300e40098029009e03c213ac51307c503c63e682b114fe0b4c56b80f08073013c009802900720e04731403983e2188473780f1065a0c6c53f87cd016a01a416982b11af6349423c84510072142426b842509ba157c2c983b681e33914300831b0c4238fc29880f084e3188473942698c46188472742538c463932113c7811cc508761fb85ff0d0e3eb426e8a1f09ae142444e86230b3107c63118e54839b1884014417f8c3e3922098c6231c7503c63c08e3c80ab11440cf404f8c2e00a2025c07b00922eec1a38ba2807311e423d88f304ca20640e5402980720c1411381f102fe013c01c801304a600a40258e731d2637747428d7f0cc21594098404b8c8e087432f81cc805300a419b8329070609d403782e50542174c338804b00aa03ac07883cb14d64002129c04f02fe089c1b4423f96a62eca113c1f1007205fc117421588623a3c3528e92839b0f7c79d81cd08f20854403421d8d6a39b210ac1e10a1e375a0f8c8b5009d078e3978a3106120aaa0bfc17f007107363a08d7882ff29fc0c48007065a29fc172817f055906463dc8fad07f6081c094889c82ef0094656410f972621ba07cc60b1391013e07c804f021e10e401c801306ae197c35585ff1f5a23fc152810302ee29b46ec417782061d0c47c8cac821f013c08786b5009e10e40278039002605dc32f84bf0c8e00b442d40fd843a124c07e8415050e1824341865482ef013c01c8177065a30f415682770f1a090c1a48215162d05de1d3862b00260cb453f8607055a062415880690b56138c081844f13da343a087c94d009f00e4182804e81f30c1401c404f8072004c02780f91cc2390c740810f0c8e3a1c33085ff206e25f423185d71cda348c66483a7005a1afc556410f9d0a043c73683f7089e08fc4188f3b02ee375a087ce85074e00b432f89330bfe1a8c3038e830676064207cc04f0072004c08780f91cce3a2c0e68e730e4a0a046bf41cd845e00e207cc10f009e00e4009865f03c639a435485ff1f5a03e40e68e5c81f300e40168e630026197c14586e70a120b4c41e80f91cc9078e087804f044e004c3aa84dd03c607c435486d2844f013c0878226845f00b44b087ef124209dc12983b907de1a3a113c039005a258414540f9831603e20fac0691559078e746866103c507c66ef8e750a3227e20f1c3ab1bb239bc746851920ca1aa4021889109c23eb469288070c69076617282df005a09dc3f78b491245043e027803916261854589831b065a1f3453f8c3d03e20b9c00386d904d2043a0dfc79f05ce12041be418b859613f44d6417f84ee07d4059c1bf0485013e01c8013009e02cc0c58e851cc239b474386610086215c2278a7102fd062e059804f0072004c0c58e671cba39a433086a907be3cec0e6cdd10a32201c1408d74831702cc02780390026062c7398e930cc2113c1408d7f14e2213c7a88b61199e009410e87ee8317004c0c586a90f55062e32f8e75089e377c28c888f05023602059c0b30072062c730802d06b609dc3f7828100d2124c0fd8d791a462d3c664418b831600e20d4c02d074e09dc3f7868f0c82181a0c5c71501fa00b414586e7122e0fa416f82e506ea062c0dd40f9809201ec2d28bda809f00e400980f90b1606a47428e611d0639b432f844f1452215c0278a711af106a62c58039069a0c6c1968a7f187a089c0038277021f2c74087417f850235e207cc0b3007200b438a80f91cc203f4664804f1af20d6c3f7806903f62d3c691410f96961fba07cc837005a30f437382df056a245c11e80f3863a06ea059ce431c7a194c0094039810220b401c408d862200d201cc0cd010203cc72d808d1ca600e472b86a50166393c72983a50026007c7e08283157e157c7ce8d728167020404680cd01e6394c4eb81268073023407980cd13ae02cc0e28038819b0204079808d019a20b4729862b1c9a004c0878e4f089e08fc4188f3b115205fc284847309ae109455e85e301f1043e3158428819b020441680811caa38ec726801301e6396c330808d1ca6260c72b87630026113c51b89650d9e22840668d1c81e703cc040882c81e702040468e53021e004c32f8e530e6e393c0098c4d09f63f0451b8acb09ae157c2bc85710376142429083a1035206f46b980f304e2121406c410f8102043c04680131c9a2c4c18d800700de01a45b38d731a3a1174727416387ae0ae441f84dd10a628aa087c081105a) (ReplayFast.packedGroup 6 0x248c36e837d09ea12020dac063005a18a437382df05ca02741d381b50c0e032430a830790fa1f9a0dac3a7036a018a17ac6a91b9109be0dd826f15a10a163548e3682670b7c172887d07aa29ca031c09d00c604cc05ec52909ae18941d38607017a3ee45a3413380c6188432440e5820237f2031c09d08560c1c312812701ca02ac2bd852909ae168452f8027000e29bc3128a370e6e23742788fd31be6364467285b3090202541428b0f096612ec1ee8d3901be018c55882c705e9018e118846900c604cc49340e581ca0c1e183842b0b9e0f1c54f4307813a0d6418384fd11ba147c1b543598b9e0d641f3c4071cb50dae0c58a85059625da186c4d70a8a0f9a093c12708510c1e1838ee10d523b8a183c6a50d463b9202bc32b00ae20341b589c080af01cc628832b0e3e015c40641a3860e3f042a0891281932c4c52881a301920c3204ec0db0139056622880fe813b18ac04e815913ce268407e41598c56027430d815888271204346422f8c5208ba19ec6ab0679029e03280a685e7070417941a98c3a06a2025c18b00950f2e2ea83ca82c30c640b0430b86161912207c6970a0103262768ac280030004064438789a6253a1a7c611070d09e6374827883b30eac00640ff8cc2255203dc18b00f503c61a78a0280070704001409d885602740ec85cf01fe03c20ecc3ab036b18a401682990dce044e31481d90c0d02764eb81130c3610ac20981b50b9e0274294842507ca0f9c2af83f1165506d6215840f1bc1027620981130856173c078871502022f4c7008bcf1bfe37f4330856b0d52113c3b18b2b086e3d5429f884f10aa139c44c83bf178219d43a6824d094e02743bd81b48827044c2158df3081f173c08080f0881b01a43b24407820238021eec0670c5e12ec4ef4195820237c2089c02d053218a437383ef0516147c38a81e302260f740ca868314810656314878d0d1e19040ca4113805a18a41f581130c7e06521f4c6a31d9d0d6e5858573158903fe0808dfa81fb18a407e83e8812b06f42b984d50b5a05aa026c92906b500ae31083a7165212543dd806f04fa00ac34880d7048a12e4026809501fd010e0018de9140204044948042880709f457a835a818b27040628700879f0f7c7b28f3b09960f6a1e1c1031c210ee679a8f790f89000e5418002821b03047d69037021a232a060c20101810e8e34e826287070e947c743798202388a1adc10500850cbe0818e3082b7040c70f40039402000c021832f10462eec54a87870f06208c81682fd02b504362848aa70a19041e32183c9021a27c2001c10700060d6c1bc43818a321c721bcc101080635a21abc04911ba062c5dd82cb0f350cde2068b0e8007041c001833704020d5a19bc35b066d0dce35180c286af1f341678a7e866f04042018cb88537077c0ac41db89022c3a0acc31b0c922ddc58941518f06187c257891c82931c2c68840038292041c18d806913422b2c0c687cd14fe0bf416982b1000e000c19681ab03b60f440ef8ad706e611e4080815902a217d41218357053634645f983370222382426c810d01150d5e3e682cb15960cb41ab437394fe0b4c08387cd05622b5c500835b06d3040470f435b95961f34165832d03be0d5e30b80b70c910cde2288adb0866142442784d71ea227aa0a8c337131a05444f743538cbe0d26227888f0a1224fa0edc1db020e077c1968353101a246c2b8834886a70eac1d18a7683b7076c3e68a7f05620b4c56b834d820238521a4c027047220440d18525081d0c4e5da82ac83b7041c0ef8313020e00440ef831b0f9a0cb453f81db1596001c0348a9506e620345d687030e12107402e841b16410c4e189861b0a52192219dc1011c2106065318a85046618ec0c043098bea23f40dd40b78f0602dc0c9c75b0b4a1dda0aec65f0325041e19d81050202057430c8783065a0c2408343418cbe0f8a19dc105067604040ae433b83be0c6c1968a7f00160ab417e864f154a2a5219bc15702962692198c65f10850ca630c8c12863b095c0dd4309855a182454a43038202387217dc47310250bce0ef8201080d0b9e30a8238859f0b4c15889ce82bb0cb453f82ad05a60ac456b8e2682b305242af815d02b2054c3af875d17560d4c4c440fb820237aa050c251014203ea0b8cb2502e10afe5de883a82e31d9c03a8587065e05c42e8875e82e340b4197887b02e10ad61fc839a854b0b6c28c867881831fdc40080c080bb01741bc86588547005c58641ed8036118458c80dd0c1607b41e54295820232da138c1011c25094e7a48e1283e3080c622417f802600a40bf80391c86013c021825303e20f4427786010cc2007c3e0881f01d1094e0f883d11c963a1c30f8e93068239a472583d11d260b3c18141f1836207c4129821d0cc209c41018294854301bc13e8244852b28f456942718c4239ba10ec6211ce9010e01c804f0052010c12982710d5605fc14a861f04390a5630f86a70d563a2c7478203059e2a1473382d3132213042a442718c3e3a1435180bb1d05094e0d886ab044f187c13842178c4239720f8c6211c7d06c63108e6c8313188c729413180de144a021c131008600e4027802900260cb453f82d3031201bc0f886231ca6393c6b9861f08f23964287849d0e322eec72b4131808600a431480390361010e01c804f002604c4021865f09bd))))) (q (q (q (ReplayFast.packedGroup 6 0xa9c0c68f7681f71a8c75d81c512b2336428483fb0dda227200ac0fb117e005207dc01501f605040e7823310ca17fc7d68a6d11b1073e0ec8a37164e187c07d89e902060c642fa86fb0d22185423986af039e2332119cea71d961b546f74141828203ec136850f0f820fc4119826b00fa026a136c1f5164e268c49e426b8cc60f346c487b11b1507d60818dee83b32be44354141816203ec2ff8fad10c6007c4df8103028237bc30f8af9146e27a40b086cf04da1bec34786910f1211cc23f84ff07ae0fc41e4845f0a8e258c0a2802e828301dc25f850f0f822ad41f88473088e3f2422f855f09a213748008601073a09aa07dca0115f204140a0406388de258c2ab8546802b005476085ed01f5005600a80631d35067e18a812789e20f82031c5ed024d00562e7801500c6031e2e78a2280c7018c0638077072a02ba0cac3f7011d031e71e81cf018e11cc4a24063940205040ca81410d4a1aa40808ded00c637ba0a0ce4b0d4a1aa47238e49069e2c9a063c5ff1f5a40dc0cf408f83ea31aa031c18b164d005600a808f0b9e280451189e917120714188855f0cc60efc063806302021e946f840c79c9628343a8408f802a173c0638cdb07f608140a08a1b0bfe10b41f1808f1d8905060c08ec2818f01dc50083a913d22e24188855f018e05042ff8fad020207641fd81bf05163f346f741d98f4a338a0a0c0c7171227a418c83ad14020a6414d814109f2183c4ac8ba312a105060df8cde818f2e242af89e906220eb450083a91c9632fc0a08fcd037e3922047cfad0fa61ea430f852f07ad00562e7801480c7018c72340159402031c03b808f038a005403e808103b20b5c35282c51da10b5e76682c58c3e27a41908319171213ec51b83e1095a15d2145c3d907ae142423984d70782111a063c28b1d8d023e5008149075a1a94354808f018e0a6414dc1811d990a6659381011199023e66f808f19c10a2e35286a91d86023c7624287820a004a134c44d019508e618b801283eb2aa455141db8202391a0dfcb3307bd03ee07d8e44837304140a741b59c4e09440dc41b188a222920d1c04f07a206c4014405b802a102c013804f15fe016c1f5414f84d200a20a0c7a5117103a622a80e880b7172c53385f10aa217a402d40db820238a2049c30b0125013e015804e812b0aec17281b481031aa41f44063820237b200cc01912b5017622888b2809f01c402e80db00c60bd40408095009e388a040c04f0155018e04a808100ba013c0318e22812b02540ef805d0dd20b5a040c04f0efe0202099c65d1c49044e32e8d4e8157173c040409580ba013c0558621012a044c17d8eda82271884055805d009e00b414c86e71c4604cc04040958156017402780631db600b413f80948157017437480ab05ae1ba411740ab809e017411c877f176e004c1738095805a0aec18340818202004a02ec05d0226020402e804f01561cdc75e408180ba044c04a80030101025602e8113009e0f440558141012a3b6c314802d05160fb44b681010072068c1ad414180ba044c055804f0efe00e40a087371db50506089802d159e0de2089c14f02821fac21240ab81560206040805c815702ac027877f058a076a055c05d015600b431486e70dd20e9c089405d80e201720a4c1951c95049e6f081011c7503ce0808e8c80bb013c02e805780ae379a02ec04f01e60174093828700ae388a093c0f30b9e188401c812706f101760df804f01e60cdc14d85cf074e1ba4310804f00720c34354833f020219742ff80c3173240dc65a81fb0292009c20a89150022147c0fa805c867f0b9c01c4337837e013c07985cf00720da418686a905ce080c32e8b9885cf04046fb429b80ae38120dfc04f01e600b431080fd8dce0e9c567811281e71dfc01c829b0c4200b43738c3d05be06fc07e89170ae203ca0dfc2e7047200b440881be862f04046f3430d8202389214dc10103b7379c0018df681930d5c02540ab8c5200b406440958c4a1084093852914be02ac26b80070ae615ec2768095080a076a0abc2b1067d02f60ab8dcb0d4a371a031c3a7006602f2027c29b009e10ac310806305f729bc2cd8a5f0156009c06d8127058e2ac40b2859e80c7013c03181df05af0b1c558801d05560d9c175838f16a2283c0eb801d058e173c166c25b145901461668050809f013c14dc6210536018a027c2d7009e10ac17ac6250b9e049a16bc04f08560a1e29483a71f9a173c1f28336850b1cfc18b871e82af1a8c17a405d83c60172027c04b009d05261f2830c809f013c21580818b9e0b5a027c04f05cd015e2e782c4809f018c4f3804f00ae37b46f180811be1015e215861b03be040402b408192ca01fa02bc057010102760ab809c809f0e9c031836b0cbe013c7058e0d06e61a8c65885ff004e0a1c42b82fb0291013e32f806303be0df4292804f0e46055e3518284809f113c32f842b1c6a38e43b18057009e06ac2b589651eaa236c26e803509b2055c40d858f0f3228121bec42509ae157c33f436b80c610ac30d81df0202173c0404337815614a426b85a1066d0d66080804e868f01146d342c5820200e20dac9f315e206ea04ece390d4a38d2031c0630516147c04e81b5037e18a414c802d0dce0a2c28f8ac705be0b941f7835907220b1435082ad068e1b8427a841286b30a640168a4f0376) (ReplayFast.packedGroup 6 0x2bc0b1805702f207d428780b3046606a423986bb08de157c22685068353138c1ed883b10823d4443083b7126a2c02059cea51d5201fc0828fad1c7a02cc55a41799d863b1c762807f1f5a05e423986bb08de157c22682e682f307846f4416380020f44057842b02c502ce2398c4f047211ba057c057028202cc7ce85cf0ad1015e02b80ae80c717b40314177891a1aea02bc057000205dc32f805709f63f045b484d682ef013c0b1c8b500290526080817680af015c057c4bf02ee013c2e78a5a80af02bc4ed80af00ae1e0c1d58fcd065a0c4a02bc0af0002015c027865f002a0cb42a689d080af02bc02b8ea71d3e26e435183571d49015e0578001029226e402b41498692013c1d581f3024b193c00a40af815e0f742f6822e815f06a400081251d5202bc03b85e10abe10ac02783ab002a27a40d2831105f502be1d58fcd1d3e26e43528ea50b9e02bc1a74125835204941d5861f0c0e01dc2f0855f0856000402780150c5606942f689e90622076c3d28148824b06a41d5800102c6069402b83ab1f9a11e44dc85cf0372142426b8425045a13742af82e1024a1b3c69b81791a65058e1d58fcd009e005430a84790d5e173c01c8163060d08fe2788962835306a42e7822f8cba05220d4c001009e06a400a86170f9e02cc4448fbf0756181c2e7862b00ae2e244f4855f062205243a88a0d020200d447b421b8cc226e20edc1db11ed07ce5008ebd0d463aea0d4c04b137202ce0408ed10d4a3b32012c305004900060008305016606a40128de883530c1401281a88373113c44741a9800202cc0dc85fa82ef37a40278de482670404014410f80e224ea059c1b9000209a2012c0b303720092000c305037200040598025804a188c0278277021e2b2426b83e5157a171c17b410f809e10943ca8b7881bb197c099402581660092051c6a3137100b60808e68804b188c1b0810f067100060bb800101ba359a000c177000203740514001805a05dc012800101ba02cc70e84790dd20e1c1bf414f9c5a0e1c39c40dd804a06e406e402d82ee00b40a783051e09053e0bb802d004a07cc051c3051c5500b60bb814f1c2602cc374802d0e2a08ba016c02502ee02cc0a78e1d005a18a43748177137624847168e2903f60b4c1f78661014606a4713414f804a077c0dc814e83e7077c43a814f8202053a0bbc02506d503760808372804b000401280dd01660c14311807704e609dc06a881715a2092c08781f303f60e4c0e3821b0fee1fe415a876919ed043e13b8077102e09cc31182df037608fc1e040dd80e2104a068c6a51c5100961bc80010206009406883050372156a068c0d101ba06e40828176804b188c03b80dd060a06e406a80250496156c1d4850f020a376c6568915021e37621bcc10300e206e4203436b86d606e613b82f0800300040dc827705e216c20dcc00104ee0bc42ef40fd8d5a0de2000c1b9000203f20c4ccfd0d4a33e2000c3d103be0c1413b80b300020bc40c485c101660c1408083871c3a38b42b58f9c879f11e41e741b9860a03f41e8827701660004178836a800301dc00040fd81fa06e4209ce1304ee0bc40808e6c83730c1407e80b3126e09dc17881df0826001c0dc800184ee092419080d5102e188c000826316a628643648c3e882709dc17881df01ba06e207ec02d0c4602cc07e4407820a374a120c26504960902202c1051ccd02ce18d8007187a09dc19689bb01661f321f6c9371dd10fae08286b482c70fdc0b143e9a01630fa1eec65f0cba3afa1eac839108a0fdc37583d8879b23745b48048833f067c2f0420787f6081a1e0c3a90c46181a06ec07701b909861d5870a846f11e43f140dd84ee26ec49080d50f960922000c46100022c7c031400180d60ea42308b190a3a163413080dd0002059411b426180d60ea42308b190a3a163406e80010b8a0982043c25108b2021a083c10703790e7e14a8cc8873b23ac24443958202385a14dc425053613621c8c6231625081e1038a9084e309c4736411989c604621bec3f7073d0de63558ef686e7188c0144189831200a21b5c62306d30414014435b81d6003c02c433f820a191a19ec6ab0d5a3c3219bcf1f0d523c8218bccfd0d5233ea13cc27906ee1a94793430d9aaa1aa46ab406d86561c7c39f806d138215ec43d430b85060f1a183c10111ed018e03b801f09f6148c2f78fc1095a15dc58c806285f71e9475242f585e231d462742e78f4a200c06542e587f226d216bc4510f4d0b161db83db089a11cc222429b8a1219aa14cc56506790a2e6258d3084db04140bf426b8d5a1aac7684269820a253211ec7a10c6108e612582688467040c6f641d98d4e1ab47674015802a173c11c4199840a066200ac015037f06fc32e8a011d8e073e0818df0838b2b34081850f1bdd06fe32e8a010bda05220c6c55709e20af44964015802a023e755808f12763ab2047c5ed14b1005600a808f02833adc07dc1031bcd023e75c80fb1d3e0fdc04783ab02823af406485d882831aa43518ebf06ae3aea07dce9901f617fc7d681411d7a13ec00f8fc109ae170c28483d907b60fc423983c913e2168c2e7858e82833a6407d8eb9037e33640e28ebb09f6135c284883d05b6379a07dceb901f63af43c08a3709f63f0430784d71d76148435287331d7e1cf43bf89a1159608f405b864316b2)) (q (ReplayFast.packedGroup 6 0x64c3af4047808e000c14680d1950600d2063c4731091012e623891d02a22172023c04b0a96011a031c1011c35011e02584fb003e0e9426c84d70b9e170c0238abf0fda169c0a0858e808f012c27d84d909ae170c28487810b9e182c300855f0d9a013c00f803500c60f1c2c78039050617ac2d385a3093216a408e83c90562011c1f882610142031c06880e9040604cc09680dc826707243fb885708aa10da096cd4b0d4a351a074c04f069903762168651057d03460808968818f0f6441d883f108a3cec3e988530f520f7c06880c7074210dc22a8d0a81a3080c571884b0c6d031e78b86a51e31028608080dc810b14d442f404b851a0604025407d8202016a025c04b00fa06a462380c70dae06a44f481610b9e103c51b8077020a08cc0bd82030fe23cec79a87d903ca079c13282d306be28541c48071164e187c14f869108e60214044cf070d4a3c0a042c23303520f5c0fb83f103120744030407d8302012c1d2801f0282012c03b807d0112031c57c80850cba261a042c275143901f6025801f010a28bc02581df00f902260c0804b018e077c044807d15f210f4082865d00ee040c1f185131bb101f600f807700fa182c30b84190122311c0dc816308b6123407086bb0b8e1a5413d80a104560bac5f885f48143195c09680608113012c038801f137e077c04d802e80b703447164057933601cc08081a28097012c02b80ab1c39015e02b80c7009602841434057916a056c025c1810112015c025805b116a031c07480db8d4a173c06d8e8281d30e9400f8abf0cc20f8c44487f910a60dec6de82370b9e3a02044c0c7116a012c17981df0462015c02d83a5011206a411986a50312173c36b8fcd1d06354c1fd817d0ad6290c22a83bb14910226179866103be0f8c444859d1f061fe442982d304ca0bc404481ef090d022667b8e8104f208dc0378dbc80af012c45a80c700ae17f40d485cf0dae103c6ab815708aa09443fb87bf10ae02240a9843680af031c45a804b1e42080c02d801f074a015c67e8abf1b8611e471682a51e4e187c2e7813280af080c1fd80571aae09546e1806f12fe0644716405780d209e41a0404b80b622d4063804b00ae0e9400f8abf0d5a19841f187a901d20b7c248810308f20552074c5cf092211e434540578d5a19841f187a90186015c16f81030f2d012e45a80c700b6012c13781ed0142041474883811bbd028603982f106560994440824680b7060405088b5018e03a402d8f011e063c1c10186a50cc20f8c2ce87a905be39b40e681cf1a85073636b8e1305b63c1202dc8b5018e1884205899b15fe009c02d8a9700d201cc2958a5108e6068c27f865f18a6113421a884f1ef2055c2b58f6502f7055c11986a5040631146a941579e4207c46ab40a1818e03a40508f031e0e33c435285da814300ac06388b50cbe055c0e6817b045e062435280a11aa505ee32f83e30f5207d416f81a30202345c0bd8cb683eb33dc0bd8d50839b0bcc03486d703520f8c3d4827919f63d2465b415799fa0a144c340e9839a22d4063827304de016c140815701d2351a0abc6ad0aca0afc101866115a61f5c2b286ad0cc203a40fa876302ae352216fc6c705e10afe7bf8d4485031984356805b07c61ea45698f7900d21c6c436405b874a007c55f8621133601a402d42738b9e09ca13cc7f90f521f120e6c1cd0d5a1a9c2e781051d21073613c81050b9e07346624279818e176c1428273820a0874014426f8c3e09a62e7836884ab037c15f8a1e8143115405042398d5a1a9c78542339e3a1a94790422f9b7e1a946e140c7851a031a116cf071c5a02a479341f78c3e08141fd889d03ee18e20e7c4551165031e01a801f074a031c0a0cabf0135031e01a895f028200d403783dd1d863b1c352827d11123efc0634141828200d40e78565016a0c443d28232844b17d434941f78a1219ba0fac59d0f4a0b4c45341f384aa0c9c0dd41ed820638e20c6c38f0319076e311826e83b3013c52941b9924a07b20d4ca8704f10526011835a821f03ec74d4051844a014207dc281000102be35781f680af040c65c404b820638ca01ac057015e361c01a877f0b2a35c201ac057006a02bc0258d86806b015c01a8d8f1b0a015c0578d871b161a9432e80f98cc60efc046cb8913d2157c046403580ae363c02b8d8b00ae1a9426283bf0b9e35c42b580351efe0c4468282ad081a0aba057c93d00af015c07c80af1d5a03ec07c8057015e3ab421585cf0292068a07dc0711d6d03e600088bf01f203ec057810e834319744ee40c785e209242b4808c815f015c0638001117e02bc07cc42b019b04142e7817e815f02bc00080f907a2005430b80cd02f3185c1d48914819b173c06640f9800203e2057c057015e06840bc8ea11d86280475b84790a0a3b14351837e834302bc02b80010342010c74d41a1815e0f4400088b5002a10ac0264179815e280402640f9874a0f4407c801482c70f2c4519000815f02bc02b800102f2058c2e7826882c7187c1e88ea11d863b1c352865d00fe1d8c2e7888910ae058c7df833113d2005418883190e9e28dc0b08779176105e605783d100ae00040bc81d9035210ac00a860b034106a61e883dd079e311c00a417987a23b0c763807f116a173c42b8015046e390a066c1050199058e75b89790ad202ce23c8f64815f) (ReplayFast.packedGroup 6 0x10e066807f0032187c3028035022e010c0fb811f0515010e00c8042823f006430b80cd1d8200d43108ead00463adc4bc82d6822f187c066807f00323b1430b8ec1006a18847568cdb166620c44b8844d0716010c0fb897907bd033603f8019022e00d401180190199045e03f8117023e187c30b8131065e05340378073050e000c0828d7f15163a4a0a6c51307a904c603f8117023e187c30b81a1065d045e08f807f003200fc310861f0c2e3acc7848131022e3bf2098c0191d66000c19e8f0d0cc20f8c0d8851300d2352208fc07f0032047c068c00301a1047e310807f003218140988617007e1aac08f814d1d5e00d475a8eab016a01bc1688565172e19841888cd70f520f7c3a9820507fe112c3ec86f10c7105363108617029a21b435585cf150a0b4c5d38661020a08720a6c5cf050d047e01f807f0262008c00c80350c42185c4368117822e01dc28988390c3e185c3008ad7134e0ac41258247142a1a2423786bb089a0edc26e8a930dca0c3c0298345023d04c603f8019007e188430b86230a1e04c412a83f714da419441d84dd1ef21f4c09f865f002904fe7c08203056218e438b8a928263185c28786ab18d608fa08ac1711c0101fe09881050206188c57d40418cba3b72011c27d016a026c24780410046045201fc03f00fe04c631181199bf2173c204407f807e01fc08c8623020637ca08cc6230c2e04c409f861f0c2e188c76f81191bfd04fe1be880a8263188c41440f78b9e395a03fc623007e1884471403f8c42187c30b803f00fe03dc2e78105042d03de01f861f0c2e188403f80f7020a173c73240f7807e187c30b862100fe03dc30b81050b9e398a07bc6050c2e187c310803f00fe006407b80351d4e066466a8011004640844a540f7807e187c30b862100fe03dc30f85cf080903de1c0803f0c3e185c310807f0153173c2dd407f80323ba47508eef1de63bc41c08e06807f185c00c86210c3e01fc01f8f031e463c7476183f70006080c1bb8f2503423c44330842d07be1f4c0ce403f80fe188401f81031c2d00fe00c86210c3e185c311803f015200d47678a01080502a607b83f70006080c79580a91c6d03de00c8ec900063ca201fc03f020638ba01fc01902620a6401f8203002900fe536883b1ef2143c1fb8019007e005416980f682631ab400c8ecd03423c6c54586611b8e04c41f1407f80fe04fc271814d040607e4101816d0b9e0414113416d8942173c3108406829b138c00c86210c3e00d40a68eb302da335c4d48c6d1285053600c861f07ee071209fc617003201fc310861f0c46181409f814d002a068478983811c3906861fb80770e910536310861f00323ab40018f071e0a1a8c70982db0cba2e9a09fc019008606a409f8ead1e0a3c1c1018b970f52094a09fc01900860fdc0a681a109ce13940e98fad206e2dec09f828b006904fe1fb83d708ea22a42dc820313b2286c2ce8c85190e04d409f41d38856006444a85ff0cc225e43e88f2683430fdc215801903a620c481b8f3b0bfe287c33089791b8601bc4c7414d87ee006402181a1206e0ed400c804303423eb41fb9037085e10b43e98f7907be05341bd8cda834310ac44a85ff0cc225e467e82071e4d053600c8b330cd23b1203fc25503421394273861700323b040018f210c423c0430f8f1f0d4631f463f8e270cba01fc3b182db0a32222456f8fad0b3a2bdc1ed87e1075e05340ff81fd0efa16f433d824f0c79068612a861700323b040018f210c423c0430f8f1f0d4606846a886d31e1e01ac713865d00fe14643a38fad0949068630b80191d82000c790861f1e3e1a8c0d042558c2e08fe08181050b9e37620a0ca150d260a7c0a04171820a05c46e7412787c2049c27b81bd062a22b211cc6c5089108d61d582d0846314dc11842338a420d920cfc9e9063201dc3d1861f146e067c23f857484630a8405a825d177105860b08bba845f0e8c348422b808e33b2073c0471961021e22c80e7010d085665981011989022611c8088813b0274080821484372a1410d8ac111ba00441ba4223844604046b586a51add088e1de8d80844340dc7d680750b06109426c850909ba0b1210fc30d0d5a1aac6ac421b97760b2c03d84fd00920d14091418983121ab43538d0083ef09ac4a341f59be21a946f640fd81fa3bcc3548ef483e7006413641c99d661aa475a41b9837207220c5c3ab09fa0b2c0c58ac105a21b8a0bbc57702ed0196032871281bb03740dd41f18c2e18341108a9b0d3a120c32a41ef864a03720f6ce8511ae375a0f2c32b0e3e10fc2ae416f865601cc0b740e38d4a038a0ebc6a504350746330856b1ec1073e70d86a51c2d07366e58aaf1b89072668086a919fd06e635186a51a05064e35186a51e19064619182ae830308141fe41558b060a6a00ccab1058e0aac1b3801918a2087c0aa8ba482c705140b1417b80e61d120b1c5e9047d056e2d3887282af1974734414188de27f425a86928067197473a401380261984668402f875600ca00ec04f005d006600e82c70032314415682ab063228b4180814082a301cc0a840198032096c0348a390c1a075c3ce824505560bfc5838234828305045164155803a0e3c0a182cd044505462fa824903e609120a0c9530b3d04ce22883f70762255c7b0412d8c1a274206ec78701b903a61968ab081bb))) (q (q (ReplayFast.packedGroup 6 0x20c4419883500d23cd43f087e5020e19d436585f311a20a4206fc049009e36cc00c803503aa35bc28a850b01761a8c5e18bbf08e60f4c06f897305f220c441a8d0d0496093c1268f350fca01a408385f311a204540d9863d0ed61b2a08ac049009e36cc23a8dbb02aa088a083c2d9170607a206ec049003200d40278db30562232c1ed847301d2037408382511a1a35bc080806d1b01041e00981cb208e3de435b842c81d31134227846f1b75037e7a183b7128a36ea06ec01300920eac1588019006a272c066cd0d1ade01b408085b6817707fc16a89ce815f02a400980e309ba13642af87a506220abc16986a5085a0f8c3d48f79003200d40e5824b03d2099412140ab8abe2e22054c5cf0fa9028615d8acf05d21f7433685f9055e07ac144854e809301240008391176e0aec54081db110d0126050804f00c626840248d9113ae13ec7e0801f09ae15e429081068093018c05580630152366403180a1085601245b88d5f005e16141ac40a98026018c0278d930266341c36b80a08093004c050804f00c6364c0548d95015e012446e89830abe14246cc844f120622a2057c0630d5e02841d588fb1f9902a62c080488143018c1d580a10152193c6cd40a9814222d400980631b3a1a8c35780a10c56013c6c98d9105ca28a444487bf0fc202a401a89d1008a341c043c251010d02ae6ca8b6b0fa902a609680a180c636746cc83571b36004c057408380260652031c019000600d2026cdf50202393a020c0ab1bed00ce7768003021a040c78a402580320352009c01314020132009c013009a038401280a90bda01040818114804b00cc07d804d00ee0092019c01302020452009c04700661974009804d00ee020c5b28063056a280420840338026013403b808316ca018c15a80331402011c547815680c700cc027804d1402197405080631ce9028601985ed009900ce0268a01017601c408f80bb009a01c45008083020a028401940bb81760134009807701062d9415a8a01020a197406640bb8026013403b808316ca0ad450080a1008e055a050c2850025020e00c81bf009b013407480a0809b197c04180fb02c602840268ed88107004c07d816302da02843bf80390cbe0cb418d8a7f0f9a02d403482b105fa05340d58d3d04a2037c0e587f70f7e02ec5658879010617d406e86650296090c14f829d1261058e05080d180320342009c1710026028600c85cf014201d20a1c1010b9e01d20a0c10100e903560828075807200fc014400784ee01d4003823b137609fc10682590632090a03ac0fb004b035401282bb06d9009607d80d504ee09241cc8623136e0bda009c077004a004c5a680fa8027004c0b8811502e2004c03a80410bda040405441158cba3802054c65d1cb501d60098105020632bc01280130752312c03a8dce804b004c070802502e2197405440e180ee05c407d89f301aa09dc0708b1b0bc612341cc83e881c301dc07d862301aa09dc58d839902822e2c1b682e30ee900960098171004a008c04f865d19d5027e03b85e10aee27a418c836101c217c423f85cd013e12dc25a8061033e050c4fa822481c301dc2f080e101de0c52089c5e1062a08cc39582e11f6503ce078811a81df0d84317855700c1004e32e801315f212fc08a407580ee01d4178832b030606b40b440138032004c0b8811301e60404743807505e20cac0d689c101dd03ce2f6801901de1f7c03b85e10ade03ca089c01900ee05c471685e10bda15bc07787df01e71b3c0c6831481df004c03881710cba03bc0238077006a03cc70d8cbd133200447198617030a05dc3e7816b02c617340cf85e106c2044a0c2c185022d03ce07980130cba061408ac171022d03ce009807102e21974077804700ee00d40bb816b030e11640e280f3022a040473a41c582e206860808cd0830f05c45cd40f38022058c03b85cd033e17841b0821b03c60c5440e80f2830b01dc03a82f105ea06b40c2416b851e160c58f847f02d6061c2384113862a078c40e40ef8cba011c0b88e0f0206033408085ed1cd102a60548edc8027008c0b8801301de067432f811281df197c0b8865d19e9004e0778171016a0cac0098171014103be03c80b506420cac18c82a104c60e5c077419d816a0c84195827d15d9050603b89b7028106661288d3a82e300640b8409380220e5c0a1809282e303ec05bc32d055e0ab417e80bb159607bc05b82ea82db197c74c414d8cbe365209fc1011605045e08b8103041d045e3268dde822b1a644bf40cd808e3bd203fc0471c1d00fe01f807e8153040c08a4075891a01d42bf8fc8807f011c01f80a90b9e16c2054c03f0087040c054403f8c2e033401f85cf143900fe30f8621019a01fc0218003007e045c1fb8203045a00fc30f807f0086000c06685cf0c8e04c6354856c822f3c143548f06807f010c03f861f0c42033401f8131022e000c300814d02da2e8409f416d9e0e198477c413f912e20e410183f70d3e0ed431c8f1309ba1bcc3f8813e829b080c00182c907c617fc1fb851310ae3be4039856713c504c6021807f00ee144c1f1862100fe033402180030342047e32e8f06822f000c08b8f071a8601a4289865d07c5045e10180030c020fdc16481171aae19840d08d4c822f06841fb820300d2263c28984dd108a20e444b842f0c7204fc78986f30fe1) (ReplayFast.packedGroup 6 0x1bc017801d007233942e7831b061500e60378234805f00bc0058085007202a2017c085015200bc01cc08b0d4a0324014402f810a02a40378235005e33a400e897d008100be04280a900de08d430b87cf005200bc66980b7007100be30b87cf00520214054806f046a02d41508343003a0104017811f00a20544184844f19822cdc0954039810a02a4150824b003a01040e080910562173c3e680390f5a04aa05bc6a501172a0c0954085803a010407c802901ee1a9405b812a803b02142af80c500ee007407084bd025627a410d83110f4a00a2042c0770892031400e808b18b211c40bb85e90109027e03b8235013d02160278127010a06f200ec133018a01dc00b801d046a019c09b84f1023a04841a5813f048a1e740778115052d04fe09b80c50d0203ba09bc12d018904ce062801d028a04b603b8177093e173204dc04f0bc2100446e401d81360314070801d04c1031609680e1018904b607089e9065620ba095c5cf07cd022e00f85ef1f8213ec2f6857712c6155c2a3808b088d047e1cb81f0822b17a40c64113803205fa088c0191d5900ae0158034821f008c01a404d80ce0132084c10f009e3a5a05ec451017903b605484fb1f82135c284838c819f3d647d240c59bf2040457c8e5280db217454480ec80cf019c0c1832b02de01b44e085c916360a8c06781ac8133209c057406d830624a4195816f138217242c485a10b46201419982c304ae0792033c067030627ec1d58099018a01b2059c4e30d4e02ca062cb6f0e7e0cac15e831d0189004e00984de820f004c0c040f980260f32051c013014503de00989b881eb004c4da40f3802606c2075c01313b903a60098aa281cb004c27040c38026030a071c0131731037e009813681bb004c4f140d38026107a066c0131ea902f600987a68177004c55b40b380261d1a057c01307c502ae0098662814b004c21640a180262222048c0130fb5021e009867480cb004c33d405f80261d3a02cc0130e9900a607280f6801f004c11e400b80260b92004c00f001a002c014800914f1012600988d28053002400585cf0092016402f802901d6021c2e98037031e0ab2014c3a90c0a00a4032810107560e9c53d40658752181401481010026018c1d583a9020a359c70e84790dae053a02fc059055e2fc415580090016003c19081bb01ea095c0528245021228ea02cc2bd072e01241d486050b9e00a41d58009074e002c00782ab055a0b4c170830105fe019402c805f006a018c1f8817d01e609141328091014225ec4ca84c90129028648489050386241a04ac0130845024600983a700c60eac1d48101022e359c1c38e131c3a15ac059406580ca0c0417f814880cb0d9c007849b03760d0c0324049875218142e78029009204fa043c00900160dbc1b880d280c30dbc0c840498c06181410880fa808b004c2ff400580260f7a000c3ab012a000432780ba800301143578095000a000400c804913ae0184156873f062200e46c080ab0f49011604a89d7012a001402280018002084c050404580261abc04a862b0152018400c82ad055600d418882d3008a1a943b180af085a22241ef859d11323efc79a81fd03861d3c0f480cb0cee0d8c251852d02e901160248208800b004c04a8049019a02f42ff8045000a22d44b28da6800b01142158095000a037400c80870072033405d8b370ad611343d28091062201841564087812a001406e80a9019a02ec39f804700c10116009804501be033405d8049017a03e2022c013008a033405d8095000a006401a8049017a00c43158db91a1228a445a842d0f7e368444c806b8026021a022c0950032012406680bd075601ac4e488b5008a3682035c0df00d6033405d85e10abe1e443d240df812a001400c8049019a02f41d58dbb116a27241a3809e81bb082c0004005800a03740544005812a001400040dd8026012406680bd0176006401a8095018610b44448f5110a63efc06e8ca5116a164465140dd8092023465540cd8956025606680a9008e0252066c09500020374010861303ba0b0406680a10a9e1e2c10640cd8026000404a80210c2607742fb84dd0562037405d804901c6073204ac0cd015200040af80cd0152025400040dd8002025453240cd809e03743168019006a013c6d682030199037600c803501ba368c10180cd149a037600c80350e0e35a42e788b6819b006401a871f059e1cfa05dc0cd017600040238d9a819b1d2c6df854b0177145c6d28d6b017601242e782228177004c2ff903710ae04042c88d7d0bda36da030c2b10152006401a8049075602bc6d3806110763eb47bc80c10396094406640618152006401a8049009e36cc38382b101ba142421284d709ba075405e8d6f0222142c28a80df07ae0fc41f980bb00c207f4126813515dd02ee00980491ade0ac40ea86a317862efc0278db3049e1db40e59047108e1fdc3f987f508ae03a46dd87e10fca21fc2e289e906c2088433b86cb119e069c15382910255018600c80350562013c0248d6f017607543518db30c9632ac5e18bbf022a18f443f835505b2233c4e781b303f601840839047089e11640748dbb1a1a11042e284b1063e03d408981ba820f006401a824b04a23434034810710021fec81b87d7076e19cc36541158026006401a8bc3177e1dac22b89cb0cce0edc5758d0d0496)) (q (ReplayFast.packedGroup 6 0xfac01980f3078500ce000800700060224018c2cb0e7d00b60188001005a3be2018c0011a8600940188001000e04440018f071a86009404486a91e0a00cc06e884f1ef23d4444c8001022231140ae82031e0100ce00080070222000c2e7856680630004228842b000e04440018f07003201740508f7500ea1ef42af816f02e6237a012c00107d9007e00380250046000403780d1003e00c407e8383009500c6000801f006208ac000806f033a0e0c69f845500020064037838301a23bd405a832b116601d200fc0010062034400c801f1e0a33c4783819d0d52350c02e8040803f000401880d1003200cc66d8ec51d8e067400f86a91a6202f476040338002034400c80330096067410f845109160cdc00fc001007e0a8405a827d068608bc00f849713e9012e00083168067034400c80328083291c03a40338002011481b80a10fc21ef4058804119fa012c0198c9a8097019c3d6807480830004058819d148e01d402087ad1aad0106022903701421f843de80338d3e01aa018c00101a201bc00c8cf305263adc0ce83831a9a3bac05087bd148e0b4403a817d08d6116446f8153122100960118a47004900be0008451022e00bc59a8158805f0004080811711d209443b1806480570064015402d95f209c200bcaf907d500560ba88c9017d002e15b84e910d22052000c0c9000e011c000802f002e382a000c0c9002a0004037802f005a005c0058007075604341688cba802b00b41a98014805f0054003800b005a005c1d5802f0062030c07b800100de0b4407340318d4a00bc00380170016000c03f402f802a001c01680170016000c1d580310d4a00bc1a98001018201bc1688cbc806300bc022402d805a005c003800b0006013c70d8e150406032470b86a501c500b601688b5002a001c00c842b006201d400b800b0006013c70c8e1b1c061aa43d64031802e001c005800303be013c39f871f05620bf470c8e1b05d61aa4030809902f500be42b90370b220052016c619002e001c0058003009e0eac0d288b1039e005c00a804f008a40dc42b85911c0500a639f871f05620b4c0e582410129007e30b83a30d1d005e00a842b0051002e00c803504fa02d415085cf002e001c00c80351506013c0058015075634b400f8fcd039203940238e9c803f013c00c800b002a10ac2e78075006a2a0c75a856b00de09f45ab82a10c0200b434884731f1a1a940c58eb08017005400c842b0b9e01d401a806f04fa2d5c1508a83003e00bc0058601005a1a44239810103ea034a005c01f000e006401c803500de0eac168802f002a10ac2e780751f9a27240058ea519aa3a9c0838ea28017006401a8a83002a00c4005808319b900c604081b91a6a3b441fc81d0805f006401a806f031500b614f8262803f006401a80b504fa173c1508017846228dc00b8115057a08641558301023603c406c8b2303b1005600c8015021e00544f483191402293c03b85cf005a00bc020807b013e02ac00f83bf011a33340808cba805f005402080150b9e00b403b8a01013e007c0d08cbc805b00540cf802d002a28042e7809c805b005403b8ac10aae026a00ac02f000e00640ef804f075600b401a80151506049415088b51d7e3aec1258e9f0d4a032c005845919b20674697402d805200b40188007000600cc01c8eed0d4a004a019c02d1c0a22d470f402d806600bc02580f5009a01441f983f501560efc0188063196a2f740038be1075a00b43b1801900ce01d403480e303fe07f40ef86d70f461b3c711880d057a051c18884dd0f4a017c0ea85630ac21df415940638032013402880670281014600c81431a290136025800d0061012e00380310006006435281431c4900ce0188007000600bc06186a51c4a00cc01cc047000d00c62e780c9003201d40808e20805f00c4027800700323aac0018eff008e03247738efb0d4a00bc033800d1a8100be0278031003200ba018ca0100ee17844f4831900622e8c03d40318062173c03b8a01009e067c01c8193003e010404f8214808327a419083190b9e14dc0968115037500e602783951ce100c600c804f011d007e00f8006805f0cec03a402d833a00b40ce80070032018c027806700ea04046b78e1b06a63892016c00700c6383c033802c805300640a1402199a21ab4664401f814a0ee4002401d863227a200dc0c3000d00360528f7904a2116407581cb0d8202ea004c0690011001e00d80070019006e07d800d801a040c57e800d8232013c006801b009a34ea00dc01b051a007402080790036003402784bf0212066422a8fc11676173c2af8c67015a1bbc7bb401b803a0104027800d1da612fc00d8d3b1bea04047278c510e7e0424158839c80370034027804c801b003401785cf153d00360148031003a0104076801f00361364212800d090a125c221400d89b213cc13e82a1009602d41a1806f0d9a0eac01c8785070a003406b80210fd100e61a88758803722d413e82a1016a157c3ab8579144e142402884730d2a00e400d860115ba025c0534051819e0f6a00dc27d054202d4037869300720a7c00d806c803f0074020802901da02d4018801f09f63f043f684d702ca056a01cc693035e059c06c4029803a010401c80ed007202a4017801d008203e401480510256028c2828ed680a300e4054801d008203e40eb80288073) (q (ReplayFast.packedGroup 5 0x4047148001004604046b38be917ca01c400b83f307ea006401a80a511320114085800d0ec6345c36b8e2b003a157c2b085630d76065c2ee8473089a1ebc00a8086803b1d8c0508fbf014a1f5c0228fad05ce016422683af08de1b0c23983c48023000400280070032008c01a801b00ee0344008801d0206376c27180b3089a11bc11c81970bd217ac09c85e50b7e048a00ec0010032008c01a80710036003c741801d001a348a00ec0011bae35e474180af0f5201147d68017003a001c06887710ec61b5c29981ed1d0a09940f08519163602e47e88a10801f000400380d10b9e045a002c001000e034400780250d5a001467a8af9020a0082002c00f000e034401280010d5a001464e810500ce0082012c001001e001c068818900620004007800701a20a54010400f8002003c1cf80010032003c66d832b00ce2eec64d800d19f1006e0528f790052001a007c00b02062be43cb400b8002006401f8268800b03cc22880248007001400380d100060064007803504d6002c19582f104ca02bc3d481e905a60aa415e80368017002c00381f30005003e0008005000e034400185cf067e006a002c00b0006001400b80190c4a09a2005c0050059000e002801700e2000400580070006001400b8019001e030c02d8101050a068a007c0070016030400780070016080481b88570056000400580070006113c2eb8f2101fe0a14740402b800240dc3dc8f0f07fe066c4b3803d09ba353409d82cb00a5003e0028715002d002e002802b002d0016000801907f200cc023804900660fe40038201000a18c4007867d107621142cb87b51ef21ea401e8a75038e079c2a182ef0d720cd40054005800e0124019803b0fe229d4158800514ba274a002c3f9009a0ecc2cb80050fe229d40258201026a079c40087b90251012e35c8201027a00f43dc87b5100220ec21d81e707b20d7417686f50a7216e4025403b87f2001c0198049009a0ecc1008f3b0f6e3cd41ec803d0076079c29c85b9025e013c0db8b810ab1013e0008be8809b08041fc8831107240dc79d87b71e6a1fe402283d9007a079c53a81c70d7214e42dc812f05de1bd419a851b0ffa0ada024c03307f2001c0248267040203a428682b9106216e43db8f35007a10ec0f3853d025e0bbc1ae86f50097146c16e87b310e10126000803307f20064023c10f006a3adc13e803f0542092c22780df018e19f2019c3f9006603a401983f9099a4192019c4c707f2130c024402d80e2005a012c4cf098e033200bc007008e000400b802500ce09c200bc0250032005c082806700e90096012802d171e0fac57c83eb003200cc52380348067) (ReplayFast.packedGroup 4 0x200e400180428003173c01c8003000216c2001c003001a001400080070032173c0898035020a004c6f44005801a0014007800b002e000400c800900ae3872004c0110002009c004800701a200640ef899b00de01cc0498075002a011408088571c5a056468b4015800206a4165825e8023009c00480010c4a0e9c00380d100323f342e7844f00ea24bc40080450202016c68b8a850dfa00ba007c005001a006400880d5148e003a008c001000a0034007801100263872008c005001a003c1e8801f002200040ce806f000e03441d680190026345c228801502fa01d42b582d108d6244200ac00108a2001c068801b00b6122c0da40138032040402040118002001c0688a47022d003e000800701a2173c08b800f001600642e780750022000409840118002003c00580070032173c03a80d100fa000400580190b9e01d41818001001600642e78075002208dc42881011e76287c1f883f71c4e0ca41148160802300042e0400f800e006400d800f020a004c02a400f808a215c00d800701a2006403a81010002045c6b382371c3900360038019004600d4038801700ee26640068af902f2219c0008a1c801b0004007800d0d5a036a006c001001e01dc0038019004600d40388017133201141cd8011020a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32858 : (runProg 6 (evenMask 217) (s32858,get4 s32858 0) p32858).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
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
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [63] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 60] [15] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 60] [63] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6263 := (m.poolC false [10, 36] [63] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6337 := (m.poolC false [12, 57] [15] 0 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6339 := (m.poolC false [12, 57] [63] 0 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6631 := (m.poolC false [40, 51] [63] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h54 h74 h75 h85 h89 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u119 (R u113 (R u85 Z2720 85) 113) 119)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s32858 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3505,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z992,Z5280,Z992,Z992⟩,⟨Z1843,Z6310,Z1843,Z1843⟩,⟨(R u113 Z2506 113),(R Z7331 u75 75),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z267,Z3763,Z267,Z267⟩,⟨(R u119 Z1193 119),Z5505,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u119 Z2009 119),Z6632,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u119 Z2822 119),Z7468,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z4240,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨(R u96 Z1445 96),Z5791,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u74 Z2178 74),Z6882,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3031,Z7776,Z3031,Z3031⟩⟩,⟨⟨(R Z697 u10 10),Z5028,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1633 32),Z6064,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2338,Z7081,Z2338,Z2338⟩,(R Z3235 u55 55)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3614,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1028,Z5312,Z1028,Z1028⟩,⟨Z1866,Z6342,Z1866,Z1866⟩,⟨(R u119 (R u113 Z2613 113) 119),(R Z7374 u75 75),(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩⟩,⟨⟨Z292,Z3816,Z292,Z292⟩,⟨(R u96 Z1244 96),Z5658,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2041 48),Z6734,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2892 u118 118),Z7524,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z4757,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u89 (R u85 Z1503 85) 89),Z5834,(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨Z2218,Z6938,Z2218,Z2218⟩,⟨Z3075,Z7822,Z3075,Z3075⟩⟩,⟨⟨Z747,Z5137,Z747,Z747⟩,⟨(R u96 Z1657 96),Z6120,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2375 112),Z7129,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3318⟩⟩,⟨⟨⟨Z173,Z3647,Z173,Z173⟩,⟨(R u85 (R Z1089 u81 81) 85),Z5376,(R u85 (R Z1089 u81 81) 85),(R u85 (R Z1089 u81 81) 85)⟩,⟨Z1912,Z6414,Z1912,Z1912⟩,⟨Z2667,Z7403,Z2667,Z2667⟩⟩,⟨⟨Z329,Z3855,Z329,Z329⟩,⟨(R u89 Z1338 89),Z5707,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2086,Z6780,Z2086,Z2086⟩,⟨Z2965,Z7546,Z2965,Z2965⟩⟩,⟨⟨(R Z591 u10 10),Z4843,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1546 96),Z5868,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2254 48),Z7001,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3112⟩,⟨⟨Z883,Z5184,Z883,Z883⟩,⟨Z1755,Z6166,Z1755,Z1755⟩,⟨(R u48 Z2411 48),Z7156,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3384⟩⟩,⟨⟨⟨Z192,Z3703,Z192,Z192⟩,⟨Z1138,Z5409,Z1138,Z1138⟩,⟨Z1957,Z6574,Z1957,Z1957⟩,⟨(R u49 Z2698 49),Z7446,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z366,Z3876,Z366,Z366⟩,⟨(R u89 Z1390 89),Z5747,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2141,Z6804,Z2141,Z2141⟩,⟨(R Z2995 u121 121),Z7630,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z647,Z4912,Z647,Z647⟩,⟨(R u32 Z1580 32),Z5996,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2305,(R Z7058 u75 75),Z2305,Z2305⟩,Z3158⟩,⟨⟨Z941,Z5249,Z941,Z941⟩,⟨Z1799,(R Z6263 u75 75),Z1799,Z1799⟩,⟨(R u112 Z2473 112),(R Z7307 u75 75),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3515,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1014,Z5287,Z1014,Z1014⟩,⟨Z1847,Z6318,Z1847,Z1847⟩,⟨(R u113 Z2550 113),(R Z7356 u75 75),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z3769,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1215 32),Z5531,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u119 Z2015 119),Z6648,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u119 Z2832 119),Z7476,(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨(R u74 Z497 74),Z4452,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1452 96),Z5810,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2189,Z6893,Z2189,Z2189⟩,⟨Z3044,Z7785,Z3044,Z3044⟩⟩,⟨⟨(R u74 Z715 74),Z5062,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1645 96),Z6092,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2342,Z7089,Z2342,Z2342⟩,(R u119 Z3254 119)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3618,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1034,Z5357,Z1034,Z1034⟩,⟨Z1870,Z6350,Z1870,Z1870⟩,⟨(R u113 Z2617 113),(R Z7380 u75 75),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z296,Z3829,Z296,Z296⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5671,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u48 Z2050 48),Z6745,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u49 Z2904 49),Z7530,(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨(R u9 Z516 9),Z4769,(R u9 Z516 9),(R u9 Z516 9)⟩,⟨(R u85 Z1507 85),Z5852,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2229,Z6944,Z2229,Z2229⟩,⟨Z3087,Z7841,Z3087,Z3087⟩⟩,⟨⟨(R Z773 u75 75),Z5143,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6135,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2385 112),Z7137,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3328⟩⟩,⟨⟨⟨Z177,Z3656,Z177,Z177⟩,⟨(R (R u85 (R Z1094 u81 81) 85) u117 117),Z5385,(R (R u85 (R Z1094 u81 81) 85) u117 117),(R (R u85 (R Z1094 u81 81) 85) u117 117)⟩,⟨(R Z1922 u117 117),Z6426,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2671,Z7409,Z2671,Z2671⟩⟩,⟨⟨Z333,Z3860,Z333,Z333⟩,⟨(R u89 Z1342 89),Z5717,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2095,Z6786,Z2095,Z2095⟩,⟨(R Z2971 u50 50),Z7554,(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨Z618,Z4854,Z618,Z618⟩,⟨(R u96 Z1556 96),Z5872,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2261 48),Z7007,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3121⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5192,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1760,(R Z6236 u75 75),Z1760,Z1760⟩,⟨(R u112 Z2431 112),Z7171,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3394⟩⟩,⟨⟨⟨(R u85 (R u65 Z226 65) 85),Z3713,(R u85 (R u65 Z226 65) 85),(R u85 (R u65 Z226 65) 85)⟩,⟨(R u85 Z1175 85),Z5414,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1972,Z6590,Z1972,Z1972⟩,⟨(R u54 Z2743 54),Z7452,(R u54 Z2743 54),(R u54 Z2743 54)⟩⟩,⟨⟨Z379,Z3884,Z379,Z379⟩,⟨(R u89 Z1401 89),Z5751,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R Z2159 u10 10),Z6812,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2999,Z7734,Z2999,Z2999⟩⟩,⟨⟨(R Z665 u73 73),Z4928,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1600 96),Z6006,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2314,(R Z7062 u75 75),Z2314,Z2314⟩,(R u54 Z3167 54)⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5256,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1813,(R Z6267 u75 75),Z1813,Z1813⟩,⟨(R u112 Z2477 112),(R Z7313 u75 75),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3564,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1018,Z5301,Z1018,Z1018⟩,⟨Z1852,Z6323,Z1852,Z1852⟩,⟨(R u113 Z2557 113),(R Z7362 u75 75),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z282,Z3793,Z282,Z282⟩,⟨(R u32 Z1221 32),Z5576,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u119 Z2020 119),Z6672,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u119 (R Z2836 u117 117) 119),Z7487,(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨(R u74 Z501 74),Z4604,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1466,Z5815,Z1466,Z1466⟩,⟨Z2204,(R Z6922 u75 75),Z2204,Z2204⟩,⟨(R Z3048 u121 121),Z7800,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z736,Z5071,Z736,Z736⟩,⟨(R u96 Z1649 96),(R Z6108 u75 75),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2346,Z7097,Z2346,Z2346⟩,(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨⟨Z141,Z3633,Z141,Z141⟩,⟨Z1038,Z5363,Z1038,Z1038⟩,⟨(R Z1892 u33 33),Z6372,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z2647,(R Z7386 u75 75),Z2647,Z2647⟩⟩,⟨⟨Z300,Z3842,Z300,Z300⟩,⟨Z1307,Z5694,Z1307,Z1307⟩,⟨(R u112 Z2065 112),(R Z6769 u75 75),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2947,Z7536,Z2947,Z2947⟩⟩,⟨⟨(R u9 Z524 9),Z4780,(R u9 Z524 9),(R u9 Z524 9)⟩,⟨(R u85 Z1512 85),Z5859,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R Z2238 u75 75),Z6952,(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3103⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5147,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6142,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2389 112),Z7143,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3337⟩⟩,⟨⟨⟨Z184,Z3663,Z184,Z184⟩,⟨(R u54 Z1114 54),Z5393,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z1931,Z6448,Z1931,Z1931⟩,⟨Z2675,Z7415,Z2675,Z2675⟩⟩,⟨⟨Z345,Z3864,Z345,Z345⟩,⟨(R u74 Z1353 74),Z5726,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R Z2104 u33 33),Z6792,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2986,Z7566,Z2986,Z2986⟩⟩,⟨⟨(R u9 Z624 9),Z4871,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1560 96),Z5956,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2275 112),Z7016,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3130⟩,⟨⟨Z922,Z5205,Z922,Z922⟩,⟨Z1765,(R Z6242 u75 75),Z1765,Z1765⟩,⟨(R u112 Z2435 112),(R Z7297 u75 75),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3724,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u119 Z1184 119),Z5453,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R Z1976 u118 118),Z6600,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u54 Z2750 54),Z7458,(R u54 Z2750 54),(R u54 Z2750 54)⟩⟩,⟨⟨Z386,Z4016,Z386,Z386⟩,⟨(R u32 Z1420 32),Z5775,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u74 Z2166 74),Z6849,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3006,Z7751,Z3006,Z3006⟩⟩,⟨⟨(R Z670 u73 73),Z4946,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1604 96),Z6032,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2327,Z7068,Z2327,Z2327⟩,(R Z3205 u118 118)⟩,⟨⟨Z979,Z5262,Z979,Z979⟩,⟨Z1818,(R Z6284 u75 75),Z1818,Z1818⟩,⟨(R u112 Z2481 112),(R Z7319 u75 75),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3579,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,Z5306,Z1023,Z1023⟩,⟨Z1860,Z6337,Z1860,Z1860⟩,⟨(R u113 Z2603 113),(R Z7368 u75 75),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z288,Z3810,Z288,Z288⟩,⟨(R u96 Z1236 96),Z5603,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2025,Z6716,Z2025,Z2025⟩,⟨(R Z2865 u55 55),Z7493,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨(R u74 Z505 74),Z4734,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u89 (R u85 Z1497 85) 89),Z5827,(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨Z2209,(R Z6926 u75 75),Z2209,Z2209⟩,⟨Z3054,Z7807,Z3054,Z3054⟩⟩,⟨⟨Z740,Z5103,Z740,Z740⟩,⟨(R u96 Z1653 96),Z6116,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2360 48),Z7101,(R u48 Z2360 48),(R u48 Z2360 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨⟨Z161,Z3641,Z161,Z161⟩,⟨(R u85 Z1070 85),Z5370,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R Z1897 u5 5) u33 33),Z6396,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7397 u75 75),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z320,Z3849,Z320,Z320⟩,⟨(R Z1333 u10 10),Z5702,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u112 Z2073 112),(R Z6773 u75 75),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2956,Z7540,Z2956,Z2956⟩⟩,⟨⟨(R Z537 u3 3),Z4797,(R Z537 u3 3),(R Z537 u3 3)⟩,⟨(R u32 Z1532 32),Z5864,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2243 48),Z6961,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3107⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5164,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1749,Z6160,Z1749,Z1749⟩,⟨(R u48 Z2406 48),Z7150,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3357⟩⟩,⟨⟨⟨Z188,Z3670,Z188,Z188⟩,⟨(R u85 Z1126 85),Z5404,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u54 Z1943 54),Z6560,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z2679,Z7421,Z2679,Z2679⟩⟩,⟨⟨Z350,Z3870,Z350,Z350⟩,⟨Z1377,Z5743,Z1377,Z1377⟩,⟨(R (R Z2134 u73 73) u121 121),Z6798,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z2990,Z7605,Z2990,Z2990⟩⟩,⟨⟨(R u9 Z631 9),Z4900,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u32 Z1574 32),Z5970,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2285 112),Z7036,(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R (R Z3152 u117 117) u121 121)⟩,⟨⟨(R Z932 u81 81),Z5230,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6258 u75 75),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2462 48),(R Z7301 u75 75),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3436⟩⟩,⟨⟨⟨Z247,Z3759,Z247,Z247⟩,⟨(R u85 Z1188 85),Z5476,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1990,Z6624,Z1990,Z1990⟩,⟨(R u54 (R Z2757 u50 50) 54),Z7462,(R u54 (R Z2757 u50 50) 54),(R u54 (R Z2757 u50 50) 54)⟩⟩,⟨⟨Z401,Z4212,Z401,Z401⟩,⟨(R u32 Z1431 32),Z5784,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2170,Z6866,Z2170,Z2170⟩,⟨(R Z3020 u51 51),Z7769,(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨(R Z692 u10 10),Z5003,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1608 96),Z6044,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2333,Z7075,Z2333,Z2333⟩,Z3211⟩,⟨⟨(R Z988 u81 81),Z5266,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1822,Z6296,Z1822,Z1822⟩,⟨(R u112 Z2485 112),(R Z7325 u75 75),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3506,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z993,Z5282,Z993,Z993⟩,⟨Z1844,Z6311,Z1844,Z1844⟩,⟨(R u113 Z2509 113),(R Z7353 u75 75),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R Z268 u2 2) u5 5),Z3764,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u32 Z1203 32),Z5508,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2010,Z6644,Z2010,Z2010⟩,⟨(R u119 Z2823 119),Z7471,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z4248,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨(R u96 Z1446 96),Z5801,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u74 Z2180 74),Z6883,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3032,Z7779,Z3032,Z3032⟩⟩,⟨⟨(R u74 Z702 74),Z5053,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u32 Z1636 32),Z6068,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2339,Z7086,Z2339,Z2339⟩,(R u119 Z3248 119)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3615,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1029,Z5316,Z1029,Z1029⟩,⟨Z1867,Z6344,Z1867,Z1867⟩,⟨(R u119 (R u113 Z2614 113) 119),(R Z7375 u75 75),(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩⟩,⟨⟨Z293,Z3817,Z293,Z293⟩,⟨(R u96 Z1245 96),Z5662,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2044 48),Z6738,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u49 Z2895 49),Z7525,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z4759,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u89 Z1504 89),Z5837,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2223,Z6939,Z2223,Z2223⟩,⟨Z3077,Z7830,Z3077,Z3077⟩⟩,⟨⟨Z748,Z5139,Z748,Z748⟩,⟨(R u96 Z1658 96),Z6132,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2376 112),Z7131,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3320⟩⟩,⟨⟨⟨Z174,Z3649,Z174,Z174⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5377,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R Z1918 u117 117),Z6416,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨Z2668,Z7404,Z2668,Z2668⟩⟩,⟨⟨Z330,Z3856,Z330,Z330⟩,⟨(R u89 (R u74 Z1339 74) 89),Z5712,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨(R u9 Z2087 9),Z6783,(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨(R Z2967 u50 50),Z7549,(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨(R u74 Z605 74),Z4846,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1547 96),Z5869,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2255 48),Z7002,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3115⟩,⟨⟨Z894,Z5185,Z894,Z894⟩,⟨Z1756,Z6167,Z1756,Z1756⟩,⟨(R u112 Z2428 112),Z7157,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3388⟩⟩,⟨⟨⟨Z193,Z3704,Z193,Z193⟩,⟨(R Z1147 u118 118),Z5410,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1959,Z6576,Z1959,Z1959⟩,⟨(R u54 Z2736 54),Z7447,(R u54 Z2736 54),(R u54 Z2736 54)⟩⟩,⟨⟨Z372,Z3878,Z372,Z372⟩,⟨Z1395,Z5748,Z1395,Z1395⟩,⟨Z2144,Z6805,Z2144,Z2144⟩,⟨(R Z2996 u121 121),Z7631,(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z652,Z4916,Z652,Z652⟩,⟨(R u32 Z1581 32),Z6000,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2311,(R Z7059 u75 75),Z2311,Z2311⟩,(R u54 Z3163 54)⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5252,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1800,(R Z6264 u75 75),Z1800,Z1800⟩,⟨(R u112 Z2474 112),(R Z7310 u75 75),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3536,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1015,Z5288,Z1015,Z1015⟩,⟨Z1848,Z6320,Z1848,Z1848⟩,⟨(R u113 Z2551 113),(R Z7359 u75 75),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z276,Z3771,Z276,Z276⟩,⟨(R u32 Z1216 32),Z5537,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2016,Z6652,Z2016,Z2016⟩,⟨(R u119 Z2833 119),Z7477,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R u74 Z498 74),Z4512,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1456 96),Z5812,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2198,Z6895,Z2198,Z2198⟩,⟨Z3045,Z7795,Z3045,Z3045⟩⟩,⟨⟨(R u74 Z716 74),Z5064,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u96 Z1646 96),Z6096,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2343,Z7092,Z2343,Z2343⟩,(R u119 Z3255 119)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3619,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1035,Z5359,Z1035,Z1035⟩,⟨Z1871,Z6352,Z1871,Z1871⟩,⟨Z2628,(R Z7381 u75 75),Z2628,Z2628⟩⟩,⟨⟨Z297,Z3830,Z297,Z297⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5674,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2058 112),Z6747,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u49 Z2907 49),Z7531,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z518,Z4773,Z518,Z518⟩,⟨(R u89 (R u85 Z1509 85) 89),Z5854,(R u89 (R u85 Z1509 85) 89),(R u89 (R u85 Z1509 85) 89)⟩,⟨Z2232,Z6945,Z2232,Z2232⟩,⟨Z3088,Z7852,Z3088,Z3088⟩⟩,⟨⟨Z774,Z5144,Z774,Z774⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6136,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2386 112),Z7138,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3331⟩⟩,⟨⟨⟨Z179,Z3658,Z179,Z179⟩,⟨Z1095,Z5388,Z1095,Z1095⟩,⟨(R Z1923 u117 117),Z6428,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2672,Z7410,Z2672,Z2672⟩⟩,⟨⟨Z336,Z3861,Z336,Z336⟩,⟨(R u89 (R u74 Z1343 74) 89),Z5720,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨(R u9 Z2096 9),Z6787,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨(R Z2972 u50 50),Z7555,(R Z2972 u50 50),(R Z2972 u50 50)⟩⟩,⟨⟨(R u9 Z619 9),Z4865,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1557 96),Z5895,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2269 112),Z7008,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3124⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5196,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1761,(R Z6238 u75 75),Z1761,Z1761⟩,⟨(R u112 Z2432 112),Z7172,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3716,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u85 Z1177 85),Z5416,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R Z1973 u118 118),Z6592,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u54 Z2744 54),Z7453,(R u54 Z2744 54),(R u54 Z2744 54)⟩⟩,⟨⟨Z380,Z3885,Z380,Z380⟩,⟨(R Z1411 u75 75),Z5760,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R Z2162 u10 10),Z6817,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3002,Z7741,Z3002,Z3002⟩⟩,⟨⟨(R Z666 u73 73),Z4932,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1601 96),Z6008,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2315,(R Z7065 u75 75),Z2315,Z2315⟩,(R u54 Z3175 54)⟩,⟨⟨Z967,Z5257,Z967,Z967⟩,⟨Z1814,(R Z6268 u75 75),Z1814,Z1814⟩,⟨(R u112 Z2478 112),(R Z7314 u75 75),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3566,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1019,Z5303,Z1019,Z1019⟩,⟨Z1853,Z6324,Z1853,Z1853⟩,⟨(R u113 Z2558 113),(R Z7363 u75 75),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z283,Z3794,Z283,Z283⟩,⟨(R u96 Z1229 96),Z5585,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2021,Z6704,Z2021,Z2021⟩,⟨(R u119 (R Z2837 u117 117) 119),Z7488,(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨(R u74 Z502 74),Z4620,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨Z1476,Z5816,Z1476,Z1476⟩,⟨Z2205,(R Z6923 u75 75),Z2205,Z2205⟩,⟨(R Z3049 u121 121),Z7801,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨Z737,Z5072,Z737,Z737⟩,⟨(R u96 Z1650 96),Z6110,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2347,Z7098,Z2347,Z2347⟩,(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨⟨Z158,Z3635,Z158,Z158⟩,⟨Z1039,Z5364,Z1039,Z1039⟩,⟨(R (R Z1893 u5 5) u33 33),Z6374,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2648,(R Z7387 u75 75),Z2648,Z2648⟩⟩,⟨⟨Z308,Z3845,Z308,Z308⟩,⟨Z1325,Z5695,Z1325,Z1325⟩,⟨(R u112 Z2067 112),(R Z6770 u75 75),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2949,Z7537,Z2949,Z2949⟩⟩,⟨⟨(R u9 Z525 9),Z4782,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨(R u32 Z1522 32),Z5861,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2239 u75 75),Z6956,(R Z2239 u75 75),(R Z2239 u75 75)⟩,Z3104⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5157,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6144,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2390 112),Z7144,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3339⟩⟩,⟨⟨⟨Z185,Z3665,Z185,Z185⟩,⟨(R u54 Z1115 54),Z5394,(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨(R u54 Z1932 54),Z6536,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨Z2676,Z7416,Z2676,Z2676⟩⟩,⟨⟨Z347,Z3866,Z347,Z347⟩,⟨Z1360,Z5727,Z1360,Z1360⟩,⟨Z2110,Z6793,Z2110,Z2110⟩,⟨Z2987,Z7588,Z2987,Z2987⟩⟩,⟨⟨(R u9 Z625 9),Z4874,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1561 96),Z5960,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2279 112),Z7019,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3131⟩,⟨⟨Z924,Z5213,Z924,Z924⟩,⟨Z1770,(R Z6243 u75 75),Z1770,Z1770⟩,⟨(R u112 Z2436 112),(R Z7298 u75 75),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3432⟩⟩,⟨⟨⟨(R u85 (R u65 Z237 65) 85),Z3733,(R u85 (R u65 Z237 65) 85),(R u85 (R u65 Z237 65) 85)⟩,⟨(R u85 Z1185 85),Z5455,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1977,Z6604,Z1977,Z1977⟩,⟨(R u54 Z2754 54),Z7459,(R u54 Z2754 54),(R u54 Z2754 54)⟩⟩,⟨⟨Z389,Z4124,Z389,Z389⟩,⟨(R u32 Z1425 32),Z5776,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2167,Z6856,Z2167,Z2167⟩,⟨Z3009,Z7752,Z3009,Z3009⟩⟩,⟨⟨Z671,Z4957,Z671,Z671⟩,⟨(R u96 Z1605 96),(R Z6038 u75 75),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2328,Z7069,Z2328,Z2328⟩,(R Z3206 u118 118)⟩,⟨⟨(R Z984 u81 81),Z5263,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1819,(R Z6288 u75 75),Z1819,Z1819⟩,⟨(R u112 Z2482 112),(R Z7322 u75 75),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3589,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1024,Z5308,Z1024,Z1024⟩,⟨Z1863,Z6338,Z1863,Z1863⟩,⟨(R u113 Z2604 113),(R Z7369 u75 75),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z289,Z3811,Z289,Z289⟩,⟨(R u96 Z1238 96),Z5624,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2032 48),Z6724,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u119 Z2872 119),Z7494,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z4742,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u89 Z1498 89),Z5828,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2212,Z6932,Z2212,Z2212⟩,⟨Z3055,Z7815,Z3055,Z3055⟩⟩,⟨⟨Z741,Z5104,Z741,Z741⟩,⟨(R u96 Z1654 96),Z6117,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2361 48),Z7104,(R u48 Z2361 48),(R u48 Z2361 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3642,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u85 Z1071 85),Z5371,(R u85 Z1071 85),(R u85 Z1071 85)⟩,⟨Z1899,Z6398,Z1899,Z1899⟩,⟨Z2662,Z7398,Z2662,Z2662⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3850,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u89 Z1335 89),Z5704,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u112 Z2074 112),(R Z6776 u75 75),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2958,Z7543,Z2958,Z2958⟩⟩,⟨⟨Z565,Z4808,Z565,Z565⟩,⟨(R u32 Z1533 32),Z5865,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2248 48),Z6962,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3108⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5167,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1750,Z6162,Z1750,Z1750⟩,⟨(R u48 Z2408 48),Z7151,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3359⟩⟩,⟨⟨⟨Z189,Z3680,Z189,Z189⟩,⟨(R u85 Z1127 85),Z5405,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1951,Z6564,Z1951,Z1951⟩,⟨Z2680,Z7422,Z2680,Z2680⟩⟩,⟨⟨Z351,Z3871,Z351,Z351⟩,⟨Z1380,Z5744,Z1380,Z1380⟩,⟨(R (R Z2135 u73 73) u121 121),Z6799,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z2992,Z7610,Z2992,Z2992⟩⟩,⟨⟨Z634,Z4903,Z634,Z634⟩,⟨(R u32 Z1575 32),Z5980,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2286 112),(R Z7053 u75 75),(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R (R Z3153 u117 117) u121 121)⟩,⟨⟨(R Z933 u81 81),Z5231,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6260 u75 75),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2465 48),(R Z7304 u75 75),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3437⟩⟩,⟨⟨⟨Z261,Z3760,Z261,Z261⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5479,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨(R Z2001 u55 55),Z6628,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u54 (R Z2759 u50 50) 54),Z7465,(R u54 (R Z2759 u50 50) 54),(R u54 (R Z2759 u50 50) 54)⟩⟩,⟨⟨Z403,Z4220,Z403,Z403⟩,⟨(R u32 Z1432 32),Z5785,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u74 Z2171 74),Z6867,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R Z3021 u51 51),Z7773,(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨(R Z693 u10 10),Z5007,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u32 Z1627 32),Z6048,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2334,Z7076,Z2334,Z2334⟩,Z3223⟩,⟨⟨Z989,Z5267,Z989,Z989⟩,⟨Z1828,Z6298,Z1828,Z1828⟩,⟨(R u112 Z2487 112),(R Z7326 u75 75),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3510,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z999,Z5283,Z999,Z999⟩,⟨Z1845,Z6314,Z1845,Z1845⟩,⟨(R u113 Z2513 113),(R Z7354 u75 75),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),Z3765,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u32 Z1209 32),Z5526,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u119 Z2013 119),Z6645,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u119 Z2830 119),Z7472,(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z4296,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1450 96),Z5807,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u74 Z2182 74),Z6887,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3034,Z7780,Z3034,Z3034⟩⟩,⟨⟨(R u74 Z703 74),Z5056,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u32 Z1642 32),Z6072,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2340,Z7087,Z2340,Z2340⟩,(R u119 Z3251 119)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3616,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1030,Z5325,Z1030,Z1030⟩,⟨Z1868,Z6346,Z1868,Z1868⟩,⟨(R u113 Z2615 113),(R Z7376 u75 75),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z294,Z3823,Z294,Z294⟩,⟨(R u96 Z1247 96),Z5668,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2045 48),Z6740,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u49 Z2898 49),Z7528,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u9 Z513 9),Z4763,(R u9 Z513 9),(R u9 Z513 9)⟩,⟨(R u89 Z1505 89),Z5841,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2226,Z6940,Z2226,Z2226⟩,⟨Z3078,Z7831,Z3078,Z3078⟩⟩,⟨⟨(R Z771 u75 75),Z5140,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6133,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2377 112),Z7134,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3322⟩⟩,⟨⟨⟨Z175,Z3651,Z175,Z175⟩,⟨(R (R u85 (R Z1091 u81 81) 85) u117 117),Z5380,(R (R u85 (R Z1091 u81 81) 85) u117 117),(R (R u85 (R Z1091 u81 81) 85) u117 117)⟩,⟨Z1919,Z6420,Z1919,Z1919⟩,⟨Z2669,Z7405,Z2669,Z2669⟩⟩,⟨⟨Z331,Z3858,Z331,Z331⟩,⟨(R u89 Z1340 89),Z5713,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u9 Z2090 9),Z6784,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨(R Z2968 u50 50),Z7550,(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨(R u74 Z606 74),Z4848,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1548 96),Z5870,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2259 48),Z7003,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3117⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5186,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1757,Z6168,Z1757,Z1757⟩,⟨(R u112 Z2429 112),Z7162,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3708,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1148,Z5411,Z1148,Z1148⟩,⟨Z1963,Z6578,Z1963,Z1963⟩,⟨(R u54 Z2737 54),Z7450,(R u54 Z2737 54),(R u54 Z2737 54)⟩⟩,⟨⟨Z377,Z3880,Z377,Z377⟩,⟨(R u89 Z1397 89),Z5749,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2150,Z6808,Z2150,Z2150⟩,⟨(R Z2997 u121 121),Z7632,(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z654,Z4921,Z654,Z654⟩,⟨(R u32 Z1582 32),Z6002,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2312,(R Z7060 u75 75),Z2312,Z2312⟩,Z3165⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5253,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1809,(R Z6265 u75 75),Z1809,Z1809⟩,⟨(R u112 Z2475 112),(R Z7311 u75 75),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3540,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨Z1016,Z5290,Z1016,Z1016⟩,⟨Z1850,Z6321,Z1850,Z1850⟩,⟨(R u113 Z2552 113),(R Z7360 u75 75),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z277,Z3773,Z277,Z277⟩,⟨(R u32 Z1218 32),Z5558,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u119 Z2017 119),Z6664,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u119 (R Z2834 u117 117) 119),Z7478,(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨(R u74 Z499 74),Z4520,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u96 Z1457 96),Z5813,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2199,Z6900,Z2199,Z2199⟩,⟨(R Z3046 u121 121),Z7796,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨Z721,Z5065,Z721,Z721⟩,⟨(R u96 Z1647 96),Z6100,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2344,Z7093,Z2344,Z2344⟩,Z3260⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3620,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1036,Z5360,Z1036,Z1036⟩,⟨Z1873,Z6366,Z1873,Z1873⟩,⟨Z2645,(R Z7382 u75 75),Z2645,Z2645⟩⟩,⟨⟨Z298,Z3831,Z298,Z298⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5679,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2061 112),(R Z6764 u75 75),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u49 Z2910 49),Z7532,(R u49 Z2910 49),(R u49 Z2910 49)⟩⟩,⟨⟨Z519,Z4775,Z519,Z519⟩,⟨(R u89 (R u85 Z1510 85) 89),Z5856,(R u89 (R u85 Z1510 85) 89),(R u89 (R u85 Z1510 85) 89)⟩,⟨Z2236,Z6950,Z2236,Z2236⟩,Z3099⟩,⟨⟨(R Z775 u75 75),Z5145,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1712,Z6138,Z1712,Z1712⟩,⟨(R u112 Z2387 112),Z7139,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3333⟩⟩,⟨⟨⟨Z180,Z3660,Z180,Z180⟩,⟨(R u54 Z1108 54),Z5389,(R u54 Z1108 54),(R u54 Z1108 54)⟩,⟨Z1924,Z6440,Z1924,Z1924⟩,⟨Z2673,Z7413,Z2673,Z2673⟩⟩,⟨⟨Z342,Z3862,Z342,Z342⟩,⟨(R u74 Z1347 74),Z5723,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u9 Z2099 9),Z6790,(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨Z2984,Z7564,Z2984,Z2984⟩⟩,⟨⟨Z621,Z4868,Z621,Z621⟩,⟨(R u96 Z1558 96),Z5930,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2273 112),Z7009,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3126⟩,⟨⟨Z920,Z5198,Z920,Z920⟩,⟨Z1762,(R Z6240 u75 75),Z1762,Z1762⟩,⟨(R u112 Z2433 112),(R Z7293 u75 75),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3719,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u119 (R u85 Z1178 85) 119),Z5417,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R Z1974 u118 118),Z6596,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u54 Z2748 54),Z7454,(R u54 Z2748 54),(R u54 Z2748 54)⟩⟩,⟨⟨Z383,Z3886,Z383,Z383⟩,⟨(R u32 Z1414 32),Z5764,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2164,Z6841,Z2164,Z2164⟩,⟨Z3003,Z7747,Z3003,Z3003⟩⟩,⟨⟨(R Z667 u73 73),Z4935,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1602 96),Z6020,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2317,(R Z7066 u75 75),Z2317,Z2317⟩,(R u54 Z3176 54)⟩,⟨⟨Z968,Z5259,Z968,Z968⟩,⟨Z1815,(R Z6272 u75 75),Z1815,Z1815⟩,⟨(R u112 Z2479 112),(R Z7317 u75 75),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3569,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1021,Z5304,Z1021,Z1021⟩,⟨Z1854,Z6326,Z1854,Z1854⟩,⟨(R Z2574 u118 118),(R Z7364 u75 75),(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨Z285,Z3799,Z285,Z285⟩,⟨(R u96 Z1232 96),Z5586,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u119 Z2022 119),Z6708,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u119 (R Z2839 u117 117) 119),Z7491,(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨(R u74 Z503 74),Z4720,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨Z1482,Z5823,Z1482,Z1482⟩,⟨Z2207,(R Z6924 u75 75),Z2207,Z2207⟩,⟨(R Z3051 u121 121),Z7802,(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨Z738,Z5078,Z738,Z738⟩,⟨(R u96 Z1651 96),Z6112,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2352 48),Z7099,(R u48 Z2352 48),(R u48 Z2352 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨⟨Z159,Z3637,Z159,Z159⟩,⟨Z1040,Z5368,Z1040,Z1040⟩,⟨(R (R Z1894 u5 5) u33 33),Z6378,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7395 u75 75),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z309,Z3847,Z309,Z309⟩,⟨(R Z1329 u25 25),Z5696,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u112 Z2070 112),(R Z6771 u75 75),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2950,Z7538,Z2950,Z2950⟩⟩,⟨⟨(R u9 Z528 9),Z4793,(R u9 Z528 9),(R u9 Z528 9)⟩,⟨(R u32 Z1530 32),Z5862,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R Z2240 u75 75),Z6957,(R Z2240 u75 75),(R Z2240 u75 75)⟩,Z3105⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5160,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6148,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2402 48),Z7145,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3351⟩⟩,⟨⟨⟨Z186,Z3666,Z186,Z186⟩,⟨(R u85 Z1122 85),Z5401,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u54 Z1934 54),Z6542,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2677,Z7417,Z2677,Z2677⟩⟩,⟨⟨Z348,Z3868,Z348,Z348⟩,⟨Z1368,Z5733,Z1368,Z1368⟩,⟨(R Z2130 u121 121),Z6796,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z2988,Z7591,Z2988,Z2988⟩⟩,⟨⟨Z628,Z4875,Z628,Z628⟩,⟨Z1572,(R Z5966 u75 75),Z1572,Z1572⟩,⟨(R u112 Z2280 112),Z7020,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3141⟩,⟨⟨Z925,Z5224,Z925,Z925⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6244 u75 75),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2437 112),(R Z7299 u75 75),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3756,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u85 Z1186 85),Z5459,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1978,Z6608,Z1978,Z1978⟩,⟨(R u54 (R Z2755 u50 50) 54),Z7460,(R u54 (R Z2755 u50 50) 54),(R u54 (R Z2755 u50 50) 54)⟩⟩,⟨⟨Z391,Z4172,Z391,Z391⟩,⟨(R u32 Z1426 32),Z5779,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2168,Z6862,Z2168,Z2168⟩,⟨Z3015,Z7753,Z3015,Z3015⟩⟩,⟨⟨Z679,Z4993,Z679,Z679⟩,⟨(R u96 Z1606 96),(R Z6040 u75 75),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2329,Z7072,Z2329,Z2329⟩,(R Z3208 u118 118)⟩,⟨⟨(R Z985 u81 81),Z5264,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1820,(R Z6292 u75 75),Z1820,Z1820⟩,⟨(R u112 Z2483 112),(R Z7323 u75 75),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3595,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1025,Z5309,Z1025,Z1025⟩,⟨Z1864,Z6339,Z1864,Z1864⟩,⟨(R u113 Z2605 113),(R Z7370 u75 75),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z290,Z3813,Z290,Z290⟩,⟨(R u96 Z1241 96),Z5649,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2038 48),Z6730,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u119 Z2873 119),Z7522,(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z4751,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u89 Z1499 89),Z5830,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2214,Z6933,Z2214,Z2214⟩,⟨Z3056,Z7820,Z3056,Z3056⟩⟩,⟨⟨Z742,Z5127,Z742,Z742⟩,⟨(R u96 Z1655 96),Z6118,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2362 48),Z7105,(R u48 Z2362 48),(R u48 Z2362 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3644,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u85 Z1076 85),Z5372,(R u85 Z1076 85),(R u85 Z1076 85)⟩,⟨Z1901,Z6400,Z1901,Z1901⟩,⟨Z2664,Z7401,Z2664,Z2664⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3852,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u89 (R u74 Z1336 74) 89),Z5705,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨(R u112 Z2076 112),(R Z6778 u75 75),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2959,Z7544,Z2959,Z2959⟩⟩,⟨⟨(R Z588 u10 10),Z4817,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1534 32),Z5866,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2249 48),Z6963,(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3109⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5178,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1752,Z6164,Z1752,Z1752⟩,⟨(R u48 Z2409 48),Z7152,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3375⟩⟩,⟨⟨⟨Z190,Z3697,Z190,Z190⟩,⟨(R u85 Z1129 85),Z5407,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1954,Z6568,Z1954,Z1954⟩,⟨(R u54 (R u49 Z2686 49) 54),Z7444,(R u54 (R u49 Z2686 49) 54),(R u54 (R u49 Z2686 49) 54)⟩⟩,⟨⟨Z352,Z3874,Z352,Z352⟩,⟨(R Z1383 u25 25),Z5745,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2136,Z6800,Z2136,Z2136⟩,⟨(R Z2993 u121 121),Z7617,(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨(R u9 Z637 9),Z4904,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u32 Z1577 32),Z5992,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2287 112),(R Z7054 u75 75),(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R (R Z3156 u117 117) u121 121)⟩,⟨⟨(R Z934 u81 81),Z5233,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1796,(R Z6261 u75 75),Z1796,Z1796⟩,⟨(R u48 Z2471 48),(R Z7305 u75 75),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3439⟩⟩,⟨⟨⟨Z262,Z3761,Z262,Z262⟩,⟨(R u119 (R u85 Z1190 85) 119),Z5480,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨Z2004,Z6629,Z2004,Z2004⟩,⟨(R u119 Z2818 119),Z7466,(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨Z404,Z4224,Z404,Z404⟩,⟨(R u96 Z1440 96),Z5787,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u74 Z2172 74),Z6868,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R Z3023 u51 51),Z7774,(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨(R Z694 u10 10),Z5024,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1628 32),Z6052,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2335,Z7079,Z2335,Z2335⟩,Z3224⟩,⟨⟨Z990,Z5274,Z990,Z990⟩,⟨Z1830,Z6300,Z1830,Z1830⟩,⟨(R u49 Z2499 49),(R Z7329 u75 75),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3512,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1005,Z5284,Z1005,Z1005⟩,⟨Z1846,Z6316,Z1846,Z1846⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121),(R Z7355 u75 75),(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z3767,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1210 32),Z5529,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2014,Z6647,Z2014,Z2014⟩,⟨(R u119 Z2831 119),Z7473,(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨(R (R (R u9 Z429 9) u10 10) u25 25),Z4352,(R (R (R u9 Z429 9) u10 10) u25 25),(R (R (R u9 Z429 9) u10 10) u25 25)⟩,⟨(R u96 Z1451 96),Z5809,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2183,Z6888,Z2183,Z2183⟩,⟨Z3035,Z7781,Z3035,Z3035⟩⟩,⟨⟨(R u74 Z704 74),Z5059,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1643 96),Z6080,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2341,Z7088,Z2341,Z2341⟩,(R u119 Z3252 119)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3617,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1031,Z5353,Z1031,Z1031⟩,⟨Z1869,Z6348,Z1869,Z1869⟩,⟨(R u113 Z2616 113),(R Z7377 u75 75),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z295,Z3826,Z295,Z295⟩,⟨(R u89 Z1281 89),Z5669,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2047 48),Z6741,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u49 Z2901 49),Z7529,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u9 Z515 9),Z4768,(R u9 Z515 9),(R u9 Z515 9)⟩,⟨(R u85 Z1506 85),Z5849,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2227,Z6943,Z2227,Z2227⟩,⟨Z3080,Z7832,Z3080,Z3080⟩⟩,⟨⟨(R Z772 u75 75),Z5142,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6134,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2378 112),Z7136,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3326⟩⟩,⟨⟨⟨Z176,Z3654,Z176,Z176⟩,⟨(R (R u85 (R Z1093 u81 81) 85) u117 117),Z5381,(R (R u85 (R Z1093 u81 81) 85) u117 117),(R (R u85 (R Z1093 u81 81) 85) u117 117)⟩,⟨(R Z1920 u117 117),Z6424,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2670,Z7408,Z2670,Z2670⟩⟩,⟨⟨Z332,Z3859,Z332,Z332⟩,⟨(R u89 (R u74 Z1341 74) 89),Z5714,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨(R u9 Z2093 9),Z6785,(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨(R Z2970 u50 50),Z7551,(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨(R Z616 u75 75),Z4850,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1549 96),Z5871,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2260 48),Z7006,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3119⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5189,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1759,(R Z6234 u75 75),Z1759,Z1759⟩,⟨(R u112 Z2430 112),Z7170,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3710,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1172 u21 21) u55 55),Z5413,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R Z1971 u118 118),Z6580,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u54 Z2742 54),Z7451,(R u54 Z2742 54),(R u54 Z2742 54)⟩⟩,⟨⟨Z378,Z3881,Z378,Z378⟩,⟨(R u89 Z1399 89),Z5750,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2153,Z6811,Z2153,Z2153⟩,⟨Z2998,Z7733,Z2998,Z2998⟩⟩,⟨⟨Z660,Z4926,Z660,Z660⟩,⟨(R u96 Z1599 96),Z6004,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2313,(R Z7061 u75 75),Z2313,Z2313⟩,(R u54 Z3166 54)⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5255,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1812,(R Z6266 u75 75),Z1812,Z1812⟩,⟨(R u112 Z2476 112),(R Z7312 u75 75),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3542,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1017,Z5298,Z1017,Z1017⟩,⟨Z1851,Z6322,Z1851,Z1851⟩,⟨(R u113 Z2556 113),(R Z7361 u75 75),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z281,Z3774,Z281,Z281⟩,⟨(R u32 Z1219 32),Z5574,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u119 Z2019 119),Z6668,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u119 (R Z2835 u117 117) 119),Z7486,(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨(R u74 Z500 74),Z4536,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u96 Z1458 96),Z5814,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2203,(R Z6917 u75 75),Z2203,Z2203⟩,⟨(R Z3047 u121 121),Z7797,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨Z735,Z5068,Z735,Z735⟩,⟨(R u96 Z1648 96),(R Z6106 u75 75),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2345,Z7094,Z2345,Z2345⟩,Z3264⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3632,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨Z1037,Z5362,Z1037,Z1037⟩,⟨Z1874,Z6368,Z1874,Z1874⟩,⟨Z2646,(R Z7385 u75 75),Z2646,Z2646⟩⟩,⟨⟨Z299,Z3832,Z299,Z299⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5692,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2064 112),(R Z6766 u75 75),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2946,Z7533,Z2946,Z2946⟩⟩,⟨⟨Z522,Z4779,Z522,Z522⟩,⟨(R u89 Z1511 89),Z5857,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R Z2237 u75 75),Z6951,(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3101⟩,⟨⟨Z777,Z5146,Z777,Z777⟩,⟨Z1723,Z6140,Z1723,Z1723⟩,⟨(R u112 Z2388 112),Z7142,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3335⟩⟩,⟨⟨⟨Z183,Z3661,Z183,Z183⟩,⟨(R u54 Z1113 54),Z5391,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R u54 Z1930 54),Z6444,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z2674,Z7414,Z2674,Z2674⟩⟩,⟨⟨Z343,Z3863,Z343,Z343⟩,⟨(R u74 Z1349 74),Z5724,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u9 Z2102 9),Z6791,(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨Z2985,Z7565,Z2985,Z2985⟩⟩,⟨⟨Z622,Z4870,Z622,Z622⟩,⟨(R u96 Z1559 96),Z5942,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2274 112),Z7015,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3127⟩,⟨⟨Z921,Z5202,Z921,Z921⟩,⟨Z1763,(R Z6241 u75 75),Z1763,Z1763⟩,⟨(R u112 Z2434 112),(R Z7294 u75 75),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3401⟩⟩,⟨⟨⟨(R u85 (R u65 Z232 65) 85),Z3722,(R u85 (R u65 Z232 65) 85),(R u85 (R u65 Z232 65) 85)⟩,⟨(R u119 Z1181 119),Z5448,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R Z1975 u118 118),Z6598,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u54 Z2749 54),Z7455,(R u54 Z2749 54),(R u54 Z2749 54)⟩⟩,⟨⟨Z385,Z3984,Z385,Z385⟩,⟨(R u32 Z1419 32),Z5765,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2165,Z6842,Z2165,Z2165⟩,⟨Z3005,Z7748,Z3005,Z3005⟩⟩,⟨⟨(R Z669 u73 73),Z4940,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1603 96),Z6024,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2326,(R Z7067 u75 75),Z2326,Z2326⟩,Z3181⟩,⟨⟨Z972,Z5260,Z972,Z972⟩,⟨Z1817,(R Z6282 u75 75),Z1817,Z1817⟩,⟨(R u112 Z2480 112),(R Z7318 u75 75),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3572,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1022,Z5305,Z1022,Z1022⟩,⟨Z1856,Z6328,Z1856,Z1856⟩,⟨(R u119 (R u113 Z2602 113) 119),(R Z7367 u75 75),(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩⟩,⟨⟨Z287,Z3800,Z287,Z287⟩,⟨(R u96 Z1235 96),Z5597,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u119 Z2023 119),Z6712,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z2840,Z7492,Z2840,Z2840⟩⟩,⟨⟨(R u74 Z504 74),Z4732,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R Z1490 u21 21),Z5826,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2208,(R Z6925 u75 75),Z2208,Z2208⟩,⟨Z3052,Z7805,Z3052,Z3052⟩⟩,⟨⟨Z739,Z5093,Z739,Z739⟩,⟨(R u96 Z1652 96),Z6114,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2359 48),Z7100,(R u48 Z2359 48),(R u48 Z2359 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨⟨Z160,Z3639,Z160,Z160⟩,⟨Z1041,Z5369,Z1041,Z1041⟩,⟨(R (R Z1896 u5 5) u33 33),Z6380,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7396 u75 75),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z310,Z3848,Z310,Z310⟩,⟨(R (R Z1330 u10 10) u25 25),Z5697,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R u112 Z2071 112),(R Z6772 u75 75),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2952,Z7539,Z2952,Z2952⟩⟩,⟨⟨Z531,Z4796,Z531,Z531⟩,⟨(R u32 Z1531 32),Z5863,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2241 u75 75),Z6958,(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3106⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5163,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6158,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2405 48),Z7149,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3352⟩⟩,⟨⟨⟨Z187,Z3668,Z187,Z187⟩,⟨(R u85 Z1124 85),Z5403,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u54 Z1941 54),Z6548,(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨Z2678,Z7420,Z2678,Z2678⟩⟩,⟨⟨Z349,Z3869,Z349,Z349⟩,⟨Z1369,Z5738,Z1369,Z1369⟩,⟨(R (R Z2133 u73 73) u121 121),Z6797,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z2989,Z7595,Z2989,Z2989⟩⟩,⟨⟨(R u9 Z630 9),Z4889,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u32 Z1573 32),(R Z5968 u75 75),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2281 112),Z7021,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3147⟩,⟨⟨(R Z930 u81 81),Z5229,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6254 u75 75),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2461 48),(R Z7300 u75 75),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3434⟩⟩,⟨⟨⟨(R u85 (R u65 Z239 65) 85),Z3758,(R u85 (R u65 Z239 65) 85),(R u85 (R u65 Z239 65) 85)⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5473,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨Z1988,Z6620,Z1988,Z1988⟩,⟨(R u54 (R Z2756 u50 50) 54),Z7461,(R u54 (R Z2756 u50 50) 54),(R u54 (R Z2756 u50 50) 54)⟩⟩,⟨⟨Z398,Z4200,Z398,Z398⟩,⟨(R u32 Z1430 32),Z5780,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u74 Z2169 74),Z6863,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3018,Z7768,Z3018,Z3018⟩⟩,⟨⟨Z680,Z5001,Z680,Z680⟩,⟨(R u96 Z1607 96),Z6042,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2332,Z7073,Z2332,Z2332⟩,(R Z3210 u118 118)⟩,⟨⟨(R Z986 u81 81),Z5265,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1821,Z6294,Z1821,Z1821⟩,⟨(R u112 Z2484 112),(R Z7324 u75 75),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3613,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1027,Z5310,Z1027,Z1027⟩,⟨Z1865,Z6340,Z1865,Z1865⟩,⟨(R u119 (R u113 Z2612 113) 119),(R Z7371 u75 75),(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩⟩,⟨⟨Z291,Z3814,Z291,Z291⟩,⟨(R u96 Z1242 96),Z5652,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2039 48),(R Z6732 u75 75),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u119 Z2876 119),Z7523,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4753,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u85 Z1501 85),Z5832,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2217,Z6936,Z2217,Z2217⟩,⟨Z3074,Z7821,Z3074,Z3074⟩⟩,⟨⟨Z743,Z5133,Z743,Z743⟩,⟨(R u96 Z1656 96),Z6119,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2364 48),Z7106,(R u48 Z2364 48),(R u48 Z2364 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨⟨Z172,Z3645,Z172,Z172⟩,⟨(R u85 Z1082 85),Z5374,(R u85 Z1082 85),(R u85 Z1082 85)⟩,⟨Z1906,Z6412,Z1906,Z1906⟩,⟨Z2666,Z7402,Z2666,Z2666⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3854,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u89 Z1337 89),Z5706,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2083,Z6779,Z2083,Z2083⟩,⟨Z2962,Z7545,Z2962,Z2962⟩⟩,⟨⟨Z590,Z4840,Z590,Z590⟩,⟨(R u32 Z1535 32),Z5867,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2253 48),Z6994,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3111⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5183,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1753,Z6165,Z1753,Z1753⟩,⟨(R u48 Z2410 48),Z7155,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3378⟩⟩,⟨⟨⟨Z191,Z3699,Z191,Z191⟩,⟨Z1133,Z5408,Z1133,Z1133⟩,⟨Z1955,Z6572,Z1955,Z1955⟩,⟨(R u54 (R u49 Z2687 49) 54),Z7445,(R u54 (R u49 Z2687 49) 54),(R u54 (R u49 Z2687 49) 54)⟩⟩,⟨⟨Z354,Z3875,Z354,Z354⟩,⟨(R u89 Z1388 89),Z5746,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2138,Z6803,Z2138,Z2138⟩,⟨(R Z2994 u121 121),Z7621,(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨Z646,Z4910,Z646,Z646⟩,⟨(R u32 Z1578 32),Z5994,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2295,(R Z7055 u75 75),Z2295,Z2295⟩,(R (R Z3157 u117 117) u121 121)⟩,⟨⟨Z936,Z5247,Z936,Z936⟩,⟨Z1798,(R Z6262 u75 75),Z1798,Z1798⟩,⟨(R u112 Z2472 112),(R Z7306 u75 75),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3451⟩⟩,⟨⟨⟨Z263,Z3762,Z263,Z263⟩,⟨(R u119 Z1192 119),Z5483,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u119 Z2006 119),Z6631,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u119 Z2821 119),Z7467,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z405,Z4236,Z405,Z405⟩,⟨(R u96 Z1444 96),Z5788,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u74 Z2177 74),Z6881,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R Z3025 u51 51),Z7775,(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨Z695,Z5027,Z695,Z695⟩,⟨(R u32 Z1631 32),Z6062,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2336,Z7080,Z2336,Z2336⟩,Z3234⟩,⟨⟨Z991,Z5277,Z991,Z991⟩,⟨Z1834,Z6309,Z1834,Z1834⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R Z7330 u75 75),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,Z3503⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32858 ok32858)
