import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s27339 : Store4 := (node (node (node (node (node (node (lf 1171593) (lf 7822320290746845429784) (lf 1171593) (lf 1171593)) (node (lf 133602945179827) (lf 1157559257807093828) (lf 133602945179827) (lf 133602945179827)) (node (lf 185823237144659) (lf 7453250299084138692628) (lf 185823237144659) (lf 185823237144659)) (node (lf 9298276040563618382004) (lf 1062964968028782662) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 936845489248256136) (lf 9371783753541599313964) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 12416639145) (lf 8707610875103090622472) (lf 12416639145) (lf 12416639145)) (node (lf 5973385241) (lf 6272640667264605274138) (lf 5973385241) (lf 5973385241)) (lf 139105067180221)) (node (node (lf 105014032031887) (lf 8043681238323460374586) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819292319) (lf 8707610877302113878028) (lf 12819292319) (lf 12819292319)) (node (lf 14967070927) (lf 9076743930354720194596) (lf 14967070927) (lf 14967070927)) (lf 3244331)) (node (node (lf 59926403964941) (lf 1157536164438687758) (lf 59926403964941) (lf 59926403964941)) (node (lf 129207314800843) (lf 6272640660667535507470) (lf 129207314800843) (lf 129207314800843)) (node (lf 1639371844329504812) (lf 9076707904856236048426) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3195253))) (node (node (node (lf 11342651529) (lf 9372080983420424912926) (lf 11342651529) (lf 11342651529)) (node (lf 134702591025331) (lf 1157554860700041298) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327135043605) (lf 1062930883168223252) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204310192311) (lf 1107996566927245386) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1252047977422454807) (lf 9371909854331165917228) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 94905178124558541550665754) (lf 9002812823478508863496) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 67626341195859) (lf 7231925402294775332890) (lf 67626341195859) (lf 67626341195859)) (lf 9445881521099733975230)) (node (node (lf 125905692598437) (lf 9371864833728054919240) (lf 125905692598437) (lf 125905692598437)) (node (lf 1548465) (lf 9076599801972504543244) (lf 1548465) (lf 1548465)) (node (lf 2105567) (lf 9076599816266155704358) (lf 2105567) (lf 2105567)) (lf 3473729)) (node (node (lf 103915460010125) (lf 1157540563022135318) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793849541) (lf 801718805977251854) (lf 121509793849541) (lf 121509793849541)) (node (lf 9298226494919463764140) (lf 7453367409167124955186) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3244411))) (node (node (node (lf 614443) (lf 9371846801737359360040) (lf 614443) (lf 614443)) (node (lf 9002857884217955877012) (lf 6272523563778688778248) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704470204565) (lf 6272640665065582018582) (lf 134704470204565) (lf 134704470204565)) (lf 9445854497302812229816)) (node (node (lf 119309428007063) (lf 7896107282434980642868) (lf 119309428007063) (lf 119309428007063)) (node (lf 7010609527555859234970) (lf 6272532573176966791180) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 138003407855819) (lf 1062934181703385114) (lf 138003407855819) (lf 138003407855819)) (lf 3547567)) (node (node (lf 1384489) (lf 9372062995410194464846) (lf 1384489) (lf 1384489)) (node (lf 116561924391109) (lf 1062926485121990668) (lf 116561924391109) (lf 116561924391109)) (node (lf 16443547813) (lf 9224317884044176670758) (lf 16443547813) (lf 16443547813)) (lf 3162443)) (node (node (lf 11879702671) (lf 1157559255659610148) (lf 11879702671) (lf 11879702671)) (node (lf 8707854109071898083468) (lf 7748542316153569624078) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16174948529) (lf 9224281861844227407922) (lf 16174948529) (lf 16174948529)) (lf 9371765723749927010320))) (node (node (node (lf 13892722831) (lf 9372062974519473537064) (lf 13892722831) (lf 13892722831)) (node (lf 135801968418967) (lf 6124985639985762959368) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441748119) (lf 9002812831175090257942) (lf 119311441748119) (lf 119311441748119)) (lf 140204578857147)) (node (node (lf 12684845205) (lf 7896044233139708969014) (lf 12684845205) (lf 12684845205)) (node (lf 12685058221) (lf 6051225687487578062860) (lf 12685058221) (lf 12685058221)) (node (lf 16980353243) (lf 7231925407792333471780) (lf 16980353243) (lf 16980353243)) (lf 3424537)) (node (node (lf 828759099802173576) (lf 9372081032898448162936) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 99135754527527676485861384) (lf 675618016410648590) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66527500509225) (lf 7748515309948968140842) (lf 66527500509225) (lf 66527500509225)) (lf 3440993)) (node (node (lf 11879702701) (lf 1157560355573907498) (lf 11879702701) (lf 11879702701)) (node (lf 5436448785) (lf 6567716511551922028564) (lf 5436448785) (lf 5436448785)) (node (lf 68727329169461) (lf 1062957271447289924) (lf 68727329169461) (lf 68727329169461)) (lf 7600842268271616311320)))) (node (node (node (node (lf 1368207) (lf 9371864807339775852568) (lf 1368207) (lf 1368207)) (node (lf 133053122248883) (lf 111059332055110) (lf 133053122248883) (lf 133053122248883)) (node (lf 133605092925651) (lf 9076563777573532024852) (lf 133605092925651) (lf 133605092925651)) (node (lf 2023543) (lf 129749620686918) (lf 2023543) (lf 2023543))) (node (node (lf 1243039680132481045) (lf 9150485875051465343020) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12416622745) (lf 7453250292487068925960) (lf 12416622745) (lf 12416622745)) (node (lf 14564384981) (lf 7453232287984164061210) (lf 14564384981) (lf 14564384981)) (lf 9445872513899808129212)) (node (node (lf 999903581552459926) (lf 7896125300132025040954) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114325151) (lf 765688907164893196) (lf 17114325151) (lf 17114325151)) (node (lf 17114587351) (lf 6567806593440074252326) (lf 17114587351) (lf 17114587351)) (lf 3195187)) (node (node (lf 97318390292645) (lf 1157559254183215118) (lf 97318390292645) (lf 97318390292645)) (node (lf 128657491869899) (lf 747675610448707598) (lf 128657491869899) (lf 128657491869899)) (node (lf 139104396091621) (lf 9002956957358282653738) (lf 139104396091621) (lf 139104396091621)) (lf 3342709))) (node (node (node (lf 110512261177481) (lf 7379508369780556333096) (lf 110512261177481) (lf 110512261177481)) (node (lf 99517816152213) (lf 141303082745960) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311307530437) (lf 909808495569223700) (lf 119311307530437) (lf 119311307530437)) (node (lf 1144050661371592886) (lf 1108000964973756498) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 12282175639) (lf 9298276000423524368428) (lf 12282175639) (lf 12282175639)) (node (lf 103916399583387) (lf 909801896486158344) (lf 103916399583387) (lf 103916399583387)) (node (lf 67626072629275) (lf 882790196339834906) (lf 67626072629275) (lf 67626072629275)) (lf 1056881)) (node (node (lf 1026919682631073957) (lf 9298113886230101524552) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 2105521) (lf 909804095509413900) (lf 2105521) (lf 2105521)) (node (lf 1777873) (lf 909818389160575014) (lf 1777873) (lf 1777873)) (lf 3195205)) (node (node (lf 6936768500368374268044) (lf 1157560354231730198) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121509793849485) (lf 882783599270068238) (lf 121509793849485) (lf 121509793849485)) (node (lf 17114456239) (lf 9224254840246463135794) (lf 17114456239) (lf 17114456239)) (lf 3391869))) (node (node (node (lf 13758505101) (lf 8043699242826365239336) (lf 13758505101) (lf 13758505101)) (node (lf 65424633258007) (lf 630578721601978376) (lf 65424633258007) (lf 65424633258007)) (node (lf 9002984002601856041108) (lf 6567806584643981230102) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 69827377979483)) (node (node (lf 972878684850667656) (lf 9371864822732938641460) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 9224218816401005428890) (lf 639588119879991308) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224371956933029675210) (lf 6567788577942053109796) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3326217)) (node (node (lf 57727112224777) (lf 9298276022413756923988) (lf 57727112224777) (lf 57727112224777)) (node (lf 5302198343) (lf 6567707501054132387854) (lf 5302198343) (lf 5302198343)) (node (lf 860231) (lf 1125991174495862822) (lf 860231) (lf 860231)) (lf 3162451)) (node (node (lf 12819226795) (lf 141298385092646) (lf 12819226795) (lf 12819226795)) (node (lf 14027448523) (lf 945833994053369870) (lf 14027448523) (lf 14027448523)) (node (lf 16443662547) (lf 1062947375842918450) (lf 16443662547) (lf 16443662547)) (lf 9372026932528314974224))) (node (node (node (lf 13892968591) (lf 7896017206044386557996) (lf 13892968591) (lf 13892968591)) (node (lf 9076653869361651925142) (lf 6272568599774962565128) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116164759) (lf 9002893895968383074326) (lf 135804116164759) (lf 135804116164759)) (lf 9372081034555501002938)) (node (node (lf 12684796045) (lf 8043681236124437119030) (lf 12684796045) (lf 12684796045)) (node (lf 16980091053) (lf 693631315408535564) (lf 16980091053) (lf 16980091053)) (node (lf 1810645) (lf 882795691616272420) (lf 1810645) (lf 1810645)) (lf 3359007)) (node (node (lf 3154485291) (lf 1157532865501102088) (lf 3154485291) (lf 3154485291)) (node (lf 972891882211803272) (lf 6051225688587089690638) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 15906726059) (lf 9076680883258471776298) (lf 15906726059) (lf 15906726059)) (lf 3539297)) (node (node (lf 11879686313) (lf 1157554858552557618) (lf 11879686313) (lf 11879686313)) (node (lf 14027448525) (lf 6272586620770541846548) (lf 14027448525) (lf 14027448525)) (node (lf 139104933028083) (lf 909834883848290372) (lf 139104933028083) (lf 139104933028083)) (lf 7527082313574408159256)))) (node (node (node (node (lf 22541666230281) (lf 7379481342685233922078) (lf 22541666230281) (lf 22541666230281)) (node (lf 29140480991253) (lf 141303082745926) (lf 29140480991253) (lf 29140480991253)) (node (lf 133055538446547) (lf 7748434233061047418900) (lf 133055538446547) (lf 133055538446547)) (node (lf 66528440148023) (lf 1099008059235991622) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 117110136316053) (lf 8043699245025388494892) (lf 117110136316053) (lf 117110136316053)) (node (lf 16711622809) (lf 9002776794681489833992) (lf 16711622809) (lf 16711622809)) (node (lf 14564368585) (lf 9076545766473557393434) (lf 14564368585) (lf 14564368585)) (lf 14093889002893308837950)) (node (node (lf 270361) (lf 9298122885732774887482) (lf 270361) (lf 270361)) (node (lf 499769) (lf 9002776796880513089548) (lf 499769) (lf 499769)) (node (lf 17114587295) (lf 7748398214159633039398) (lf 17114587295) (lf 17114587295)) (lf 3391797)) (node (node (lf 95119232770189) (lf 1157562552718147598) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928551710733) (lf 7453250295785603809294) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507057627309) (lf 1107978974741200938) (lf 132507057627309) (lf 132507057627309)) (lf 3424633))) (node (node (node (lf 221197) (lf 6863008542915004121128) (lf 221197) (lf 221197)) (node (lf 134702591025317) (lf 1157559260491448428) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470319301) (lf 1107966880113295380) (lf 134704470319301) (lf 134704470319301)) (lf 113643749955258445950812216)) (node (node (lf 963870386419859607) (lf 9371846805035894243374) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 105015911276699) (lf 1107960283043250184) (lf 105015911276699) (lf 105015911276699)) (node (lf 121510733439131) (lf 945840589646643226) (lf 121510733439131) (lf 121510733439131)) (lf 2105585)) (node (node (lf 1368103) (lf 9372062992111659581512) (lf 1368103) (lf 1368103)) (node (lf 1459212463857270853) (lf 1098955282677547020) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1925349) (lf 1098969576328708134) (lf 1925349) (lf 1925349)) (lf 3342661)) (node (node (lf 8707709974640019669132) (lf 141297579786266) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306960629957) (lf 9224254820455253835790) (lf 130306960629957) (lf 130306960629957)) (node (lf 139654084542638) (lf 1098976173398474802) (lf 139654084542638) (lf 139654084542638)) (lf 3383707))) (node (node (node (lf 1171471) (lf 9298113868637915480104) (lf 1171471) (lf 1171471)) (node (lf 101717107957911) (lf 639585918575034376) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106587207) (lf 9002776802378071228438) (lf 48934106587207) (lf 48934106587207)) (lf 1702429936701104218)) (node (node (lf 6107160603) (lf 9371909858729212428340) (lf 6107160603) (lf 6107160603)) (node (lf 8389107771) (lf 9224011624975863758860) (lf 8389107771) (lf 8389107771)) (node (lf 9224371956382669815962) (lf 8707610890496253411364) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3178773)) (node (node (lf 101716168335525) (lf 9372026971011221946454) (lf 101716168335525) (lf 101716168335525)) (node (lf 1646665) (lf 666610817155891214) (lf 1646665) (lf 1646665)) (node (lf 581671) (lf 7453286339975785627690) (lf 581671) (lf 581671)) (lf 3293523)) (node (node (lf 7010555477762724118670) (lf 1157522972178006058) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122609439694991) (lf 1098956382189453326) (lf 122609439694991) (lf 122609439694991)) (node (lf 16577880243) (lf 9003074055346641010738) (lf 16577880243) (lf 16577880243)) (lf 6862900447727854010392))) (node (node (node (lf 82209907429036952849072140) (lf 7527091331768779194412) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3825655849) (lf 693629116385280008) (lf 3825655849) (lf 3825655849)) (node (lf 1108004270019068054) (lf 1098960780235685910) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 2072701)) (node (node (lf 120958896783500) (lf 8043744286519220420662) (lf 120958896783500) (lf 120958896783500)) (node (lf 4228341791) (lf 738667311682322444) (lf 4228341791) (lf 4228341791)) (node (lf 6376087639) (lf 945846087204782116) (lf 6376087639) (lf 6376087639)) (lf 3309861)) (node (node (lf 102266259734699) (lf 1157559253780561928) (lf 102266259734699) (lf 102266259734699)) (node (lf 972891882211803272) (lf 693632412638461966) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16846250187) (lf 93465468256298) (lf 16846250187) (lf 16846250187)) (lf 3309933)) (node (node (lf 16174686377) (lf 1157562555134066738) (lf 16174686377) (lf 16174686377)) (node (lf 14027432137) (lf 738671707447132180) (lf 14027432137) (lf 14027432137)) (node (lf 139104933028069) (lf 1107993268392362052) (lf 139104933028069) (lf 139104933028069)) (lf 6863008534118911098904)))) (node (node (node (node (lf 1188989886728962057) (lf 8043744273325080887326) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 93089501971846011145191444) (lf 141300801011786) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 46734814781461) (lf 882786895523250196) (lf 46734814781461) (lf 46734814781461)) (node (lf 140204444672243) (lf 1126035154961088582) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 30238650343447) (lf 9371900847131911159852) (lf 30238650343447) (lf 30238650343447)) (node (lf 67623924949035) (lf 7453286321284087955464) (lf 67623924949035) (lf 67623924949035)) (node (lf 14564270233) (lf 765696603746287642) (lf 14564270233) (lf 14564270233)) (lf 17114783967)) (node (node (lf 160531650773029) (lf 9371927876426256826426) (lf 160531650773029) (lf 160531650773029)) (node (lf 1564857) (lf 7748434228663000907788) (lf 1564857) (lf 1564857)) (node (lf 106390194915959185433296928) (lf 7231925408891845099558) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3350935)) (node (node (lf 130303739125901) (lf 1098959680723755028) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827939109294114897932) (lf 9002776797980024717326) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9298240007368016167116) (lf 9076897056040585953322) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3539321))) (node (node (node (lf 352271) (lf 7379535391378320605224) (lf 352271) (lf 352271)) (node (lf 6936804533563976614036) (lf 1157562559563251828) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311307415701) (lf 693636812966674454) (lf 119311307415701) (lf 119311307415701)) (lf 136905775554745)) (node (node (lf 84628054252200188107210772) (lf 9371765743541136310324) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 102816351084699) (lf 5534662810227242549260) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245066907) (lf 1107970178647900186) (lf 122610245066907) (lf 122610245066907)) (lf 3416479)) (node (node (lf 11745435815) (lf 9372026965513663807564) (lf 11745435815) (lf 11745435815)) (node (lf 117111747322053) (lf 9002920912068589207564) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443613413) (lf 909818391173873702) (lf 16443613413) (lf 16443613413)) (lf 3342663)) (node (node (lf 97318524510375) (lf 801730902282879012) (lf 97318524510375) (lf 97318524510375)) (node (lf 8117504253868195217548) (lf 1062927584633339918) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13577380161131920359472) (lf 909824988243640370) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 5829855753602429288464))) (node (node (node (lf 43433863553039) (lf 9371927866530652176424) (lf 43433863553039) (lf 43433863553039)) (node (lf 105015642841255) (lf 8707502788712033533960) (lf 105015642841255) (lf 105015642841255)) (node (lf 47834326425623) (lf 7453286328980669349910) (lf 47834326425623) (lf 47834326425623)) (lf 139105067229403)) (node (node (lf 14698373275) (lf 9372080995515052818484) (lf 14698373275) (lf 14698373275)) (node (lf 12685107381) (lf 6567716507153875517452) (lf 12685107381) (lf 12685107381)) (node (lf 8389369941) (lf 765702101304426532) (lf 8389369941) (lf 8389369941)) (lf 3211543)) (node (node (lf 6789194545579406164104) (lf 9372063002007264231514) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 40136939708425) (lf 6272568603073497448462) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047028777) (lf 9002812842170206535722) (lf 7047028777) (lf 7047028777)) (lf 3391835)) (node (node (lf 7583703085) (lf 1157540564364312618) (lf 7583703085) (lf 7583703085)) (node (lf 5436465225) (lf 9076861011850404134926) (lf 5436465225) (lf 5436465225)) (node (lf 9224480056519836713138) (lf 9224480020227832070194) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 9371702677753190219800))) (node (node (node (lf 114908697059469) (lf 7379535393577343860780) (lf 114908697059469) (lf 114908697059469)) (node (lf 8120639541) (lf 6272640657369000624136) (lf 8120639541) (lf 8120639541)) (node (lf 5973401685) (lf 6125057707475405668378) (lf 5973401685) (lf 5973401685)) (lf 114852675792889672658288700)) (node (node (lf 34636696838159) (lf 9372062982216054931510) (lf 34636696838159) (lf 34636696838159)) (node (lf 12819325103) (lf 747674508655378444) (lf 12819325103) (lf 12819325103)) (node (lf 8523604055) (lf 1125990074983956516) (lf 8523604055) (lf 8523604055)) (lf 3424553)) (node (node (lf 1417261) (lf 1157554856002420748) (lf 1417261) (lf 1417261)) (node (lf 1486237360290627659) (lf 738668408912248846) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 68727060930637) (lf 1125993373518839850) (lf 68727060930637) (lf 68727060930637)) (lf 3457393)) (node (node (lf 168228903354419) (lf 1157540566109143108) (lf 168228903354419) (lf 168228903354419)) (node (lf 14027399313) (lf 9076545763175022510100) (lf 14027399313) (lf 14027399313)) (node (lf 139104664330421) (lf 1098989367538040902) (lf 139104664330421) (lf 139104664330421)) (lf 9371765728147973521432))))) (node (node (node (node (node (lf 1237129) (lf 7896107267041817853976) (lf 1237129) (lf 1237129)) (node (lf 133603213615283) (lf 1107993268392067105) (lf 133603213615283) (lf 133603213615283)) (node (lf 185823505580115) (lf 7748398204264028389396) (lf 185823505580115) (lf 185823505580115)) (node (lf 9150688575524852891828) (lf 1098993765584617542) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 936845489248239752) (lf 7822320301741961707564) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12416639129) (lf 6567806576947399835656) (lf 12416639129) (lf 12416639129)) (node (lf 8120901705) (lf 6567788572444494970906) (lf 8120901705) (lf 8120901705)) (lf 9445872513900345131228)) (node (node (lf 122608365592731) (lf 8855337977568157040698) (lf 122608365592731) (lf 122608365592731)) (node (lf 17114325175) (lf 9076545758776975998988) (lf 17114325175) (lf 17114325175)) (node (lf 17114587355) (lf 1062939679261524004) (lf 17114587355) (lf 17114587355)) (lf 3260715)) (node (node (lf 59926403915789) (lf 1157540562485264398) (lf 59926403915789) (lf 59926403915789)) (node (lf 119860593524939) (lf 7231871352502177021966) (lf 119860593524939) (lf 119860593524939)) (node (lf 1639378441399271468) (lf 9224281857446180896810) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3228021))) (node (node (node (lf 13490135177) (lf 6862963506918730334248) (lf 13490135177) (lf 13490135177)) (node (lf 103915996995749) (lf 1098993765584617505) (lf 103915996995749) (lf 103915996995749)) (node (lf 102762089264516544363790356) (lf 1098959680724058132) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1144050661371822294) (lf 9224480033421971603530) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 1252047979033067543) (lf 9298140892434703007788) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 103916399648939) (lf 9076599799773481287688) (lf 103916399648939) (lf 103916399648939)) (node (lf 67626072694859) (lf 801725400765317146) (lf 67626072694859) (lf 67626072694859)) (lf 2105473)) (node (node (lf 125906229469349) (lf 7896161336625625464904) (lf 125906229469349) (lf 125906229469349)) (node (lf 2105533) (lf 882782497476739084) (lf 2105533) (lf 2105533)) (node (lf 1810649) (lf 882796791127900198) (lf 1810649) (lf 1810649)) (lf 3522881)) (node (node (lf 130304812884133) (lf 141297311350806) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886871749) (lf 9002812826777043746830) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298240007367613317292) (lf 7748515314347014651954) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3277179))) (node (node (node (lf 1155085) (lf 7600977385056530694184) (lf 1155085) (lf 1155085)) (node (lf 9002857885867424645268) (lf 6567671468958578475016) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9003002018649834406084) (lf 747680006213517334) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1153058410315055288)) (node (node (lf 101715094446217) (lf 9371846808334429126708) (lf 101715094446217) (lf 101715094446217)) (node (lf 9224227824150620029098) (lf 7231763265011608305676) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 120410684874907) (lf 1098962979259219994) (lf 120410684874907) (lf 120410684874907)) (lf 3383707)) (node (node (lf 22542605918217) (lf 9372081009808703979598) (lf 22542605918217) (lf 22542605918217)) (node (lf 125358017413317) (lf 1098955282677825548) (lf 125358017413317) (lf 125358017413317)) (node (lf 15369543845) (lf 1062940778773151782) (lf 15369543845) (lf 15369543845)) (lf 3391821)) (node (node (lf 105015105904807) (lf 1107975676205760545) (lf 105015105904807) (lf 105015105904807)) (node (lf 1695823) (lf 909805197034340366) (lf 1695823) (lf 1695823)) (node (lf 1153054011597390000) (lf 945853785262669874) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 9371846788543219826704))) (node (node (node (lf 113811198713999) (lf 9372080988917983051816) (lf 113811198713999) (lf 113811198713999)) (node (lf 135802505322663) (lf 666607516339306504) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804250415255) (lf 9224173760060007530518) (lf 135804250415255) (lf 135804250415255)) (lf 140204578660539)) (node (node (lf 14832328853) (lf 8043618185729653817398) (lf 14832328853) (lf 14832328853)) (node (lf 1548469) (lf 6125012663782550487052) (lf 1548469) (lf 1548469)) (node (lf 1810651) (lf 801730898323456036) (lf 1810651) (lf 1810651)) (lf 3473689)) (node (node (lf 828759099802157192) (lf 141303619682337) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 114912455598217) (lf 8707538820807587446798) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941739) (lf 882798992432857130) (lf 1941739) (lf 1941739)) (lf 3473761)) (node (node (lf 11879702697) (lf 1157562554597195818) (lf 11879702697) (lf 11879702697)) (node (lf 7583965257) (lf 675621312663830548) (lf 7583965257) (lf 7583965257)) (node (lf 1675407239156768852) (lf 1098986069003124804) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 6715425574329711493144)))) (node (node (node (node (lf 1368215) (lf 9372026936926361485336) (lf 1368215) (lf 1368215)) (node (lf 133053390684339) (lf 141300800766022) (lf 133053390684339) (lf 133053390684339)) (node (lf 119861130461395) (lf 7231925398996240449556) (lf 119861130461395) (lf 119861130461395)) (node (lf 69827109511255) (lf 134148204068934) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 151738242203669) (lf 9371846803936382615596) (lf 151738242203669) (lf 151738242203669)) (node (lf 16711622837) (lf 7748398197666958622728) (lf 16711622837) (lf 16711622837)) (node (lf 14564384969) (lf 7748380193164053757978) (lf 14564384969) (lf 14564384969)) (lf 9445872510601273245884)) (node (node (lf 999903581552459918) (lf 9371864826031473524794) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 9371806279240076607646) (lf 7453250294686092181516) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14967038111) (lf 7231889380094826070054) (lf 14967038111) (lf 14967038111)) (lf 3277107)) (node (node (lf 97318390292621) (lf 1107963581577830414) (lf 97318390292621) (lf 97318390292621)) (node (lf 1679437) (lf 6567806580245934718990) (lf 1679437) (lf 1679437)) (node (lf 132507057823917) (lf 9076743933653255077930) (lf 132507057823917) (lf 132507057823917)) (lf 3252619))) (node (node (node (lf 110512261243017) (lf 7527082322370501181480) (lf 110512261243017) (lf 110512261243017)) (node (lf 134702322573477) (lf 141303619682408) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704738771155) (lf 9002920916466635718676) (lf 134704738771155) (lf 134704738771155)) (node (lf 1144050111280234678) (lf 1099008059235991656) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 14429659287) (lf 9372062976718496792620) (lf 14429659287) (lf 14429659287)) (node (lf 138001394393259) (lf 74773770584072) (lf 138001394393259) (lf 138001394393259)) (node (lf 104576584825608357357895706) (lf 9076680874462378754074) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2105599)) (node (node (lf 125355869667493) (lf 9371900862525073948744) (lf 125355869667493) (lf 125355869667493)) (node (lf 1153025970829459632) (lf 945832893065248780) (lf 1153025970829459632) (lf 1153025970829459632)) (node (lf 2105561) (lf 945847186716409894) (lf 2105561) (lf 2105561)) (lf 3227973)) (node (node (lf 8707709976289488486564) (lf 1157518573057687578) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886871693) (lf 8707745986390446866446) (lf 130305886871693) (lf 130305886871693)) (node (lf 139654084772046) (lf 909824986230341682) (lf 139654084772046) (lf 139654084772046)) (lf 3416479))) (node (node (node (lf 112711552868493) (lf 9371864816135868874792) (lf 112711552868493) (lf 112711552868493)) (node (lf 65424633159703) (lf 9002641686692668473352) (lf 65424633159703) (lf 65424633159703)) (node (lf 9003002017000365523092) (lf 765694404723032086) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 69827377979451)) (node (node (lf 972878684850651272) (lf 9298113875234985246772) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 9224227823600260169882) (lf 8707502790911056789516) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029675162) (lf 7231871364596804927524) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3408145)) (node (node (lf 89464347826477860678582280) (lf 9372081013107238862932) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 5839069255) (lf 666610814874189838) (lf 5839069255) (lf 5839069255)) (node (lf 860199) (lf 9076861025044543668262) (lf 860199) (lf 860199)) (lf 3195219)) (node (node (lf 11745452175) (lf 1157554857747251238) (lf 11745452175) (lf 11745452175)) (node (lf 114912858300559) (lf 9002956941965119864846) (lf 114912858300559) (lf 114912858300559)) (node (lf 16443662515) (lf 1098976173398753330) (lf 16443662515) (lf 16443662515)) (lf 9372062961325334003728))) (node (node (node (lf 927837191354318991) (lf 9297969755648862617644) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 9076653869361651826838) (lf 6125012661583527231496) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568621101266) (lf 909809593067552790) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 9372081034554964132026)) (node (node (lf 14832279693) (lf 9371846809433940754486) (lf 14832279693) (lf 14832279693)) (node (lf 2072765) (lf 6125057699778824273932) (lf 2072765) (lf 2072765)) (node (lf 16980353229) (lf 7748515306650433257508) (lf 16980353229) (lf 16980353229)) (lf 3178789)) (node (node (lf 3959791659) (lf 141296371548168) (lf 3959791659) (lf 3959791659)) (node (lf 114362699776136) (lf 6125012664882062114830) (lf 114362699776136) (lf 114362699776136)) (node (lf 2056427) (lf 9224254835848416624682) (lf 2056427) (lf 2056427)) (lf 3178861)) (node (node (lf 11879686289) (lf 1157559256599134258) (lf 11879686289) (lf 11879686289)) (node (lf 14027448521) (lf 693635711173345300) (lf 14027448521) (lf 14027448521)) (node (lf 136905641320661) (lf 945863680867319876) (lf 136905641320661) (lf 136905641320661)) (lf 7822230218754297856024)))) (node (node (node (node (lf 40133852274697) (lf 9297996769550045495326) (lf 40133852274697) (lf 40133852274697)) (node (lf 64324987412517) (lf 141303619682374) (lf 64324987412517) (lf 64324987412517)) (node (lf 1744981) (lf 801722104512135188) (lf 1744981) (lf 1744981)) (node (lf 8523800663) (lf 1108015258624950342) (lf 8523800663) (lf 8523800663))) (node (node (lf 14295670933) (lf 9371864818334892130348) (lf 14295670933) (lf 14295670933)) (node (lf 1531963) (lf 9076563770976462258184) (lf 1531963) (lf 1531963)) (node (lf 16711885013) (lf 9224119719063502241818) (lf 16711885013) (lf 16711885013)) (lf 17114816759)) (node (node (lf 270353) (lf 9371909862027747311674) (lf 270353) (lf 270353)) (node (lf 499761) (lf 9076563773175485513740) (lf 499761) (lf 499761)) (node (lf 761937) (lf 765703203097755686) (lf 761937) (lf 761937)) (lf 3522871)) (node (node (lf 130303739125925) (lf 882786895388745748) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928551661581) (lf 7748398200965493506062) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590605) (lf 1125993373519118378) (lf 139104127590605) (lf 139104127590605)) (lf 3449251))) (node (node (node (lf 352269) (lf 7379517376979811090472) (lf 352269) (lf 352269)) (node (lf 103915996881045) (lf 1157560360003092588) (lf 103915996881045) (lf 103915996881045)) (node (lf 117112149942421) (lf 6125012669280108625942) (lf 117112149942421) (lf 117112149942421)) (lf 113643749955258445145505848)) (node (node (lf 1253401) (lf 9372026949020989390894) (lf 1253401) (lf 1253401)) (node (lf 138001528610995) (lf 1125974681821167624) (lf 138001528610995) (lf 138001528610995)) (node (lf 138003542139083) (lf 84669375234074) (lf 138003542139083) (lf 138003542139083)) (lf 3187075)) (node (node (lf 3691323431) (lf 9372081006510169096264) (lf 3691323431) (lf 3691323431)) (node (lf 178125984563269) (lf 1107962482066505740) (lf 178125984563269) (lf 178125984563269)) (node (lf 1990885) (lf 1107976775717666854) (lf 1990885) (lf 1990885)) (lf 3162439)) (node (node (lf 8707709976289488437388) (lf 1157559254988521498) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121509793800333) (lf 909805195021041678) (lf 121509793800333) (lf 121509793800333)) (node (lf 139653681889454) (lf 1107983372787433522) (lf 139653681889454) (lf 139653681889454)) (lf 3441023))) (node (node (node (lf 5301739535) (lf 9371900844932887904296) (lf 5301739535) (lf 5301739535)) (node (lf 135802102669491) (lf 7453124191697502322696) (lf 135802102669491) (lf 135802102669491)) (node (lf 48934106587159) (lf 9076563778673043652630) (lf 48934106587159) (lf 48934106587159)) (lf 1702428837122097210)) (node (node (lf 6107389979) (lf 9371927873127721943092) (lf 6107389979) (lf 6107389979)) (node (lf 4094074925) (lf 666609715362562060) (lf 4094074925) (lf 4094074925)) (node (lf 6241869909) (lf 9002758795676143108132) (lf 6241869909) (lf 6241869909)) (lf 3277077)) (node (node (lf 92919941079177) (lf 9372062999808240975958) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535120453701) (lf 9002677718788222386190) (lf 44535120453701) (lf 44535120453701)) (node (lf 8121098345) (lf 7748434245155675324458) (lf 8121098345) (lf 8121098345)) (lf 3342675)) (node (node (lf 3288719405) (lf 882798994110578730) (lf 3288719405) (lf 3288719405)) (node (lf 13893197967) (lf 1107963581578412046) (lf 13893197967) (lf 13893197967)) (node (lf 16846315731) (lf 9076861031641613434930) (lf 16846315731) (lf 16846315731)) (lf 7600770210677578252312))) (node (node (node (lf 82209907429036952849055752) (lf 7822239236948668891180) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8120639543) (lf 9076491713382424199176) (lf 8120639543) (lf 8120639543)) (node (lf 1108007568621101206) (lf 1107967979624644630) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 68727732084845)) (node (node (lf 120958896734348) (lf 9371909859828724056118) (lf 120958896734348) (lf 120958896734348)) (node (lf 8523341883) (lf 6272640659568023879692) (lf 8523341883) (lf 8523341883)) (node (lf 6376087631) (lf 90166933372964) (lf 6376087631) (lf 6376087631)) (lf 3326245)) (node (node (lf 128654538801323) (lf 1157560353292206088) (lf 128654538801323) (lf 128654538801323)) (node (lf 1663051) (lf 693632414920163342) (lf 1663051) (lf 1663051)) (node (lf 16846250155) (lf 1062942977796128810) (lf 16846250155) (lf 16846250155)) (lf 3285391)) (node (node (lf 16174686353) (lf 141300398080068) (lf 16174686353) (lf 16174686353)) (node (lf 16174948557) (lf 6272640663966070390804) (lf 16174948557) (lf 16174948557)) (node (lf 136905641205941) (lf 1126007667170279492) (lf 136905641205941) (lf 136905641205941)) (lf 7822239225953552613400)))) (node (node (node (node (lf 10268844169) (lf 9371909846634584522782) (lf 10268844169) (lf 10268844169)) (node (lf 93091568025198314593222676) (lf 1157554860163170378) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 64327135158293) (lf 909808493555925012) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775538359) (lf 9076743951245441122378) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 47830836387863) (lf 8043744281021662281772) (lf 47830836387863) (lf 47830836387863)) (node (lf 67623924949019) (lf 7748434226463977652232) (lf 67623924949019) (lf 67623924949019)) (node (lf 16711884953) (lf 765696606027989018) (lf 16711884953) (lf 16711884953)) (lf 17114783935)) (node (node (lf 160532187643941) (lf 9372026955618059157562) (lf 160532187643941) (lf 160532187643941)) (node (lf 1564849) (lf 801717706465624076) (lf 1564849) (lf 1564849)) (node (lf 1827037) (lf 801731997835083814) (lf 1827037) (lf 1827037)) (lf 3375425)) (node (node (lf 97318390243469) (lf 1157509776696098838) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082885) (lf 9076563774274997141518) (lf 114912724082885) (lf 114912724082885)) (node (lf 9298240007368016167084) (lf 9224471008630530801706) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3162491))) (node (node (node (lf 614415) (lf 7822320299542938452008) (lf 614415) (lf 614415)) (node (lf 9002857885867424759972) (lf 1157562559697469558) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704738771093) (lf 6125057705276382412822) (lf 134704738771093) (lf 134704738771093)) (lf 136905775325369)) (node (node (lf 84628054252200188107210760) (lf 7379535397975390371892) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 138001260109995) (lf 5682236762817187397644) (lf 138001260109995) (lf 138001260109995)) (node (lf 138003676356811) (lf 1125984577425817626) (lf 138003676356811) (lf 138003676356811)) (lf 3449251)) (node (node (lf 12282306727) (lf 9372062994310682837068) (lf 12282306727) (lf 12282306727)) (node (lf 125907840344261) (lf 9076707888363561631756) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676933) (lf 9224281855247157641254) (lf 15906676933) (lf 15906676933)) (lf 3424585)) (node (node (lf 97318524510351) (lf 141298250596388) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707800064226900869260) (lf 1098956382189174798) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 111225898279994892218925104) (lf 8707773027779420438578) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 6420151563962208682000))) (node (node (node (lf 5301985295) (lf 9298239969427482083368) (lf 5301985295) (lf 5301985295)) (node (lf 105015642841239) (lf 9002650693891923230728) (lf 105015642841239) (lf 105015642841239)) (node (lf 65426781003799) (lf 7748434234160559046678) (lf 65426781003799) (lf 65426781003799)) (lf 139105067229371)) (node (node (lf 120409073901723) (lf 7379535399074901999670) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685107373) (lf 675616914617319436) (lf 12685107373) (lf 12685107373)) (node (lf 8389369933) (lf 7453250307880231714852) (lf 8389369933) (lf 8389369933)) (lf 3293463)) (node (node (lf 828759099802173604) (lf 9298276037806919712880) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 57729259986953) (lf 7231799294908138962958) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642313) (lf 9076599818465178959914) (lf 66528037642313) (lf 66528037642313)) (lf 3318163)) (node (node (lf 3288670225) (lf 93465468026913) (lf 3288670225) (lf 3288670225)) (node (lf 7583965263) (lf 9076897040647423164430) (lf 7583965263) (lf 7583965263)) (node (lf 2007157) (lf 909834881834991684) (lf 2007157) (lf 2007157)) (lf 6715389545532692463640))) (node (node (node (lf 97316510998665) (lf 7527109346167288709164) (lf 97316510998665) (lf 97316510998665)) (node (lf 8120639529) (lf 7231871349203642138632) (lf 8120639529) (lf 8120639529)) (node (lf 5973401673) (lf 6272631660065350516762) (lf 5973401673) (lf 5973401673)) (lf 114852675792889672121417788)) (node (node (lf 52228882882575) (lf 9372080996614564446262) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819325087) (lf 7453232280287582666764) (lf 12819325087) (lf 12819325087)) (node (lf 8523604047) (lf 909817291662245924) (lf 8523604047) (lf 8523604047)) (lf 3457321)) (node (node (lf 59926672416811) (lf 1157559254048997388) (lf 59926672416811) (lf 59926672416811)) (node (lf 120410416455883) (lf 738668411193950222) (lf 120410416455883) (lf 120410416455883)) (node (lf 68727060930605) (lf 7748542331546732412970) (lf 68727060930605) (lf 68727060930605)) (lf 3482023)) (node (node (lf 168229171789875) (lf 141300398358596) (lf 168229171789875) (lf 168229171789875)) (node (lf 16174948497) (lf 6567806583544469602324) (lf 16174948497) (lf 16174948497)) (node (lf 134705544077493) (lf 1107996566926999622) (lf 134705544077493) (lf 134705544077493)) (lf 7379535382582227583000))))) (node (node (node (node (node (lf 1368201) (lf 8043681219631762702360) (lf 1368201) (lf 1368201)) (node (lf 133603213631667) (lf 1157560357318737988) (lf 133603213631667) (lf 133603213631667)) (node (lf 185823505596499) (lf 765693307493105684) (lf 185823505596499) (lf 185823505596499)) (node (lf 9298262528114529304756) (lf 1108000964973576262) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1220629) (lf 7896107278036934131756) (lf 1220629) (lf 1220629)) (node (lf 16711622839) (lf 7231889363602151653384) (lf 16711622839) (lf 16711622839)) (node (lf 5973286937) (lf 7231871359099246788634) (lf 5973286937) (lf 5973286937)) (lf 9445872513900345131196)) (node (node (lf 855771350710796430) (lf 9298059835337991585850) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819226783) (lf 6567806579146423091212) (lf 12819226783) (lf 12819226783)) (node (lf 14967070879) (lf 1098968476817358884) (lf 14967070879) (lf 14967070879)) (lf 3391789)) (node (node (lf 90671650296583557193433100) (lf 141296774479886) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128656686547147) (lf 747675608167006222) (lf 128656686547147) (lf 128656686547147)) (node (lf 139104396091627) (lf 945849387216158762) (lf 139104396091627) (lf 139104396091627)) (lf 3277173))) (node (node (node (lf 13490266249) (lf 7895981175048344272936) (lf 13490266249) (lf 13490266249)) (node (lf 103915996995733) (lf 1157559258746617938) (lf 103915996995733) (lf 103915996995733)) (node (lf 102762974726248130400632852) (lf 1107966880113016852) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1144050661371822262) (lf 1062964968028962898) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 1252047979033116695) (lf 9371927868729675431980) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 103916399648923) (lf 9224173752363426136072) (lf 103916399648923) (lf 103916399648923)) (node (lf 50033349713947) (lf 801725403047018522) (lf 50033349713947) (lf 50033349713947)) (lf 1056895)) (node (node (lf 125906229502117) (lf 8855392028460266979400) (lf 125906229502117) (lf 125906229502117)) (node (lf 1515697) (lf 882782499758440460) (lf 1515697) (lf 1515697)) (node (lf 1810641) (lf 882796793409601574) (lf 1810641) (lf 1810641)) (lf 3547567)) (node (node (lf 130303739076749) (lf 1157554856673509398) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713566560397) (lf 882783596988366862) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114734799) (lf 882803390479368242) (lf 17114734799) (lf 17114734799)) (lf 3309947))) (node (node (node (lf 42334217707533) (lf 7822338313941447966760) (lf 42334217707533) (lf 42334217707533)) (node (lf 1499191) (lf 630578719320277000) (lf 1499191) (lf 1499191)) (node (lf 8117540287063797563540) (lf 747680008495218710) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1153058410180837560)) (node (node (lf 972861642219094152) (lf 7822338320538517733428) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 9224227824150620029082) (lf 639588117598289932) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138003407855771) (lf 1107970178648178714) (lf 138003407855771) (lf 138003407855771)) (lf 3178761)) (node (node (lf 26940786647049) (lf 9298239993616737894484) (lf 26940786647049) (lf 26940786647049)) (node (lf 125358554284229) (lf 1107962482066784268) (lf 125358554284229) (lf 125358554284229)) (node (lf 1099008066820014244) (lf 1098969576328986662) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3457357)) (node (node (lf 11745452199) (lf 1157560355171254308) (lf 11745452199) (lf 11745452199)) (node (lf 43435743043599) (lf 9002920913168100835342) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577896691) (lf 9002956961756329164850) (lf 16577896691) (lf 16577896691)) (lf 9371864802941729341456))) (node (node (node (lf 11745353871) (lf 7379508371979579588652) (lf 11745353871) (lf 11745353871)) (node (lf 135801968320663) (lf 666607518621007880) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804653068499) (lf 882787995034877974) (lf 135804653068499) (lf 135804653068499)) (lf 9372081034555501134042)) (node (node (lf 12684845197) (lf 7822320307239519846454) (lf 12684845197) (lf 12684845197)) (node (lf 16980091061) (lf 6272586616372495335436) (lf 16980091061) (lf 16980091061)) (node (lf 14832804045) (lf 7748434241857140441124) (lf 14832804045) (lf 14832804045)) (lf 3490073)) (node (node (lf 1400875) (lf 765686712101060616) (lf 1400875) (lf 1400875)) (node (lf 119310502109321) (lf 9076473702282449567758) (lf 119310502109321) (lf 119310502109321)) (node (lf 16846266603) (lf 8707746001783609655338) (lf 16846266603) (lf 16846266603)) (lf 3490145)) (node (node (lf 11879702673) (lf 141299190120498) (lf 11879702673) (lf 11879702673)) (node (lf 5436416017) (lf 9076473705580984451092) (lf 5436416017) (lf 5436416017)) (node (lf 1675405039931916340) (lf 1107993268392083524) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 6862999526919656341528)))) (node (node (node (node (lf 91269532598408) (lf 9372062965723380514840) (lf 91269532598408) (lf 91269532598408)) (node (lf 133053390700723) (lf 141301337702470) (lf 133053390700723) (lf 133053390700723)) (node (lf 133055269994707) (lf 801722102230433812) (lf 133055269994707) (lf 133055269994707)) (node (lf 8121147479) (lf 135247849914438) (lf 8121147479) (lf 8121147479))) (node (node (lf 12147957909) (lf 7822338316140471222316) (lf 12147957909) (lf 12147957909)) (node (lf 12416524441) (lf 765686710423339016) (lf 12416524441) (lf 12416524441)) (node (lf 16711885015) (lf 747682207518474266) (lf 16711885015) (lf 16711885015)) (lf 2089087)) (node (node (lf 999903581552427150) (lf 9371900854828492554298) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 516157) (lf 7748398199865981878284) (lf 516157) (lf 516157)) (node (lf 17114587343) (lf 765703200816054310) (lf 17114587343) (lf 17114587343)) (lf 3309875)) (node (node (lf 130304007577771) (lf 1107963582316724238) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928551710789) (lf 7231889366900686536718) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104396091597) (lf 1062942977796407338) (lf 139104396091597) (lf 139104396091597)) (lf 3375481))) (node (node (node (lf 900812294652559497) (lf 8043591156435308150824) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 134702322573461) (lf 141303753916520) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311307530389) (lf 1062930883168501780) (lf 119311307530389) (lf 119311307530389)) (lf 2039929)) (node (node (lf 12282224791) (lf 9372080991117006307372) (lf 12282224791) (lf 12282224791)) (node (lf 138001394393243) (lf 1062924286098456584) (lf 138001394393243) (lf 138001394393243)) (node (lf 121510733439179) (lf 9224254827052323602458) (lf 121510733439179) (lf 121510733439179)) (lf 2105597)) (node (node (lf 125356406538405) (lf 9298239987019668127816) (lf 125356406538405) (lf 125356406538405)) (node (lf 1613893) (lf 76972793839628) (lf 1613893) (lf 1613893)) (node (lf 2105553) (lf 91266445000742) (lf 2105553) (lf 2105553)) (lf 3260741)) (node (node (lf 8707655931444491223180) (lf 1157522971104264218) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323589) (lf 9002893891570336563214) (lf 130306155323589) (lf 130306155323589)) (node (lf 139654084772014) (lf 945853783786176562) (lf 139654084772014) (lf 139654084772014)) (lf 3441021))) (node (node (node (lf 13758734477) (lf 7896161319033439420456) (lf 13758734477) (lf 13758734477)) (node (lf 93696104730989123407757334) (lf 5534662808028219293704) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002018649834291348) (lf 7453250300183650320406) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 68727731871803)) (node (node (lf 1269787) (lf 9371900851529957670964) (lf 1269787) (lf 1269787)) (node (lf 4094124085) (lf 9002650696090946486284) (lf 4094124085) (lf 4094124085)) (node (lf 9224371956933029609626) (lf 747687702794911780) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3440913)) (node (node (lf 89464347826477860678565896) (lf 9298140915524447191126) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 5839118407) (lf 7453151216593801478158) (lf 5839118407) (lf 5839118407)) (node (lf 974919) (lf 7231925411090868355114) (lf 974919) (lf 974919)) (lf 3227987)) (node (node (lf 12819226791) (lf 1157559255793827878) (lf 12819226791) (lf 12819226791)) (node (lf 14027448463) (lf 9076743918260092289038) (lf 14027448463) (lf 14027448463)) (node (lf 16846348531) (lf 1107983372787712050) (lf 16846348531) (lf 16846348531)) (lf 9372080975723843518480))) (node (node (node (lf 9346855575561) (lf 9371756731943835041836) (lf 9346855575561) (lf 9346855575561)) (node (lf 1515577) (lf 6272586614173472079880) (lf 1515577) (lf 1515577)) (node (lf 999917878962176150) (lf 945838390623387670) (lf 999917878962176150) (lf 999917878962176150)) (lf 9298289549712696230074)) (node (node (lf 120956615032972) (lf 9371864823832450269238) (lf 120956615032972) (lf 120956615032972)) (node (lf 4228341815) (lf 6272631652368769122316) (lf 4228341815) (lf 4228341815)) (node (lf 1810637) (lf 882795693897973796) (lf 1810637) (lf 1810637)) (lf 3227941)) (node (node (lf 1342104577880981547) (lf 141296371826696) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 118760746287240) (lf 6272586617472006963214) (lf 118760746287240) (lf 118760746287240)) (node (lf 1925323) (lf 909820588183830570) (lf 1925323) (lf 1925323)) (lf 3244397)) (node (node (lf 16174686381) (lf 1107983372787269665) (lf 16174686381) (lf 16174686381)) (node (lf 16174948559) (lf 693635713455046676) (lf 16174948559) (lf 16174948559)) (node (lf 139104664576213) (lf 1062957271447568452) (lf 139104664576213) (lf 139104664576213)) (lf 7896017195049270280216)))) (node (node (node (node (lf 40134926016521) (lf 7600959365160463040542) (lf 40134926016521) (lf 40134926016521)) (node (lf 64324987412501) (lf 141303753916486) (lf 64324987412501) (lf 64324987412501)) (node (lf 48933972369477) (lf 9002812830075578630164) (lf 48933972369477) (lf 48933972369477)) (node (lf 69826975031351) (lf 1108019656671526982) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 116560313385109) (lf 7896161321232462676012) (lf 116560313385109) (lf 116560313385109)) (node (lf 67624193450035) (lf 9224137723566407106568) (lf 67624193450035) (lf 67624193450035)) (node (lf 14564368537) (lf 6567806586843004485658) (lf 14564368537) (lf 14564368537)) (lf 17114816703)) (node (node (lf 1351717) (lf 9150566947541339553850) (lf 1351717) (lf 1351717)) (node (lf 96718788214909369626001440) (lf 801717704183922700) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 761889) (lf 8707628905994274553894) (lf 761889) (lf 761889)) (lf 3359035)) (node (node (lf 103915460059277) (lf 945837291111456788) (lf 103915460059277) (lf 103915460059277)) (node (lf 100344237589254090412032012) (lf 765690008958222350) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130307497500845) (lf 9003074050948594499626) (lf 130307497500845) (lf 130307497500845)) (lf 3473785))) (node (node (node (lf 614413) (lf 7896026211044618059816) (lf 614413) (lf 614413)) (node (lf 134702859460773) (lf 1108019656671526945) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704470319253) (lf 6272586621870053474326) (lf 134704470319253) (lf 134704470319253)) (lf 113643749955257345633878072)) (node (node (lf 13745439023113) (lf 6863008549512073887796) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015911211163) (lf 909801898499457032) (lf 105015911211163) (lf 105015911211163)) (node (lf 121510733373595) (lf 1062934181703106586) (lf 121510733373595) (lf 121510733373595)) (lf 3318163)) (node (node (lf 1324087980348211239) (lf 9371900864724097204300) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 178126521434181) (lf 1125976880844423180) (lf 178126521434181) (lf 178126521434181)) (node (lf 1990891) (lf 1125991174495584294) (lf 1990891) (lf 1990891)) (lf 3211591)) (node (node (lf 1433647) (lf 1157562553523453978) (lf 1433647) (lf 1433647)) (node (lf 130305886822541) (lf 945833992576876558) (lf 130305886822541) (lf 130305886822541)) (node (lf 1974385) (lf 1125997771565350962) (lf 1974385) (lf 1974385)) (lf 3506559))) (node (node (node (lf 25840603766799) (lf 8043744278822639026216) (lf 25840603766799) (lf 25840603766799)) (node (lf 135802102669479) (lf 7748272096877392019464) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232641470487) (lf 7231925400095752077334) (lf 52232641470487) (lf 52232641470487)) (lf 1702429936633724986)) (node (node (lf 12550660251) (lf 9372026952319524274228) (lf 12550660251) (lf 12550660251)) (node (lf 8389107765) (lf 6124994649384040972300) (lf 8389107765) (lf 8389107765)) (node (lf 6241869901) (lf 9076545771971115532324) (lf 6241869901) (lf 6241869901)) (lf 3293461)) (node (node (lf 97318121808009) (lf 9372081014206750490710) (lf 97318121808009) (lf 97318121808009)) (node (lf 48933166964805) (lf 9076464695083194810382) (lf 48933166964805) (lf 48933166964805)) (node (lf 7584161865) (lf 801734199140040746) (lf 7584161865) (lf 7584161865)) (lf 3391829)) (node (node (lf 3288703017) (lf 93463186325537) (lf 3288703017) (lf 3288703017)) (node (lf 999913480378728590) (lf 1125977980356329486) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 16846315699) (lf 9076897060438632464434) (lf 16846315699) (lf 16846315699)) (lf 6715371531134182948888))) (node (node (node (lf 79724190736521) (lf 8043600165833586163756) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825639465) (lf 6125057697579801018376) (lf 3825639465) (lf 3825639465)) (node (lf 1108007568553951382) (lf 9076707893861119770646) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 68727732084829)) (node (node (lf 17044242358287) (lf 9371927874227233570870) (lf 17044242358287) (lf 17044242358287)) (node (lf 8523341879) (lf 6567788564747913576460) (lf 8523341879) (lf 8523341879)) (node (lf 8523604059) (lf 1062939679261245476) (lf 8523604059) (lf 8523604059)) (lf 3162407)) (node (node (lf 128655344107691) (lf 141296639983628) (lf 128655344107691) (lf 128655344107691)) (node (lf 50033081294923) (lf 9076491716680959082510) (lf 50033081294923) (lf 50033081294923)) (node (lf 15772246187) (lf 1098971775351963690) (lf 15772246187) (lf 15772246187)) (lf 3408241)) (node (node (lf 1466419) (lf 945863679390810145) (lf 1466419) (lf 1466419)) (node (lf 14027432081) (lf 747678906701889556) (lf 14027432081) (lf 14027432081)) (node (lf 136905641074869) (lf 945866977925742662) (lf 136905641074869) (lf 136905641074869)) (lf 7896026202248525037592)))) (node (node (node (node (lf 11342585993) (lf 9372026940224896368670) (lf 11342585993) (lf 11342585993)) (node (lf 101716973740197) (lf 1157560357721391178) (lf 101716973740197) (lf 101716973740197)) (node (lf 51132995510293) (lf 945837291111759892) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905775308983) (lf 1062960569982451786) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 47832447000599) (lf 8855401020266358947884) (lf 47832447000599) (lf 47832447000599)) (node (lf 67623924883483) (lf 801715507442368520) (lf 67623924883483) (lf 67623924883483)) (node (lf 9150562459341049888920) (lf 9002776804577094483994) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 140204310257855)) (node (node (lf 160532187676709) (lf 9298276008120105762874) (lf 160532187676709) (lf 160532187676709)) (node (lf 2105535) (lf 8707664920497642422284) (lf 2105535) (lf 2105535)) (node (lf 1827033) (lf 801732000116785190) (lf 1827033) (lf 1827033)) (lf 3408193)) (node (node (lf 130304007577765) (lf 141297311072278) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323595) (lf 9224137726864941989902) (lf 130306155323595) (lf 130306155323595)) (node (lf 8855504637150434525356) (lf 9224480015829785559082) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3187075))) (node (node (node (lf 352283) (lf 7896107275837910876200) (lf 352283) (lf 352283)) (node (lf 9002857885867424759956) (lf 5239505895649074839560) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 134705007206597) (lf 738672806958759958) (lf 134705007206597) (lf 134705007206597)) (lf 1153058410315284696)) (node (node (lf 84628054252200188107194376) (lf 7896044232040197341236) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 138001260109979) (lf 6051171644292049518604) (lf 138001260109979) (lf 138001260109979)) (node (lf 122610245001371) (lf 909811794104107034) (lf 122610245001371) (lf 122610245001371)) (lf 3482023)) (node (node (lf 12282355879) (lf 9372081008709192351820) (lf 12282355879) (lf 12282355879)) (node (lf 125908377247941) (lf 945832894541742092) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676901) (lf 945847188192903206) (lf 15906676901) (lf 15906676901)) (lf 3457353)) (node (node (lf 11879702699) (lf 945846087204503585) (lf 11879702699) (lf 11879702699)) (node (lf 8707854109071898132620) (lf 1107963581578133518) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175177937) (lf 9002920932959310135346) (lf 16175177937) (lf 16175177937)) (lf 7600743184681767469072))) (node (node (node (lf 43433863667727) (lf 9372026945722454507560) (lf 43433863667727) (lf 43433863667727)) (node (lf 135802505322675) (lf 9076437670186895654920) (lf 135802505322675) (lf 135802505322675)) (node (lf 65426780905495) (lf 801723204023762966) (lf 65426780905495) (lf 65426780905495)) (lf 139105067032763)) (node (node (lf 119859250970779) (lf 7527109351664846848054) (lf 119859250970779) (lf 119859250970779)) (node (lf 1548475) (lf 675616916899020812) (lf 1548475) (lf 1548475)) (node (lf 14832853205) (lf 765702103586127908) (lf 14832853205) (lf 14832853205)) (lf 3326231)) (node (node (lf 792726454291169416) (lf 9372063014101892137072) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 57729259970569) (lf 675618014128947214) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642281) (lf 882798990151155754) (lf 66528037642281) (lf 66528037642281)) (lf 3375457)) (node (node (lf 7583703081) (lf 141298653528106) (lf 7583703081) (lf 7583703081)) (node (lf 5436465169) (lf 9224470993237368012814) (lf 5436465169) (lf 5436465169)) (node (lf 68727597867093) (lf 945863679390826564) (lf 68727597867093) (lf 68727597867093)) (lf 7822194189957278826520))) (node (node (node (lf 114910844559501) (lf 8043618180232095678508) (lf 114910844559501) (lf 114910844559501)) (node (lf 8120639513) (lf 747672309632122888) (lf 8120639513) (lf 8120639513)) (node (lf 8120901719) (lf 738675005982015514) (lf 8120901719) (lf 8120901719)) (lf 114852675792886373586534460)) (node (node (lf 86441664369572614550798358) (lf 7527172404258653405242) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 17114325179) (lf 7748380185467472363532) (lf 17114325179) (lf 17114325179)) (node (lf 6375989279) (lf 9076707901557701165092) (lf 6375989279) (lf 6375989279)) (lf 3522857)) (node (node (lf 24741897609229) (lf 1157560353560641548) (lf 24741897609229) (lf 24741897609229)) (node (lf 129206509478091) (lf 8707601871202370748430) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129722466349) (lf 909820590197129258) (lf 62129722466349) (lf 62129722466349)) (lf 3539313)) (node (node (lf 168229171806259) (lf 1157554859760517188) (lf 168229171806259) (lf 168229171806259)) (node (lf 1728595) (lf 7231889370199221420052) (lf 1728595) (lf 1728595)) (node (lf 9298276040563618513108) (lf 1126010965704917062) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 7896044216647034552344))))) (node (node (node (node (node (lf 1237135) (lf 9371846792941266337816) (lf 1237135) (lf 1237135)) (node (lf 102266796671155) (lf 111055641034785) (lf 102266796671155) (lf 102266796671155)) (node (lf 120410953392339) (lf 9002776801278559600660) (lf 120410953392339) (lf 120410953392339)) (node (lf 9298276040562678857908) (lf 1126015363751493702) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 46732801155093) (lf 8043681230626878980140) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416622761) (lf 765686708141637640) (lf 12416622761) (lf 12416622761)) (node (lf 8120901657) (lf 747682205236772890) (lf 8120901657) (lf 8120901657)) (lf 9445872513900345000124)) (node (node (lf 999886538786652302) (lf 9371846811632964010042) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 17114325167) (lf 7231889365801174908940) (lf 17114325167) (lf 17114325167)) (node (lf 14967038159) (lf 1107975676206317604) (lf 14967038159) (lf 14967038159)) (lf 3162419)) (node (node (lf 90673421238059478307602444) (lf 1157554856136638478) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 128657491853515) (lf 7453232281387094294542) (lf 128657491853515) (lf 128657491853515)) (node (lf 130307900154029) (lf 8707809052178392956970) (lf 130307900154029) (lf 130307900154029)) (lf 3309941))) (node (node (node (lf 110511187435657) (lf 7527055300772736909352) (lf 110511187435657) (lf 110511187435657)) (node (lf 134702859460787) (lf 1157560358258262098) (lf 134702859460787) (lf 134702859460787)) (node (lf 102762974726248130400518164) (lf 1125981278890934292) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1117028513516011702) (lf 1098993765584797778) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 10671562903) (lf 9372026947921477763116) (lf 10671562903) (lf 10671562903)) (node (lf 138001394393267) (lf 9002893888271801679880) (lf 138001394393267) (lf 138001394393267)) (node (lf 67626072694811) (lf 882790194058133530) (lf 67626072694811) (lf 67626072694811)) (lf 1056889)) (node (node (lf 98967590600869) (lf 9150539933640156676168) (lf 98967590600869) (lf 98967590600869)) (node (lf 2105529) (lf 9002893890470824935436) (lf 2105529) (lf 2105529)) (node (lf 2105565) (lf 9076680881059448520742) (lf 2105565) (lf 2105565)) (lf 3178821)) (node (node (lf 130304812884109) (lf 1157559254720086038) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306960629963) (lf 7453367389375915655182) (lf 130306960629963) (lf 130306960629963)) (node (lf 16174932143) (lf 9076680887656518287410) (lf 16174932143) (lf 16174932143)) (lf 3342715))) (node (node (node (lf 11611021453) (lf 7896125290236420390952) (lf 11611021453) (lf 11611021453)) (node (lf 30239992635415) (lf 7748263089678137262088) (lf 30239992635415) (lf 30239992635415)) (node (lf 9003002018649834406036) (lf 9076545764274534137878) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2056315)) (node (node (lf 972878684850667668) (lf 7896125296833490157620) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 9224227824150619963546) (lf 7453124193896525578252) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138003407790235) (lf 6272640672762163413028) (lf 138003407790235) (lf 138003407790235)) (lf 3293449)) (node (node (lf 31338833158153) (lf 9372026969911710318676) (lf 31338833158153) (lf 31338833158153)) (node (lf 125358554316997) (lf 9076897039547911536652) (lf 125358554316997) (lf 125358554316997)) (node (lf 974953) (lf 1107976775717945382) (lf 974953) (lf 974953)) (lf 3457359)) (node (node (lf 105015105904783) (lf 141298384814118) (lf 105015105904783) (lf 105015105904783)) (node (lf 12322848423588720623630) (lf 9076707889463073259534) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 16846332147) (lf 9076743938051301589042) (lf 16846332147) (lf 16846332147)) (lf 9298122862643030704144))) (node (node (node (lf 13892837519) (lf 7527082324569524437036) (lf 13892837519) (lf 13892837519)) (node (lf 7010591510958326464662) (lf 9002677715489687502856) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122609976631447) (lf 882787997316579350) (lf 122609976631447) (lf 122609976631447)) (lf 9372081034555501134010)) (node (node (lf 14832328845) (lf 7896107283534492270646) (lf 14832328845) (lf 14832328845)) (node (lf 1548461) (lf 693631313126834188) (lf 1548461) (lf 1548461)) (node (lf 16980353237) (lf 9002812838871671652388) (lf 16980353237) (lf 16980353237)) (lf 3522841)) (node (node (lf 32438747504683) (lf 1157518571849728008) (lf 32438747504683) (lf 32438747504683)) (node (lf 118761216090308) (lf 9224047654872394416142) (lf 118761216090308) (lf 118761216090308)) (node (lf 15906726091) (lf 9002893906963499352106) (lf 15906726091) (lf 15906726091)) (lf 3514795)) (node (node (lf 16174686383) (lf 141299190399026) (lf 16174686383) (lf 16174686383)) (node (lf 7583965201) (lf 6125012668180596998164) (lf 7583965201) (lf 7583965201)) (node (lf 1675407238955171892) (lf 1126007667170000964) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 7379508360984463310872)))) (node (node (node (node (lf 1122313) (lf 9372080980121890029592) (lf 1122313) (lf 1122313)) (node (lf 1482805) (lf 17247830086) (lf 1482805) (lf 1482805)) (node (lf 133055538430163) (lf 7453286327881157722132) (lf 133055538430163) (lf 133055538430163)) (node (lf 8121147447) (lf 137447141605446) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295441557) (lf 7896125292435443646508) (lf 14295441557) (lf 14295441557)) (node (lf 16711622825) (lf 8707628889501600137224) (lf 16711622825) (lf 16711622825)) (node (lf 14564384921) (lf 8707610884998695272474) (lf 14564384921) (lf 14564384921)) (lf 14093889002893577273406)) (node (node (lf 270367) (lf 8043744288718243676218) (lf 270367) (lf 270367)) (node (lf 516153) (lf 765688909446594572) (lf 516153) (lf 516153)) (node (lf 14966972575) (lf 7453250308979743342630) (lf 14966972575) (lf 14966972575)) (lf 3326259)) (node (node (lf 103915460059301) (lf 1157560353694859278) (lf 103915460059301) (lf 103915460059301)) (node (lf 42336231399437) (lf 765690006676520974) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104396091565) (lf 1098971775352242218) (lf 139104396091565) (lf 139104396091565)) (lf 3408249))) (node (node (node (lf 122893) (lf 9371756729744811786280) (lf 122893) (lf 122893)) (node (lf 101716973625493) (lf 141304022384744) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510330785989) (lf 1098959680724336660) (lf 121510330785989) (lf 121510330785989)) (lf 66528440393833)) (node (node (lf 14429708439) (lf 7600959373956556062766) (lf 14429708439) (lf 14429708439)) (node (lf 105015911276715) (lf 1098953083654291464) (lf 105015911276715) (lf 105015911276715)) (node (lf 138003542139091) (lf 909811792090808346) (lf 138003542139091) (lf 138003542139091)) (lf 2105593)) (node (node (lf 125356406571173) (lf 9372026963314640552008) (lf 125356406571173) (lf 125356406571173)) (node (lf 46734412161093) (lf 1062926485121712140) (lf 46734412161093) (lf 46734412161093)) (node (lf 1153043565163249872) (lf 1062940778772873254) (lf 1153043565163249872) (lf 1153043565163249872)) (lf 3293509)) (node (node (lf 8707709976289488486540) (lf 1157536165243994138) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724033677) (lf 9076680867865308987406) (lf 114912724033677) (lf 114912724033677)) (node (lf 131957100495022) (lf 97863514767410) (lf 131957100495022) (lf 131957100495022)) (lf 3359103))) (node (node (node (lf 112161729937549) (lf 8043735271623384268840) (lf 112161729937549) (lf 112161729937549)) (node (lf 101717107957927) (lf 6272532570977943535624) (lf 101717107957927) (lf 101717107957927)) (node (lf 1761367) (lf 765694407004733462) (lf 1761367) (lf 1761367)) (lf 69827243499579)) (node (node (lf 3959676955) (lf 8043744285419708792884) (lf 3959676955) (lf 3959676955)) (node (lf 4094124077) (lf 9076437672385918910476) (lf 4094124077) (lf 4094124077)) (node (lf 9224362949183415074970) (lf 747687705076613156) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3457297)) (node (node (lf 97318121824421) (lf 9371927891819419615318) (lf 97318121824421) (lf 97318121824421)) (node (lf 1468220762757857351) (lf 7748299121773691174926) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 974887) (lf 801734196858339370) (lf 974887) (lf 974887)) (lf 3277139)) (node (node (lf 12819226767) (lf 1157560355305472038) (lf 12819226767) (lf 12819226767)) (node (lf 14966972619) (lf 1062927584633618446) (lf 14966972619) (lf 14966972619)) (node (lf 16577880275) (lf 1125997771565629490) (lf 16577880275) (lf 16577880275)) (lf 6420178589958019465240))) (node (node (node (lf 82209907356971112272592904) (lf 7379517379178834346028) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 3825655861) (lf 693629114103578632) (lf 3825655861) (lf 3825655861)) (node (lf 9076798002144061571222) (lf 82470351978518) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 9372076526007534436538)) (node (node (lf 120958896783508) (lf 9371900852629469298742) (lf 120958896783508) (lf 120958896783508)) (node (lf 4228341807) (lf 738667309400621068) (lf 4228341807) (lf 4228341807)) (node (lf 2072797) (lf 909817289648947236) (lf 2072797) (lf 2072797)) (lf 3260709)) (node (node (lf 129205167038635) (lf 1157554855733985288) (lf 129205167038635) (lf 129205167038635)) (node (lf 118761216090248) (lf 6567734522651896659982) (lf 118761216090248) (lf 118761216090248)) (node (lf 1925291) (lf 945849385739665450) (lf 1925291) (lf 1925291)) (lf 3260781)) (node (node (lf 11879653521) (lf 1157560356110778418) (lf 11879653521) (lf 11879653521)) (node (lf 14027448465) (lf 6125057704176870785044) (lf 14027448465) (lf 14027448465)) (node (lf 134706483601589) (lf 1098986069003403332) (lf 134706483601589) (lf 134706483601589)) (lf 9371756720948718764056)))) (node (node (node (node (lf 40134926082057) (lf 9371864810638310735902) (lf 40134926082057) (lf 40134926082057)) (node (lf 64324987297813) (lf 141304022384710) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135158341) (lf 9076599806370551054356) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986667575) (lf 1126034055449444422) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237015) (lf 8043735273822407524396) (lf 1237015) (lf 1237015)) (node (lf 32439015923739) (lf 7231925392399170682888) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711885001) (lf 7231889373497756303386) (lf 16711885001) (lf 16711885001)) (lf 140204578693311)) (node (node (lf 29140078370853) (lf 9298140900131284402234) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564861) (lf 7453286323483111211020) (lf 1564861) (lf 1564861)) (node (lf 663585) (lf 9076563787469136674854) (lf 663585) (lf 663585)) (lf 3391803)) (node (node (lf 130304812884139) (lf 141297177133076) (lf 130304812884139) (lf 130304812884139)) (node (lf 100344827939107644646129676) (lf 8707628892800135020558) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104127393965) (lf 9076861027243566923818) (lf 139104127393965) (lf 139104127393965)) (lf 3506553))) (node (node (node (lf 221199) (lf 9371765736944066543656) (lf 221199) (lf 221199)) (node (lf 134702322458773) (lf 1157560360539963508) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704738771141) (lf 693636810684973078) (lf 134704738771141) (lf 134704738771141)) (lf 136905775554777)) (node (node (lf 48929945329673) (lf 7379517383576880857140) (lf 48929945329673) (lf 48929945329673)) (node (lf 138001528610971) (lf 9002956938666584981512) (lf 138001528610971) (lf 138001528610971)) (node (lf 122610245066955) (lf 1098962979258941466) (lf 122610245066955) (lf 122610245066955)) (lf 3350935)) (node (node (lf 100617059377319) (lf 8855401037858544992332) (lf 100617059377319) (lf 100617059377319)) (node (lf 178126521466949) (lf 909804097522712588) (lf 178126521466949) (lf 178126521466949)) (node (lf 16242262244) (lf 7748542329347709157414) (lf 16242262244) (lf 16242262244)) (lf 3293511)) (node (node (lf 25841409253391) (lf 801730896981164065) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707854109071898132676) (lf 78072305467406) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13577380161132188794928) (lf 7748542335944778924082) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3539327))) (node (node (node (lf 43432789811215) (lf 9371909852132142661672) (lf 43432789811215) (lf 43432789811215)) (node (lf 135802102669463) (lf 639585920856735752) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426781003847) (lf 801723201742061590) (lf 65426781003847) (lf 65426781003847)) (lf 140204713140467)) (node (node (lf 14698143899) (lf 9372062981116543303732) (lf 14698143899) (lf 14698143899)) (node (lf 8389107757) (lf 6272568601973985820684) (lf 8389107757) (lf 8389107757)) (node (lf 6241820749) (lf 6567806592340562624548) (lf 6241820749) (lf 6241820749)) (lf 3326229)) (node (node (lf 101716168319113) (lf 9372026973210245202010) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259987013) (lf 5682272792713718054926) (lf 57729259987013) (lf 57729259987013)) (node (lf 8121032745) (lf 8707664936990316838954) (lf 8121032745) (lf 8121032745)) (lf 3424597)) (node (node (lf 3288702993) (lf 141298653249578) (lf 3288702993) (lf 3288702993)) (node (lf 5436465229) (lf 9003074035555431710734) (lf 5436465229) (lf 5436465229)) (node (lf 16309182643) (lf 9224471013028577312818) (lf 16309182643) (lf 16309182643)) (lf 7895963151853741735960))) (node (node (node (lf 97316511015053) (lf 9371765739143089799212) (lf 97316511015053) (lf 97316511015053)) (node (lf 3825639449) (lf 738665112659066888) (lf 3825639449) (lf 3825639449)) (node (lf 1777753) (lf 1107967979624923158) (lf 1777753) (lf 1777753)) (lf 68727732019261)) (node (node (lf 34636696870927) (lf 9372026953419035902006) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819325111) (lf 7231871351402665394188) (lf 12819325111) (lf 12819325111)) (node (lf 6376087583) (lf 1098968476817080356) (lf 6376087583) (lf 6376087583)) (lf 3211559)) (node (node (lf 128655344124075) (lf 141296640262156) (lf 128655344124075) (lf 128655344124075)) (node (lf 6107537483) (lf 6272631653468280750094) (lf 6107537483) (lf 6107537483)) (node (lf 1941613) (lf 1107978974740922410) (lf 1941613) (lf 1941613)) (lf 3441009)) (node (node (lf 32439284441139) (lf 945863682545041476) (lf 32439284441139) (lf 32439284441139)) (node (lf 16174948553) (lf 747678908983590932) (lf 16174948553) (lf 16174948553)) (node (lf 139104664461525) (lf 111057654333510) (lf 139104664461525) (lf 139104664461525)) (lf 8043600154838469885976)))) (node (node (node (node (lf 13490069641) (lf 9372062969021915398174) (lf 13490069641) (lf 13490069641)) (node (lf 101716973740181) (lf 141301337882706) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327672045589) (lf 81370840350740) (lf 64327672045589) (lf 64327672045589)) (node (lf 140204310421687) (lf 1098989367538286666) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 47832447049751) (lf 9298122878036193493036) (lf 47832447049751) (lf 47832447049751)) (node (lf 94902964506261946789871642) (lf 8707664918298619166728) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1794139) (lf 9076563780872066908186) (lf 1794139) (lf 1794139)) (lf 17114587327)) (node (node (lf 99517413531813) (lf 9372062984415078187066) (lf 99517413531813) (lf 99517413531813)) (node (lf 1548473) (lf 9002812825677532119052) (lf 1548473) (lf 1548473)) (node (lf 1827025) (lf 8707664934791293583398) (lf 1827025) (lf 1827025)) (lf 3440961)) (node (node (lf 130304007577741) (lf 1157536164975558678) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082829) (lf 801718803695550478) (lf 114912724082829) (lf 114912724082829)) (node (lf 9298240007368015970476) (lf 882803388197666866) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3219847))) (node (node (node (lf 614427) (lf 8043681228427855724584) (lf 614427) (lf 614427)) (node (lf 9002839869819446395028) (lf 6124949611188743929864) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510330671253) (lf 738672809240461334) (lf 121510330671253) (lf 121510330671253)) (lf 1153058410315284664)) (node (node (lf 84122774184073) (lf 9371783757939645825076) (lf 84122774184073) (lf 84122774184073)) (node (lf 138001260044443) (lf 6124958620587021942796) (lf 138001260044443) (lf 138001260044443)) (node (lf 138003676356763) (lf 945840591123136538) (lf 138003676356763) (lf 138003676356763)) (lf 3514795)) (node (node (lf 100067236446375) (lf 9372026966613175435342) (lf 100067236446375) (lf 100067236446375)) (node (lf 1026937276964864197) (lf 9002956940865608237068) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 16443547845) (lf 9076743931454231822374) (lf 16443547845) (lf 16443547845)) (lf 3539273)) (node (node (lf 11879702695) (lf 141298250874916) (lf 11879702695) (lf 11879702695)) (node (lf 8707854107422429315212) (lf 1125977980356050958) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175177905) (lf 9076707909254282559538) (lf 16175177905) (lf 16175177905)) (lf 7379481334988652527632))) (node (node (node (lf 11745239183) (lf 9298275998224501112872) (lf 11745239183) (lf 11745239183)) (node (lf 135801968418983) (lf 9224011622776840503304) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804250415315) (lf 8707664925995200561174) (lf 135804250415315) (lf 135804250415315)) (lf 140204578857179)) (node (node (lf 10403094669) (lf 7822257256844736544822) (lf 10403094669) (lf 10403094669)) (node (lf 16980091067) (lf 9002686724887965515788) (lf 16980091067) (lf 16980091067)) (node (lf 14832853197) (lf 9076563786369625047076) (lf 14832853197) (lf 14832853197)) (lf 3408153)) (node (node (lf 828755251310133384) (lf 9372081028500401651824) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 99135754527527676485877768) (lf 7453160223793056235534) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 62129453998121) (lf 7453367404769078444074) (lf 62129453998121) (lf 62129453998121)) (lf 3408225)) (node (node (lf 7583703057) (lf 1157554858015686698) (lf 7583703057) (lf 7583703057)) (node (lf 5436448841) (lf 6124994653782087483412) (lf 5436448841) (lf 5436448841)) (node (lf 68727597867061) (lf 107759119417412) (lf 68727597867061) (lf 68727597867061)) (lf 7895981166252251250712))) (node (node (node (lf 936845489248256140) (lf 8855274919476792344620) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 12416639157) (lf 747672311913824264) (lf 12416639157) (lf 12416639157)) (node (lf 8120901717) (lf 9076536759274302636058) (lf 8120901717) (lf 8120901717)) (lf 139105067245805)) (node (node (lf 86441664369572614550798350) (lf 7896107285733515526202) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12819292335) (lf 747674510937079820) (lf 12819292335) (lf 12819292335)) (node (lf 14967070935) (lf 945846088681275428) (lf 14967070935) (lf 14967070935)) (lf 3162411)) (node (node (lf 59926403964965) (lf 1157507577135939598) (lf 59926403964965) (lf 59926403964965)) (node (lf 129207314784459) (lf 9076536752677232869390) (lf 129207314784459) (lf 129207314784459)) (node (lf 68726792233005) (lf 9002920928561263624234) (lf 68726792233005) (lf 68726792233005)) (lf 3178869)) (node (node (lf 102816619602099) (lf 1098986069003108385) (lf 102816619602099) (lf 102816619602099)) (node (lf 50033618231379) (lf 765693305211404308) (lf 50033618231379) (lf 50033618231379)) (node (lf 9298276040563618513076) (lf 115455700910150) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 9371783742546483036184))))))
set_option maxRecDepth 524288 in
private def p27339 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcec76e86fb809a0f022a9c6ab0d6223dc35688fb0af621dc35788f90a560c9c13d827d04f23b9441b87f91172056400580c8867725b435586af11f223bc23f86ad11f6177435186350f2a1af437d87910d761b3435888f71dd215e4476857b10ee1024296852706520c8c7718553078206cc19d811514560534303811f106d154e021804b0f82044c2a94ee9881228a2772c27b04fa20dc01587f89dc707740ef883700521f0276ec4090d561ac447b86ad11f60ce435fc8ed0af228a22a9c3e700e5102635686ab11f6102429d852b0a72149c35788f90aa628ac2ee88ef089a177c77144098ac61aac35788f90d621ab429585270b32102435f847f0906121c47788eb0ff20ce404784448d7f1ab435586af11f223ec76e86bf0bba177c4778ee3812622e235fcedd010a1ac435685630b32166c2a985770d561abc47c88f70d463b8c31a878f0f221e5c35c86bb0d7e1ea43bb86e51dca1fe408880bd001e3b9c3e081df07ce16ea772c6ad0d5623ec351808f011a23bc45c84d905aa19f2771c27d04f21fe404688b89dbb1ac435685630b32166c744c5270646013407944098d621ab42b185990b36154c2bb86ab0d5e23e447b86a30a4e0c8c744883704f6077420480851dba3b8c31a87910d761ddc2dd83e70f82012c0794ee38812021435586af11f2121c76787f89dbb102404285630d5a1aac35788f911f60c9c19185db0bbe22e476e823c88131aac35788f91d1220dc13d83fd0d621ab42b185990b36154c47d86a30a560c9c77288ef1dc63ba420486350bbe22e4775896d1dce1f0400887f91ddb02440654ee78a5a0ca47734eeb8d561ac447b81dd0d5e23e413d85530aee1a8c007814d0df21bec35d86bd0eee1b8c2dd851707c60f9c05e88eb0f82009c3fc44098d461ab435588fb0d5e23e42a983fd1d1220dc13d8ee511de158c23e88f3081214da774c6ab0d6223dc0ee86af11f209ec35685630b32166c2a985770d4614b419487910f2a1aec35e87770df616ec0a683e7001e1f04773c04b01053b962ee847f09b218d474ec4251d3a1e3a771c6b10d5a158c2cc838b0b3605e42a986ab0d5e23e447d88ef132e10d42198a2b13f6177c770c3371dbf1cc435b811c9d13158c76c8e889db71bc4397c75b0e5d3a2635586b10d5a158c2cd83271db622e47448edd8bae14da76dc6ab0d5e23e4356855311f6177c5154ed98b9214da2a9c6ab0d5e23e4358855311ed3b5e4f389dd053228ba76ac5350a621abc35682370bfd3b4e00380c89da3175c1064ecf8a560c9c063800301953b362ea82bd04193b2e299820c9c6715042e58e329d931ac435685630b311b163ce86c49d8f0ca418e800b000e0742762c21702393b0e25184028ab3156419a4ec18ade16aa75fc6b10d5a15a42cc4ebd8d621aac29885aa82b307a408f81589d4714843558ea282170c74290810a9d7717441064eb981ba03ba348c5190d221e7c3ae4eb189c63ac275bc44101293ad62a1812c8f9f1754104405980b2015c3e74eb383c206ba758c5010a5d20561f585011d562054297837b1d5f12441a345c38d620fdc2e14ead8d62170a755c4dd09be0d1a3f0c37b07a91f4e3e980550fc13aa638e83149d4f11641a748af834204ba40ac3eb07a9204640a805900ae204240ac81500aa22ba3d7c7af06293a9608f81629d470f542b685ac9d43174410547698d821da274cc2f51d31222635d879088f3134c23c4453910a2224353845288f313c423c421985da086274fc4ed009a03c223cc47907fe1464211875f1d3b1eac3aa47658d7e1d9428c4e9b8a3a0f5274cc26f0c2a0c5434887af8e361e7e3d887ae8db31e7c36c4219859a09bc0fb831504321c443d5871c9d2f0a6c6a64e958aca1672749c543025d3a460f482e1023e06a2747c2db04153a36064852b06553a2e2e685369d13047c170823a9cf3159473c4e87839a1a542d94e8589d61a2a741c6950b593a0634a86669cff15c429b4e7d85ee0b0273dc22f02a204b2727c4051c9e1b6273cc53b0a6d39de24c80c89ceb15cc29b4e678b9a399a739c5750a6d39c62a18e6f8ade14da22ac5750711114e22a84530a3139b63d887149cd715b41c44e698ade0aec0bb4e678a8639962b585369cc71a4c3154e618d2615ac2d546918d4a1a4272fc433081d39762e784109cb71eac3ba474d8e9a1e863c587a09cb3150429b4e578ba214da3a8c5d104111ad620187510bce1ad43c3476b8f3a1daa72ac543045204ba729c237025d38fe09886b10d5a1aac194831d0ad638fc2ea8667057616ac2d6806903a11cde3ad87369c7f15ac09886af0d5a1aac72985cd0cca199c71f86230c4a127c149844f048a39547228551141939562a889e49ca7153c2a58a2c9ca3174c29b4e4f8f3e1d2a379c7270f3a1c1a35bc6b70de539361d283469c9738c43a44e478d621ab472346d18f3a1b42724c1fb1c86100a4bcc75b0ea1011602289788e9f1dcc3a74e478326166a722c40503fa390e3a8875b0e19390651b8417140938fe35786ab064e0c74311862508d2099a71ec247135138ee38386eb8f3a1baa71cc21303f538de35786ad086a17f2385c7730e1538d600f80809c671abc356822b0bfd1d0619987411c631e7439347358f3e1cd2380c78b0e0138be311826108d91bde3cf86f69c5b1ac435581c50b59) (q (ReplayFast.packedGroup 6 0x17be10888c888fb077435586af12761ab449e86b11272224c2bd8a290ab61574490896b1095061e0ee86ab0d5e24ec356893d0d6224e40c3884b0aba11f4774889288fb1abc355893b0d6224e40c3884b0aba11f40c887c51c6617bc4f389dd0d560c8c18e8a2f05860a6448545ef8d5e1aac49d86b11272061c425855d0f8a1f042f781251cc91f163e081250d5e1aac49d86b11272061c425855d03ba1ab449e832706461f142ee8935145219cc517856b0a6e1754049823c91ef1aac35885ac8f8b1abc355893b0d6224e40c388f88f831abc355893b0d6224e40c3884b0aba1ab449e88c9025a177c2a08a2a830f11f402181150d561abc49d86ad127a1ac449c86a312d6248424183e30ab6061c449811f024223241a185df05aa09e431a878f0d721c4410d8085145616ee35786ad0a56149c2ff86010b9211120c3c1d90af60b5c0c385bb1cb61c1233bc007010111f608a81dd0d5e1aac49d86b11272149c194832308fa156c2ae8921109619dc3e287c1022623dc0d7811f119203cc35786ab127609e4356893d05aa1ac449c855d1096156c490808504361c4435c86df1d12003c0158809090e02f2744c329064e0584716c56f1c5925ae296852b12d300941b748f78f821aac358893903ba1ab449e85270646224c2bd8a310a82394c07947c18d561abc49d86ad127a149c19185df0bba232449a809301e519de29683290052020a23ec1dd0d5e1aac49d86ad127a1ac449c8a290af6224c23e8541024a28ac2ef88c888fb0c8c0ee83290d561ac449c86ad127a28a42bd8893035e11f45158673145e15cc73a85cd145a153c71689c888fb0c8c0ee83290d561ac449c86ad127a28a42bd8893035e15bc29b85db0d561ab449e81dd14520454357893b0a4e0c8c2e385c9145e17bc33b88c90c0211f422080f288fb104c13c8a1f0d4614ac293844513f6021419b821b0e4e1c4435986b90e921e3c200847d0c6917be2e48a1f0d5608dc4cb85ef1dba24d420c89fa83bb1abc355893b0d6224e4356832906460c742cf81dd11ee1f0429c85991d7e15940d48e911c66212c161855d1dae242a3e0c8f7041e077435686b10b3e05e435586af127624f449c852d0a560ca419187c10bba25a40d48ebf0a7625ac2ad8367124125ae4df8ee113f525a635688f70d62167c0928ec88f8323dc0ee86ad0d62167c35586af127624e43e0811f11f3212c2ae8a2a91ef077435686b10d561abc49d893d1272232435f85df0f8214f4764483780da00244c447c18d5a1ac42cf817906520c8c0d489c11d7e14ec5158a010ab615743bbc3330eeb3b6c08c46bf8d621abc35685390bfe14d42cc41dd83ba14e476441dd8d5a1ac42cf81a503ba168c35586af127624e4515855b0aba2484012884a8b471abc355893b0d5a24f419383230bb6177c2ee86bf1191077635786ab12761ab449e81dd0bbe168c46441dd8d5a1ac42cf81a50d5e1aac49d893906520c9c0b1884b0aba28ac29c85990a6a17fc35686b10b3e011c35786ab12761ac449c855d03ba09ec2bb86a30a560c9c3e283e70b761ddc35d87910c6a11fc24389351dda202235fc243012624d22d1c6ab0d5a24f4357893b0bba24d419386b10b3e069419185db0d7d167e2d185310b3d1cee4b5896906ae25b2303c63506c21e543bd873c8c03181c29986008df71744312440980120cee1948327000205820a6c6b10d5e1ab435586a30a56149c47d88f711f20cec47583e30906156c77186fb1dd61fe4088827d029a21dc0ec857b0b761ddc35d86e10e76102405e883706c1102620480430d563bac3fc833b11d614b4194800f0026020c3e044098d561ac447b833b11d60f8c35788f90ab61ab447d814d10ee15ec35181d90b761dd435c87050df6102451885df11720b5c77183270646061c08a86bf8126090a0a6c6ab0d6223dc35788f9067623ac2ad84090d5a23ec0a686be906f0cb4042844c829b013477786ab0d5e23e435688fb1d12177c45c8eeb0ff209f435888f7067623ac2ad848307c61024296852706520c8c1e081b3065a045408f8361106e1cfc0ee814d0dfb1b0437e4e898d561abc47c8eeb0ff209f437d86b111ee0cec475855b09060f8c20486ad11f61a8c2968527146218d42bc879511da1af439e8eef06c23a2419683c09ddf1aac77587f9067623ac00780131dce1f02775cee3011e3b3a774c57b14513a2602186ab0d6223dc35788f9067623ac2ad848307c61a8c13e86350f221aec08886cd008e1f040ef80728df71aac35888f70d5e23e419d88eb0ab6102435688fb0a5a149c514857b0af221dc47686fb0d561ac447b86ad11f6102435788f9067623ac2ad8a290af223b42bd88771dc611047444ee58a4e0c8c0794ee38d561ac447b86af11f20cec475855b0d5a23ec47785dd1dc60d1429f8a2a9dc71aac47785270a5a102435586ad11f61ac447b833b11d63b8c47683c10d5e23e42ad8a290af6013443b4ee38af20cbc4fe4edd8a7e0d1a19dc33b001e25be296852b06dd154e02f80610b610cee20486ab0d5e23e435888f70d5a23ec296852b06520c9c19d855d106e154c4b7837102c615ec2bc854310ee23b408f83391172181c2ef89708aa71aac35888f70d5e23e419d855d004a20da19dc4090d561ac447b86ad11f614b42938ee90af615e443b88ed0aa6) (ReplayFast.packedGroup 6 0xda43558043009a01244038161127224f43e183e7022611fc2ee86b10d5609f405f806f00e2004c0ef892e817f044c26c86af0d4614ac29086cb0d9a1b3c35c86bb0d7a1d543d486e10ec6109433e80bd01720ff416b801308da114a030c0270aaa136435886af0d56257405f80fd101a12041ed806100860eac026804901be22ac3e581d906761abc35586a30a5a148408583d5103e250427e80570a3201c4211876280c30f6c35786ab0d4614b4293832906460ee40788567019a0cec030807f071225043e580d701b2207c48f84fd00ae0bc428c80ff061a1d72030c6ab0d5e1ac44ae86a30a420c741bd895900c21f2c0ef85b70ef21af43b1851909e213dc4a9881f015e043219dc00100120cec43040618a5a0ca403043db8d561abc358895d0a5a0ca41ed83e70c6a25043e583ab00c3018403f44278a321b843c9876081fb009c07e44238d7a1b3a053c52b0a420c9c18e80a701920c46000810c81fb1abc35589a5011a235c2f08a13140214b429580fd00460da207ec6af0d5624c41ab8a2a817f1abc3558111101a269404689630bc2235a013c55508261abc355852d065214ec1da8345062202fc0888113101a1f2c0138082817f1abc3558311082614ec1a2852b064e03f4240880d017e008c06440bf8a5a14ac05f836e861b1ec437440fd8d5e1aac18886b112ba15541d1832d09b20214351852d0a420c3407e842708461462213c55507460c441da8527064603c435786ab0d6214b4290842712b2035c40f84fd12820f542b184a180d216b2213c6af0d5614b429084f309ee250440f806707a9108e1ed83e712821f2c1ea8063061f158c2d640fd89b2021435786ab0d4614ac29385210eba1d7c3b086c30d721aec37487550f521b8421384230cf617841fe864711ae13244ac864d094e128c1ff84a1123e26bc4a980d508da023440f8097101a03f418780b8861b1abc35584d90d4614ac2908323061a0b4416b891f11563a7c06680d901aa256440f84f70c6a146423c875d0ebe254c36186b90dd21d5407e8423012e0ff423646358d561abc358895d0a5a14841ed83e712821f2c03083d486230cb426c80850d46177423f84270eaa1d5c35c86bb0f1e1eb433e83110c6a151c318455588263a247488239030e15542ee8e6d9426152451545558a5a14ac1b386af0d5639b4498855513f53a4611c818708261ac435786ab0a5a14ac4ae85dd1d1228041978367125d3a2629d83469cdb1abc355852d0a560cb41978367126128862008e4303f1287635786ad046e15042ff493b8e760d7449d49219422288422b8a328afb1ac435686ab124215f44af49ef8d5e1ab42e5822d0bfd206e2b0885c8d7f150409642399036269447c8239126a061c19483270d7e27bc11b816290371ac435685390b3214d444446bf91f208e44d28807126a061c35886af0d5a14b4295852106520c9c18e86bf0c0210d44f7816302c204e409d8ed50a82002c00485371d460534236810d0b8a0e1440d8a33140a0e3450e49ef8a5a14ac1b886ab127221842bc893d145227a62ae8840934b1abc356808f011a1802403c52d0a560dc435886af0d56202c406893d100d005600a896c90371ac435589e91036254404c89a493d31ac435786ab0c2202744ae89a58af2269249ac6ad0d561abc4b086b112be14b42958369127a24ca11cc1870d5e1aac2958521064e0c74002800313de14cc29c8e5b04ce05343128239126a11cc4e7423984721ac435786ab13d215e44ae4e5b8d5e1ab4355852b0a420c9c18e822d0412180413584351c7b11b431149e98006001435886af0d5614ac2908327063a099c11c814d0c4a15e449a847313d127be0018005030e1ac435786ad0d5614ac2908327063a222429a85c50b92172c2cc846b04d608e40a68935139e15e44ae89e98c2225424e7c6af0d5a1aac4b0861112a9222635786ad0bfe024c2fe43558d5a1aac290831d021a208435789610d4614b42958367130a27ec50789a3126603ec1aa85190c6a22243b0457d8afa22b2490c6b10d5624824e5c329064e0c8c18e800500163a3249ec55b0e7627ec49dc359141d2186357852b0a5a0da43558931101a218400b873a92731ac435786ab12ba202c42e892f0ac2005c4b6493593de38f44e749218af215fc45348f988823b7240bc5a30665202619b85a39db6046a23ec40701b908e64f48327063a001400189cb04ce26940eec2470299061e49a86af0d5624ec358893911f2212c2ae8997030e26fc76788090472268c0ee80b5000225b211cc003001625b40a189c883bb1aac356893d06460774194818708fa06ac49a82390d5e24ec358893911f2212c2ae892113620ae448582d11d9e202424381f504f605943518521063a043440b85a305e218d414f8e6d0f1924860c386af0d5624ec358893911f2212c2ae89bf0a420c744904935830e1abc355893b0d6224e447c884b0aba26fc290831d1cb6248606689351392050c4b680030002248272dc18703ba11f43558323065206cc357893b0d6224e447c884b0aba38ce06f89b0926b1abc355893b0d6224e447c884b0aba26c4290831d00160024490c9a30212261407a88168bdf00444b642398d5e1aac49d86b1127223e4425855d13ce061c4df83270646265c11c85ee91f3061c19483270f8b058c3e0c00502b5))) (q (q (ReplayFast.packedGroup 6 0x9c012892f07ca0c9c0ad807303a2076a039c1150d561ac410d880b0222010c356895f02ca064445382d703ae061403987050f561b2a0edc6b10d5614b475185b08217009c358852d06520c9c204816102723a8c01386ab0d6216c435886ab06520c7409c8ec103a1009e10d802712de24e2013c6ab0d621f2442e81db0436202c00880270d5e257413e84870222010c356895f0d4614ac2938521064e0c8c18e800100060014016810d103a042c03986cd0d761b843c880bb0172026c04c860912a20534318846d04ce17742ef894711aa101c0ff8eb882171aac358852d0a5614841f083dd030e24fc1ea83a506cd009e35586af0d62257410d880b04fa121c02186ad12be0c8c042802706260b5c45380df1d3e011c0c387c907c2042a013c0850d561abc358895d0436202c13e848700861ab44af80270a26136c0c3804d0092229c3e481d70217042c0098011125e25ac42e410b822202f403986e10f261b32013c21b004e03de00080090a5a14ac194832702c20dbc49c40b98d621aac2958521064e0c74239826b12a202740a6402782161aac358821b101614b429585270a420c74086881d01ee02e404d895107aa11b4239893f0b9e182413c802705aa101c2198957076e061c1ba8a1b130215f402b80470f910b5635686ab0d62257c357895d128e177406f89b301ea2622013c0850d561abc358895d0436202c24381110d5a257c351857700de009c00782d5128d09e62968527047238dc29c853f076d02e604286ab0d5e1ac44ae821b101609f424381110d5a257c35185270a42267c05c82f10dbe176c35c87a90cf2191c06f84cd133612a44ab40f78d561ac4290810b063a043440e80850d5e257410d880b04fa121c08886a3061a09e44a8809b12fe02e437086bb0e3e037c02680491336229c3e480f703ae0c5213cc6ab0d62148404286af12ba086c405827d090e1a8c295846d08e60ff430482790bb610d43188e9d128d09e6290852b0d561ac410d880b063a043440e84730c1211b42e780850d5e257424381110d5a257c351852d05e202640a68279081e39ac751813d001a003c16ac1670bbe0b52186c6ab0d62148418e810d103a086c405823905e2026c4a882790ada0e1a178c6ab0d5e1ac44ae86ad12be269c177c5dd0bbe251c16ac09311a909e635586b10a420c74086881d0d5a257c357895d0a5611b420384c3128e17744d9898901ea269a085c0850d561abc358895d0436202c13e84870222010c351852d0a56148404b8003000e02e436f86e10d721aec3a1876101be042c40e82790a3213dc27e8957127e0f541bd8373030e0e54196836900e224ba13cc6ab0d6214b419480810f9214ac29083dd07ca0f8449f892f030e0f541d283688437023c10d424d8f3209343608712811f1ab435586b112be1abc4ae8ecf011e26944a385dd04f1086e194832706460c7410d8e8c84f31aac35786b112ba02a4055814d0c5225443088a3684371ac435586af12ba14ac19380c70042008c053800101fe20744d1898501ea38ca0eeca13134e1ac4355852b0a422894236845912a1059e13e8631017a1e5c3b386e4817f0d5c502845713f101be295852d03ba0da403780270d5e1aac0388931125602fc51585df0126230a05fc52703ba01bc29586ab004e14b41b480711256110c35789310d621ab4194832701fe058c0b0853d02ce158c2cc859b1dce02fc0d287c31186177c41b897a82cf14f435786ab126203fc35886ad06460c744b885df0c5e230c4b9811f0452173c445859b0c4a15a42b2813712ce0b0c4588167120d00562af801483bb14ec296852b06de0d0c1d1852103b20f542b186b10d5612820ecc6b10d5605662b185aa80df14b4295853900de110407ec36f068901be35786ab0a5a14ac1b4807100de24c2038c93b0e7627cc1ad89fa80df14ac29683690a7227bc11c85db004e021435886ab0d460ca41938323063a24bc037816302c2045411b8a1d1daa04bc46185c71c8e3b9c13c82d504360b0c3e18711120e044c0ef86b904321c740a68315026e0bbc458406f8d5614ac2968369125610d411c838b01fe283c4fd8a1f06621c9c35987490802115c51685c5111101864f589cd064e0c7403889a6804f01842ee8027082601bc00280030a5a14ac193831d06ce03f407f8a2b1346272429c89ef00e2279a07ec00500060ca4193831d0042056c04a82370452269c4e689eb00e3099c0ee406f80de01842ee802708261ac4355852d0a5614841948327063a0da4040807101fa25c4515898914020d7407f87c302c204e40058ea3021a204207ec6b10d5e1ab429c85fd0a6a166a038c52d065201bc040802700c217742aa84130b2a01c44e5808d01f903fe35886ab01fe156c40d40ff8d621aac4f4892e81fb0c9c19481610a5614b41b486af0d5a1aac300812d12e228ac5008a13139a27040a18357108101c604a852b0a5a0da43558807017e24e449e87c300e2210205fc329064e3a92038c55d0bdd01be03085dd004e155420980850d5614b4295852706520c9c191831d00a2001c000800906d23a3404a806f0772020c2b3807102b224e449e87c3108215744b68011100d01c6295852d06d21ac435686ab06520c9c2cd81610a7214f449c8971139a270449e8143108101be194831d06460c9c746852b0a5a) (ReplayFast.packedGroup 6 0x303204fc5c9086a103a04cc5cd0ccd004e35686ab0d5e2584008852d0a56026400986ad0d5614b42958329064e0004004800712da0dbc0b080c91266218c00b880e813700041b740998ab61574499896910c5015e3ba8334804b26244c2862f131d006e392873e802b09ec0a5401380261ab435586af12c20044351852b0a420c74012893307c6156c2418015001e000c08688211456261450789a301f60264407801b00421f3443181df04f616e43bc877b0f2a015c3194099821e1ab435586af12c2120c008855b07c6004c351852b0a4e148413e809b12aa11cc30486330f221e543cb87930ef61d9c3b0873d0dca14641b080bd083e0cb4042844d1295015e304845d00ad005600886ad0d561abc4b080251266156c2968521130a283c00a8a1907aa0f144a140158d561ab4296832901021f3400886af12c20094499855b130a25b400a807100da150c1a183a512ed00964b780110d561ab404f87cd07ce077c08986af12c21a8c2958521063a003c001802500460434431880f1042157413d84870b721de43bd87950dc618cc05d86090131027e29683291c69026604d805788e62552009c323013e149c07780570bb61ab435586af12c200443518521064e0c74767880f022209f4009800f000a000c000810d104202e449983e30ab603fc4cb89a3065a026c04c85bb06aa059c4aa88fb083a099c4a581ff08f902e600980030d5a1aac3578961002214b4295852106ce009405c886308da157407b40138d561ab4296852b00260dbc49940138d561ab404f8ecf101e24d419686af12c209f42ed80110d4614b4194855b01fe265c00980b50f9a19dc4d141678d5a1aac2958527088a059c4a540ff87c6156c241860680af027c35686ab0a6215040ed821b01fe22b435686ab0a4e0c8c023804d01de1f3402b81dd89860e1a07fc6ab0d5a07742fd88d90a8214fc35789610a5a14ac1948327047200141b3815b01fd08e635686ab0d5e2584296852b06520c9c0b1837101ff218c07f823883bb1ab435581dd129508e608b89be8437027c77241dd8d5a1aac3578961013e3b3c407827d022214fc2ed80110a5a14ac1b3893300e20f8c2ad80030002265c4fd841d06a9076e29f809f0d5a1aac3578961002214b42958527088a252c0b3855b0aba24cc431802506e1059e4cb89fb0832287a07bca0f143e268c22c8954814f11041a2409f81ee029c35686ab029a059c3578961002214b42958327063a027c29f8367126601c42ad80051346272472d89e704ce091c47d409f81ee029c355814d02ce1abc295852113de38dc71e809e81ef029c35686ab029a14b419480f682cf1ab4355852d065217242e585c5013e03de00380030102086a04fc5210a5611ac35686ab064e0c7404f40a78d5e1ab40ed80f713de077430085fd046e17242e286ad0d5614ac2908327063a11ac11c809f813e09a441088fb014e059a11cc6ad0d5614b41948007000601fc10dc0150f9907760ed80f7047214b429384410782161c29b85c5088210d40ed80f713de1ab4355852d0a560774410809f00060da4038893283bb148418e893500060c420edc04d0471015e35686ab0d5e2584008852d0a420ca4193831d002a0014001800102b60f540868863128620842ae80571309005600886ad0d5614b42958329064e058c1b78863002a24ca0ebc17f137d05362a08e52813f1ab435586af12c214ac2908327063a11bc1348955029a184404f89a8817314fc05c416f8b8a14da0b3c9cf12aa203c04e89a8821714fc29b40fd81ee05bc29b40f786520c8c2a085390365023e29f81d680df01bc047829b053a2742047c9e3052e27c2037c9ab136a0a644d640618d621ab402ac5390b35011614d8e44804f1ac435585aa80231aac35786b112ba0c8c013852701e6021410d8045134a202c0888011001e1a8c24381670c1214ac2908327063a0014001826b08e6042a022c0110436149c01383230d561ac4078852d0a420ca418e8001000a000c03f898900c2077408687c9103a015c02a893f116607441ea82b909860372008c21b004e0044022897a8023004401386ab0d620c8c29380f30d5a257c357852d011e1804220806f0781023e35886ab0646009c29380f301260044356895f0a5a14ac03783c10a7e03f2022c6ab0d6214b4194802701061f2410d897100da262407b852b064e023a008c6ab0d6214b4194802701061f2410d8527064603cc2958327047225c4022885d0022202c047c08f0191011619180270a4e1aac35880f30472086c4bd852d0652020c3e4897100da262402286ad12be01bc0ed421b8646009c29386ab0d6203cc356895f0d5e0bbc4ae41db8a4e009c19180f3047225ec0c38329146206cc1c9812114020d1c219800703b901160c380270d621ab435588a70b3e15f4022406f8aee01ba0ebc539078106de2a18346830b150c1a2410b92a218440a640f98d5e1aac12f86fa81731abc35684310b9217f2039c7930dc1009e35586b10436202c01385530d561abc358895d04fa121c351852d0a420ca4193831d0102000c002801f003a043407f881d134626144e480b9013203e407a8609029a26c431982670f1a1b0c38a807303a227740db88b280e707d435686ab0d62257c0b282b912360b4414f40278d621aac085800506520c7400087c9001e)) (q (ReplayFast.packedGroup 6 0x1d7c298875503ba0c4429980610d5e1aac296852b06520c8c18e805106da0b1c07c836b064e06ac2a1812506ce082c09e80050c4a01c43ac43278a5a0ca40278005010103e629888f680df0a4c75e85310eaa07743ab83110d6214b4193831d00de03e4765826b027a3a8a3afc5310eaa0774191852701e10c3e35786ab0a660c3a3aacebd07a614b42998ebd06f610443ab85310d621abc355852b0a420db42398ea30c4a04f41b540f98d621aac03780f90ea91d5e2988757004d1d762bc887a8eb70e941c2475986da01bc191831d0586018435886ad1206241447e85790c6628a23abc5310d6214b43ab800b06da0dac75147578a620db435886ab00121d561b585ac8abf15241f380410a92282a2adc19102550c361a886af0d5a0c342af855b10bd1d1e0a9812a8e8b085c08d455d8d621abc493883b0aba2492187c13d0c4907662a489e480c30184187852d0a42076403483d48e87158c39fc5c503511cf615f83988e77158c29b42f185e21ab435589070c922412319c5470a9228521b8ce3106690dae35886ab06520c740e883d30b5502661b68323063a18cc5078a2f0a9a0c44516836b01320dc4160463386da0c8c18e85470a96152450a89c7142e02641b880f90581018603085670d621abc35686ab0e76167c2cc81790a6614f439e85470a96152450a89c71376189407c82450c66279239ec6af0d56283c4df854d0aa228b44e4862501f2091431989e68e770d841d5873b006625da39dc549006625d21b0c36d07ce15244ee433182a601c2188c5d306c103f676f833280c301847368567004e0db42b386ad0d6214e42cc837b0c8e0c8c18e873d0b960b0c2e285c9061e14ac290846b06223b1c19840618ace1ac4356873b0a7201842cc83ab01fa1cf42e28a3b0a9a285a39ec567035314e429b40fd8d5a1aac19483230b8e121433380fd03511cee2b386af0d5a1aac51c873b146e173431280990cca0d843118245052638fc24f8a25089e39144e6825f13d51cee2a68a128e4f15a40cc81728e4b14f429b472389461012390c2bf02ed1c7e50f841714551c7615c81768e37159c1d58384861f1ac4355830e8e33159c1c24717850a11f2076c0ed01e20b8c04a471589ba1332389c5d50e091c4617381ae8e1f174c262840e8e0b08a410546fb8826103237cc4c50d751bce1f68eac8dd30b840f0832a8d8f19bc33384e10d8d1b9e2b581cd1d0517e62e385f90cd91b962a185c303e20d0c371c3f31d591b861c8838d15ed1a2e2ea82230d151b7e072823c8dbb0d64538424b88b6092a36dc7af0bbd1b5e14381608dab08ac10445c38a86170c0f881ed02551b4e21086cc8d9f15342a38cf28d9b0e3419b46cb8de607ea364c66f0cca0b7c24046c785ca1202237c28508dd1b0e12481fc8d8315342a38d2c8d7b1bac35c46bb8ba61042335c56b0215092e12580a48cd319ac29a86688d73050c08c46b38db20292354c74f0809154e2a984a08d4f127c20246a3842607e2350c17f023917f62fe85de8d1f0d74537468b854e082a342c2ad0d091a2611881510d7d1a1e10a81f88d0b0adc19546838936025233ec233025d19ee27782eb01e519e626487068cef0ecc1a3464d86020432325c38d066519160bf864382920462320c9790de118fe17484808c7b08443184635883217da319c2130c6307e4317ce3b0239184639584d90b05042e2e3810a8c0f15ac24245fd8eca1ed22fdc5d5057a082a2fbc4010bdf392c19b44858b8e396200dc4850035016602c87d2853f0a3414f40fb89ae03ea2f6c6a70c65177e352868e817b044405e40bb822202ea2eec7190e1d16ee38c86dc8b731c6436b45b78e321b222c3c75b0db515f63ad86d48aab1d6c36345538ef61d1a28cc77b0e89144e3d5875889fb1eac38b44f78ee61e1226dc7730da513663c5876c89931e743bf44a18ec61462243c75f0a310c56390831486e315c41b842678a02099a0efc6ad03bd09e6356827889071ab474244818d5a1a2a23fc6af0c8911f6357864288df1abc320445d8d5e18fa229c6af0c79109635586a088471ab4344441f8d5a1a1a20ec6ad0d091026356868287f70b9c74f43e786da275a0a5c14b062a1c7c3c986f887cb0c5428c87690e450f8e38d831487c30c54392872280eb01d402743dd848a07f21edc62504ca38f21b5c6af0d5614ac290836a878b153451d43998ad206640ba40998d5a1aac04c4395893e0e1a1b8c6ad0d56131c2e6866486db38b41b689c70a9227221b6c5510a96283a1b5c5d11c5e18921aac0f506a90da6261838886c31ab435584c10cc90d7e3b987a286ab129c40c433b941e28b422b8a1e86231ab4355831105e2244c324891086231ab43558311121d0cc6198835514290cc619d833086ab283422d899c8677115c22e89a0861b1ac435786ad06190cc6513845913510c4e32a874d08090c464a6864b129d0c364ad885b0ac224b2178c64f0c9a004a177c87d0c96228a00dc0bd06be006c37342d78bda17dc29b42d583d601fa168c0c301290a7e01080c884fb0fec0f9808084f70dac294836c84f30bac344426787d21f8211cc3f109be14ba10dc6a90b71077e2fc84e70d0d076e2e8841082cf14ec1a141138a36147c1de410f8916141c1f5852e81ff158c2d940fb865e0f7c1cc40f78b2e3a2205cc213042e) (ReplayFast.packedGroup 6 0xe1c1a184910a0213743ccc3eb01f1075e27f81d68f1b06442ad877f0f1a04ba3cbc6730bcd1e560da81728f1f05d40b9812b025e1e1416c878e8f1b0b643c647938ade05ca3c8c5750dea05cc3c7c2f90f1b078c04c478b89da03ca3c3c4e901e51e16097828702551dfe0c8855b050e04ba3bec48908e51dee27280f88ef304ac170812c877f063c3b381710a620b6409743bb877e14941dd47758c4a18ac3b9c48d08fd16de2db87308edb0d64199476b851e058a3b4c0b500311d9e0bb82db02e51d8e0dc81ed02e51d860e281728ebf15bc0ba475d8ade16ca0ebc48b03ad1d662b485368eaf15cc0e287208e2f0a1438b847f0c3606a2155c2ab02e91d5612a80988e3f137c1dc471985021ba2381c1770dd205ca37fc50b02191bf62b781c50dfa187417d800b021918762b7861c8dfb143c28885b28deb15d40ba46e983d20b6c04c46bd85020262358c42106691abe20185b90ea51ab619b86ab9c96100a342c6bd0de919262eb840c83bf0b942c681df036d18ce2cd859d05ca13ac20f461d838a05da305c50b020d168e244857f8a0e03e22bdc6930c4515e62ea820a8a5f0bec28280db021114b617380ee8a5707940b9446f8c3a11ba1edc48d08f90db623485cf08190dae147847e84df0bb41378ea886c31424181862108490d4e2ba817702e60b6c0f581b286570e8c38c432985d2165c21143238936123c314431d8b163ab2178c49b08fd0bbe26083868597071439342c9876a0d0a120c17305f205d211fc5230a3611cc23685cf09c613a4207423989be1394207420398b6105c62a401180221ba20ecc0110d09075e0088238821f0044087418d802220520a9c0111d6103e6008852e81330044195406185920c5c165402784820c7c11f4013831a05ca008c153002215c4323809880230d8400883530532004c0ec89e6802715ec2e8863301f100462bd853502a6009c1e9836d00c200444ef8039130d00461b0857b0a6a1ac435585ad036a0d4c0a9801302da1bfc381876b06be00442c1865300e30e2c1ca401183ae0db4194832300c2004c17781af02a615ec29a86b10d5616b41b583530a5a14ac18e86730afe0b0c03880110c92080c1b383db120615e447e407182a615ec29a836d0d621aac2d6836b004e0f4c1a9852d0a56099c1d28367000a01c417889008027075c0bc801283af0db40308329064606ac177817f03ae15244dd42ef8af614d435886ab0b5a06d40a9802707a60db41a98323063a05b437f87030ed60d7c177838b04ce160c339857f05862204324887c8aff15fc2bd42ef8af614d40a9836d06a61ac4191831d070e127c329867305de0b0c2bfc5cb0ba218cc51542ef8eba21fa009c1530af614d41b686b10d5616b41b58013027204aa101c1530af614d41b686b10d5616b41b580130a5a14ac1018343000a0dba101c1530af614d401383d306da0d4c00980610d5a0ca4191831d04ce0e940d782ef025e080c161457b82a6004c2afc56d0a6d157619b85278e5e1e1a290c9790f0d11ae320840287cf17740fd43db800a01c21e2c5a306690d4e50b8549145d0cee2eb84108663105c2fb43278ba639d2188c5cd1ce90c3e3cf85de861b106c46541878ae60afc0ba40118022061a10dc5d70415054e0a9836d0abe27720bdc24703f1054e020855f143102fe2e68e6480df15cc39040138a621ac435585ad0b5601a4009852d0a621ac435585ab0a420f52012c4170669005638581f880270db4298809900de004c191832900c206ac2a185410242149c29580250886005405f40f9945a153450740bf80c214b429589fd146228a420b836714220d5c2ae40158a4e004c191832900c206ac2a1852b004a1504221812100de14c435886ab0a5a00542d6836713e6284c507836b082e19cc07c855c802b14c435886ab0b5a14c4012853306d60c342a4854d1459004e01285330a621ac435580130b5a0db41f3836b061a15344f04013802614cc012853102ca1ac435585ad06d60c343198a0e802714c435886ab0b5a004c0b2806f004a14cc29880610d6214b4295852706d60c340a980151242115c0bf857b138a150c2a083670886390419d80bf1249005629980250a6205941b5830d00c200540a985210a560094299853102ca0dac186846b002601bc358852d0a4e06040bf857b0afe24dc2a6897d138a0e942a08367140a110c7208a2d06ae248a0a9c5210a560094299853102ca0dac186846b002601bc35886ab0b560f4c0bd845702a505ee35585310d6216ac29986ad113a22840bd8579111e0dec332889b0c920f120bdc061002b153451940138a621ac435585ad0d5a1ac400a86af1152004c0b280250a6614c4355852b0a420dac186846b113e182c2d583d302a700e44c7401582ca009429880610d621abc35686ab0a5a14ac293854903ae150c2a089fb06ce110c514871f125216b40bd8949128a0d4c1ac807106d6086c0a981310efa214437e8014861b1abc355852b0a420f6a0ebc06103ae28a207cc331061901be01285310d561ac42d583d313060db401c89d8808b129c0224011802215e4009402586da14c435886ab0b5a1d7c75e85310eaa0184194832306d60c3c01281ab07a60c9a012cebd07a615042988311063a1d540ee8323058e03e403086af0d5a261c4c8806f13120094339891c81f3)))) (q (q (ReplayFast.packedGroup 6 0x103c27f800b091e133407c8a0508e528662a48b609403263c2098a17012a14cc38d8621142a10342478a0102a5285650a89c7082e26ca50bc9b3084226ea50acbbb1427105c5da4a1181b22832507c2f7013125fe1cf897e8a5b14b4027497b92ce25ea506c2dd01dd197632e82df85be107a505c29703f5281629985310b7a1a4c37385ad0c4a06fc3aa4a018a621e522bfc389123e15fa4fec51b0a3a11324fdc5250a521132332c6930cc927e6282810693cf10344f3841093e70c1408649f183ca02024e6c9cd16a608445d149e789ba11322abc9750a66275c4d989df1352279c109800513e61cc439686b70bba13dc08e811b0bca155c5db89d913e238e40b58b9493e7277419a49f1866a1cc42ee8531038a05cc0bb81790526015c4f7c1fd0282091409f49ed88be03e24f5cb8f13d315345cd49e7973e27962a48ba0903f02d440f46ef8b72022200ac11b002a1bba4f1c4e1081127860e2876693bf069c5de8547176d069e2a6854917a5067e0d3819f013127764ec8a5112a62eda4ecc54906b2295a4ebc94d16f127460bc82930de9273e0758442939b084c10b8b4893971d242b0c6eb1c62132408d83350ac217924e4cbb5138f15245e446798cf2179a4e2c5330c4e1894247850908d9270e396874f104127060028a5c937f2ecc165899a8ab31bac71885590e8926ee5a589b58a922d424d9cbbb136315245e849af8bba23ea4d6c45916c526ae34989769353097c104434b8ea61cc4200834b0669269e1ac8334934b0aec1cc44e589ba13941c34379871a0de24d1c0b30129268624780948f2b0f241cf83848d4f0f0c35383888b4705e43ca42ef89820bbc2d18388933f01045ca499d8dd61c1c71c499b80822e3a4cbc03f16d90dde3978979066e0ddc201417b842605ea4c8c2b90415112e7618bbe8893112c2918448931f0cb42a249898bce261e27b86ee930b0a6449248b3916605d24c1c17504820b124bbc62112ed26062a8895e92ef14cc2988977070d0aae0ca82aa92ff0ea407c497d84260a6c2538e4892f72d3c2108bca92ef0ea43ce497592de258a4b9cb8f12e300f45b8496f8aa2152c5db496d8a3a132a4b5c38507120e2c24f86ac8c23184419b496989b21caa4b3c41708322d4a0c5c18b037a05ca4b1c95f1709258624f838b100d257e2a48b8892931a9474c401b8222006a35dc5410d7509be166826e8f1b0be43c644d187d2134246ac3a311a908fe005823e924f0a3c4a4415f8ace249a053c53f014d05760af832502b922c62b788b08f1f064c3c742b38b9e0aca177c57105dd25762e68e628af717342bd431d87ee0c723aec1c50eb9256e15c80dc8e0b175c38246c18a9e1b024acc575070d251e29e8946887b0b9c21e41eb892607aa43fc53d10fd1446184851086d7125c1b542f185220bc2237c48d08dd0b2629d82c88fa70bf43e9432989d60ca24abc57502ed25562a1834284f313bc13c46d58b961b524a9c35d0669254617484e708450aae2b982aa929f07145cc494d8a922dea268c5250a520fac1a183410a7e111a267c4d10a36133a4a5c5d104c208224a4c49308fd196e16f865b083d251e0d2812a928b078c17f813703a1250e2c4853692831a4c337493f8b5219a249ec3d31cd524ee29c873a8c43159c1d5838683b71744106862103b524e612f85d10412174412f856b0d261894731828b091a14dc2f9847e8ee71a4c31287731cc524de13f826a926b07840d9493389c603ba498c4e30a590a96152820a925f0a8c10540cb89fe11b2048c28901221254065492d8ade16ba495c9ed0426270a2fac575070910f6026878a83d70a2c2fa847e810707ac0414437886e10f407c492787460e1a492c17f113d24862b781cb02ed0dc61b8834e923f0e1c1f48388923b15942e3867f0cd9077e0d2853d10fe0ed42ce81df0b411af615c8229040e082c29a85330e3a05d409681e105fe063c35e491b85721bd2488c3690986240e29a84109203071c0dd809891fb082c13f820c87070e941c148fb842204740fd88f782f20a4c0ba478f8ad214f43c7479d8ae21b221c0c38106f61e7235dc2f7025e1c6435f45a387d2174c11c85d30d76168c20748d98832100a230c42d08c2102a159c2b304ba083226dc4db0ddd235e251874d88061d3432948d5865614041c347218ae6072c39048b3852607ea458c1c50b5d22b622d86349157116c72248a988321ab2453c6730d69228e3398421042e179a44fc62f03f5227610881fa9113173c29b47338b9608221b8c3710e6521fe0d2812e88eb129c20241b189c603ca0d6c1ad064206c2238c4750a3a11c243ec28103c604dc0b045118a220432431c4e3099521860d1819d0131217e0cd81a101312176200885b9c960cd2428c5711d1503de07b8600906f15b41e9838490431164200481f811216e4398481d87f2020240dc3ab034a013a40cc19102e92056270842290170644405481187da169c0b9818903263ab2407c1930a7a1672406c54102dd202e0b9817504821e32403c4170d591f860c8819307811f4e281866308491f362ba87cb860e0bf40bb47c9892e124c0c247c38aea0bfc17b81768f63150c3d7c5750f0a04bc095817505b21e423d6c2df02e91eae18184248f530bf421247a38aea1e7e3ce83848b5716ac0f3c5b303ce3ab23cec543036e) (q (ReplayFast.packedGroup 6 0x5ea125c54f1a19033e067824a8d9b15d4366497d92fa15d420b86cd12fb3e2c4be8f5a9f2f032429180f09f2b00dc5d94f93807a35b27c8c02f16213e3e1e78e6a9f1b00f44e8c037171d1b3610989d100e31d4c398807082f71b340bd4f8b807a35e27c4c03115f13e1e01b8b7888af115c42e4f858ea61cc47a14f838a9a36027c0c57310153dfe2a6854916893df62a685491b213dee2a38d709ef33b240fd4f758ce23dd27bbc3fb070d3dd60bc85a09e0f15c47834e918ae23a42359c193030d029622c8249014a034c06886b30d85029622c80a508093dce2a38dae9ee333344058af89edf151c70a4c478a9a311a7b6c4890c4d3dae096812f02a2217a7b4cd6d1ecf00d458446ab89461aaa7b2cd4307262bfa77ccf5d17791b3677c870c8d571aac3664f6387a62efa7b0c54d1b393d7e2b6816e9ebb0f4c2f74f5b807a35d27acc5c51cdd22ae12488aa9bfb129c6fe4c258a9e15446124f57899625627a8c5691ea13d560f780809ea7151c6c24ef588b6161c4bc8ef49ea306641d5859c9443092422d8a208bdf10641c283890716127c2f74f4f8ae212122f7c5ef11b13d361c78b009d933b240454f4b8ad21cfa7a4c56303261d82563c033158d3d1e01f803717813d1610989d092fb105c4be4d3b894a34ea2c0c5810231229e10b88a69e871064792c4031e4a0cda728c56b1ca1274635b85dd023a27440fd4ef59dea092a1eec44f07b93c9624f8f249e83063c33e4f3f806a2b8a50dc45b14361b0a79ec04100762e0279dc03b006a2afa669ccd50b8a334a79cc19102993cde0c8812e9e6b15cc0bb49518c0617fe4a885fe8f2f08543cb4f338ade202a798c4eb07813cbe020803b17253cb62b88e509e570f0c1c585f49e5333cc2a08e0a9e4f085467b4f2587162562791c2d904793c862a58d849e3f151c7024f1d8a9635c278dc42118053c6605a80889e2f00fc01e8d508ed30d743b44f159b1a14e46c74f13979e14e45e84f119c1214e47054f0f8a9637fa786c4c70c413c2e666854b19e53c260f58acc9e0f131c1c34f058a963822781cd310a96382a780c031158d3bfe2a58df69dfb00dc5cf4efb8a9634a277cc72f12f201c619b807108053bde14d8d789deb03442024ef385261b0a778c41b08053bbe142847e9ddb0bec0844eeb8a9236e2774c45906611bce0f686f299f7152467d44a18a321282773c1790526227a772c54918893b8e2a88c409c5715246274e278a9232f26d4cda90a7e14ec7154e2592422602681cd030a7a14e46824e1f9a8614e46a2416b82d607ea681cd030a8238aa617ce250a72389a616cc2d0a7230ba70ece1d0a72387a76fc5491a713b762a48d7c9daf0a4c4904561884215826e4cdc90a72372a76ac53916852c96592853f16853306661853919813b3e2a48ca48f3b0e843ce4b69805e2da2765c41710413b2636887068907150429e85330a62131c0c382bf070e063c2414ebf88323afa763c1ed1d5938ee71d81fa9d83106c4104ebf882e301a75ec4190695282e10a8a0a9d7315246e14eb18a92326a754c5491b1d0f761ee80b09d4b15246c24ea38a92372a74fc54917ed3a760b081269d3315442a48d449d23131c1c44e8d8422046a67fc54919fd3a1634982c49d0714c44d7c6b7135d37b6298866387a624840e583890cc616ca6d4cdef0a7237b2656cd6b195a0a5c6d44d258aa215246924e7584222612350c2110d411ace35987089cdb055c11781269ccb0f0c1a74e638a923472353c6a7069d2896231857a8db30d740a487768b0328942c040a58e96391436c80cf0149396e2a48da480af105c02b4e538872394a404c4190422202272cc54d175d394e1b283408c8319043a244db816a085c20d81490112136c3a24e4b86b21ac24e1c359082e270a723c3590832270e4e183349c870aec0ba4c3f8a9230fa720c5511c7f15246674e37829238dc51b87448907120c3364e3d883205242dbc0b506ba254c2db801883cf14c434981e71cc138de1ad81490ed138d620b8419184538ce661803d1b1d38be5d28e2d8a922ea2222c489088924be299892e98b7146c291846c98ab013c27680ee9747140438a49978082265a293c5270bc9235e33988d696eb07b40f9804e96a714cc29882af041a0bfc0bb4a3385460b840ba455785c206aa11dc2e3047507ae2ab81eb12e926fe06f84cc878b0a2c23f41eb931e07ac1e289be86e30d741b843c583d628cc4c7437182920f120f5c371131e188425684b70a6614c44ef879501f2117c20681eb085a189c12f8026969f0b647684b498a4e228a51dc24f027d28e61e78424942b12242264371942a0dc251bc5550de1112e1c383850a02132a1b8c20f06e228dc5bc8bbb176a2ecc5db844b0ac21d2420184a50ab3037c5b8444b96f22ecc5dd802716962edc4ef85590e9224e42254a37931e0dc4519c54917860b2c4cf4a3184be04fa4e5c4a3114d0dc6107898f0c42127c1b88b7917762ed45db89cb08050dc6005898f0e360f0c4e3854916c211641b8800513b128be0df813e945b00f45ba4a2b85c20b6437a4a29838a04fa42dc82106b2216a513c6730ca5289626c86ec943f0bfc7684a1d857205d250dce430801285e17f8010940b0d641e24a018aa22ed22abc9750aae263c2098533142e037c04a80eb01d20bc45008a15081a) (ReplayFast.packedGroup 6 0x3f9e0bc889e9fcb175415d820c82cf0e8c0b34fe38526289a502c41714093f862e68fd69fbf0f542d74fdd8ba63f5a7edc5630e493f662ea8fd78aca1c92332c5cd0cc93f56397876c8bdb10e421f80f8849b09342f64fd389de03ca7e8c28f1f9f07a40b04fcd85fa0b1a7e5c151043a37f66fe812c8d07124c3414dfd8a660822180c5d705f60c02368c6d11e31031e24780c6969f3ad4374812e9447097c5a788d4895f107424084af09ce3f0a4f3c47313cd26a609d812687b711f41ed85798926103224ac13f000a058a247c48f092a1032289c5d10c4a3efc1e2c48d078912ae2e889a889530b9420f42a7854e15e2252c4a5195e37f46fa44a5894a381c2548cb0894b12942518cba890f121c28984aa93ff07942d849f585ee09aa4ccc5430255265627784809327264c4fa89950842288a4c9c9991326106c4ff4999882e10644cc4fc9832205c2734c15502551c460f4871093b715244ed4a3381263f0a50bc2e301e5283e13f8a0e8d5f106c357808a8f2b09fc3ca8a171cd124be2988a33125d3f1e129821f041115562aa872f00320cd47e2c0b31a83104c04a4d3b812a13a40784d378b96082a0e4c5730cdd06f60e481bc992715bc3b185ac838715d415781c302ed322e50a8fc2991332246a08c8b095234da644cc93094e128c6444c939a76324a7e1c5d7081d15fe272857e9f8315d40b940b1843a094c7dd409186da11a4130894b000602440584fbf8ba2097c31549379da224dc10d496d89ba25b42234301860208327dec18f044605d4298812e87c7053c1f14275859a09d27ddc5d704113ede27480ee87c706247db8531025509d613a83e29f7317447374fb7831206e40b94fb58b9608ac10486bb04153ece2e4840d0a7e3caa7d8c5c9081d3ebe24b84528b3316742cc82e909ce107a7d6c57b1dde25722bfc4890afd19962b586649f57137424484ff01f13cae79583449f531a0c30143f787ee166279cc5491a25075e0eb83a1021e0e22795c34703ae103a42ec41710b93c9668985491a193c6e1a2834309121dea741c3a50685390e20b8f1a9c1b00c401b8ac89a8b0a647244d39882e01c22d1c2370d7d006e2a585510ada168c00d8417007225ac1e98bb68037006c08a8f290a9e382c0b78e0c80cf019c06e45a38b4635c24cbc3d312d5168e2a7801b048e04c44cb84170b461c340fe829310322484667c97516f700bc59649e1969600bc5694997803604547948e0b1eb2383200dc1310aa2006a4a4c4f912910bbe2b882ee92fb15bc4f048d58b9e26a2410c03b132d1e562b98e428e97159c46a46858ada1e5200dc01b19e5168e4bc872f1e49006e00d82470b46050c00a8211014235c4019874a8b47050c2ba85a303fa0a4c4ab8175036a05e434281348e9732cc0698c1e8037006c69645bb8072343200dc01b0b751ce601c8a8c8b773e2c5db817b807235c200dccf30aea05ec0508f8b0036116c6598e0b176e38340178b2d1eb225f406f8c1e8037028412385751f16006c20c8cb3176e307c01780d381be2cb2067c54f1665006e038885d0bee16ec2ee83df014607e413b8211003502960048bc28143033c2a480a5014200fc0048037178502960678551014200fc69c40a1819e1524667800901a2333c0048005019e02940508575006e2f4c52b89c3101a2f42050c03d0141034601b8e828143333c0048f2b199e002406785750142106441087490ea600dc37585dd11f62dea050cccf0012001401b8575019e116452b8b5106b221743a58413080a0344069849f01420e2439c8e64999f033c2a480cf0aa2333c01e8d12999f033c2a88ccf1a8a29fc00080371711351606785511c8e270c0188bf71a8a3ce457f4ccf807a033c2a480cf0aa2333c68980cf0aa202946a386cd1a8a17147a58e73006e3e6c5c44fa78b663e9640885ac837b06f404c4fa18b8e15940d44f9d9a2e151c6894efb8a963882727cdf70a8e37ea067c0371df6033c7274f93807e3e4a7c6c1cb0e4e2be277dc0cf1f1a00fc77d4f8d807e37da067c037019d3e1620b8e148ec307144ab40cf8ec2033c742c00913bd3a0e01e8b9492fb3a0c7c247618ec23e3400480ce8ec3033c2ba800912fa00dc0188b79158a06443b0497d819e15d400480cd03ea1b3401b803117762b1439f81c513c21e540c589571d5a16b43e68e84819f033c4be8f999a5a151c69940cf92fa033c7b8c54b1c193cae01b8b9492fb25f47958f71199a3e6429e8f9c9ee300f478e8f2b12fa152c679853d006e3e6c4ba4f2b9e563e644be8f2b0aea00c47b84f2b807a3c744be854b19e63ccc6f6c031165925f67d08f991f423cac4be8ded1f4700dc5c24fa192fa3cac7818ded1f3f00dc4ba497d9e5625f47818f99807a34324bec97d0a7214c47cc8f9d806e2e147cdc53103960f4c0b9892d0bea07b43714f99848e152c707829b006e07f47cc8974970300f401b8b809e5721447954f99848e168c2a58f8b80022aaa7adc54b17293cae7af897c9e0700f478e497d92fa3c0a77ac54d15251876149861c9347153468b40a18b7617740fd80a1041e268a3a5c74b0e921cd4718834f1e560cca366c4170d9939fe0048b8e9c9f00fc0048bb28e13001452846c38b8e39fa067c45b1dea1c3436180cf01a6393a2d1c1430e121c1c37b86eb026a168c35c417b882e))) (q (q (ReplayFast.packedGroup 6 0x2ee08885150a2e1f8c3f487eb065e1a42039c1d509f202742ef87b70d4a0f8416787e5002e01ca04ec2f305ea22d2039c4f90d4a177c3d987b700e60f8405d82cf013a22d2213c6a50942075421388cf118e1fb445e84f509aa0f7c08882f3059e0f92250c6a5106a211c42687d710aa0bd41ef81110bf9109e16981d5022e109c47088f10fea0bcc27a81110c9d109e35282f5084e243c48487fd09ea13541ef811107c9109e0fb8ce119ce339420b84010a42178a07dc6a501f6239c4608923100623fc41e8111010e075408b821881f71a9427c80fb116e22ec41487e705ea0b3c0ea81110db503ee07d8839106620ec3ee883e81f70b4c0ea8117094203ec4728427100112864748805084f04444a440fb89f20ffc68089bd0c2a236c179864e817b02f443b886d114a22844498881111622640fb83ff065e368a05ec0bd10de220c432888510f21f7444340bd8d4a03ec3ef8895104a223c44d88690222005c26b83df09ea109c05e40fb8d4a13e443383df01f6021425083df0d4a0cbc26b86910fb621d408884788d2313e435282f50c2a280c34840fb9fa6010c07d4867911a2244438887b10ce1f761ff861503ee371a07dc4f90d4a0f7c07d84a190e61f7444b82f50c2a044426a869081f70f7c4c980fb09ae1282830c5f10b120c9422e505f883e108c2f4893a9fa3147c294846c8f9f16e43c44717873603e219cc5710eb63a0c72683eb0671180e38982290e321f3a21bc74b086e0f2c1954579846e05342d18fd10c0511be299853108de15e438b46118726060c308505d8836085c35a505b8a8608a438c8208902719cc40948a78836229a498c931009d416629885350c05415e1e58384a0ab14cc2065053898624f24edc4b90ca527564ed89d4a0a30e6c2f6406387de018a221c4e90885413e1168732a09b08a4750504b8452252a6a2c4a31a89412634d82630ee9411e11684aa938b0bc44e25045845212aa409c0f510253fc61d58ff0a087152452b504190be26a281fc15104aa04fa546c5491519017e0c8857300be05ca2cec5630b39017e0c382ab18aa017c0f280810a4a03ba2cec53d0e360eac0d2881b07a609f42ce503d84d20c5c11e4137826e0c1c27e81bf01320b6c2f08139024d04de18384fd037e0264111820b060e13f40df8099044614cc81e8137040d40f627e81bf0132088c0964fcb8a9a362a74dc549198913f61278fca859b087400842a18a523a6a137c2cd03ee09bc27e82a0802715a40094a0f85b2283a3e5c1890f9602626fec2291bf91c6617b812f0e3204b27b6c4931ed940ee2b8810a867315c421b833909760e1a6c6c5491b1940e62a48afe83a30c5c19081d0a06f0e4c0c08582a06b15246435033841640cc1064f518e4e3d442d3871a93db173c207840d095a27b2054c4331cbe14d4299838701520d12488c50b0a1e24420ebc0dd05ba1e2a054c339081e102c29a81d68047172c29f8603014e025410482910152008a4f8c3930ed9018e03189f089a3188438d85010756059c29d84d11d12124475580f8a06709fc4ab86f50f860042818c25b055e081a730cf41025a04bc0f480988b831a4c2b58e610b561704371502f851a0582816c785037a1e4a36ec3a3106d1a3e34783570db91a3e3478cb2847708ec04a45278a4e0cda057c0af01b903f61c9818301f9205e1ae8149102d40ae67882131c051e762638f070d261e72813c5330986409c20850299c1e151c70c50278a6614c4261857f081d4096280826706820d1c1f5853307aa1034256810e8a570cec2bf8fc284730e1c2e782390a55408e10588fd002126462ea8ecd0f2a264240ec1e510394086349856b0b5912ce2b884b28c9f1a94166864f0db50eee00383baa03f0b1403082f902e51eb620e82e90f5940761838424a03710bc1a3842f13ff14cc20744fb8b9210d420643d989f60f643b241f383e627fa80ccde7053235722fec4f50bf916262c48eac8e1715b40ee43bb8522126c0644023804639da025c3f500950dae0f68591035e06b41dd82e11d6909de1b582771ae6060c584436b99ea2bbc0c08cd884ef05fc0be8b2e817b09dc05e408f87e20dac23e85c5011e1812329c5cf08ca10422f0c2d905f202621afc70b0e9e0d7c0fd84030bc2194a6a0c11b066a083c6a05017865614ec0af818d02cd405621480f8a0273a4403784c7057e24fa808c3eb06dd403e1c2818d070d1e7e2b683a50f3d3ece2148499091e14cc1a2443188623eca5b4c03116d11e6624b879897c7306460e8be3181a02845f5484d909a135c4234e4387fe27dc23c44b389660e1a28cce431ac2106c5fe43c79d7e359a05ec08701790dd61eb8375078d0c5628c8314a01b10cc7954a33898a28cc2fd40db812211a404180db0675402e16e82c295f701040198afa8a0b1414285833aa0130ae4106500789de0bac07749418b9a15ac4a04ba3881a2e8c2085005863e0a1c69d4f2b9e561032801c685096603e2800ccc71d77154466c452b8b9e0e2448f8411079e27b2041c2611d75012e025808285ab06740f8899880ff01fc16a852a9fff15246a44ffd8a7e05ba7fdc5651d153fe62e78e6e9fef173c2af4ff58ada395a7f5c5391fd522a625188a89fe717447ed4ff18ace16827f7c53f0abd3fb60e287928eb314e43ac4feb8b961d627f4c0170669) (ReplayFast.packedGroup 6 0x7b42d747c1829e054404c4235829e05442a08f6b046a026221bc3a30522057c1a38eab086e111a3dec38d0b051d06638841718d908b61168d3686f30ebc02741c7871a1d041bc41bb89ca124407c40118376071c00885e102e91eee01b8abe8f7300fc01d8aba8f6f14c42d6892d0f6b143421247b383da16b2067c7b30aa2033a3d9cb030a9a2be20aac18902a91e361228fba88af105c22b478781261e1a009c01301310bb61e982ec895f17542b5866c854f12bc17282a6804708b401147039f720714299853104be28c43a8820d050e0abc3814225844a0a923b2d0271fe905ae35b85dd02d604723aac2131309162e26380dc85db14c40e581730b1616ba139c5e5049b0bb4139824c87cf0f9c70e875500763c4a1f3c3e7198200dc3b243e79b520f9c8138c2f0f3a30b406f878d005e1d923cec5310ed7106403843e79e221dac1f380091e250f9e1f3803719810f9e68186b707ce05e408e80391e2a0bcc6e48211185a00bc3ce43e780723c54681853102ea0a4c017803719820bcc6e483e7185a1e7606f878d9daa2d023b5c5511c3d1d9678987558012387c2a88f1085e714cc2988b5305e506560ca875e8e8b0ba42cb89348e1f0a041438fba8dff122c236452f875620da025c93d106e0f4c49081cb0a5e1e4c025806a8dfb00e46b746db83223fb22f4c99d0bd11b26299828305120822362c5411db11aee3b18eac8d4b33cc29e8e088d230abc7e380988cf301ac00380d51dd9197629881730ece162c0f68ec70d0a06ca32dc5330a621b2232cc53f03ce14a47d643c5878a1892327c91f070e0e9c07c464187a203e231fc2eb083918be01e803315cd186e1d288368c330f3c07c461596d600fc5c343b387660d02302c2eb132917f61d28f068bf3084471d8e8c87cf08441f345f38c823bc22f8c0e7076d17ae25680f88bd3084c2c245e383c2079462a45df853219cc19f458984161c643a845858292046a1e2c5f30789154e2e6879c8a3310ec7d443d98bb60f62032c4c500c9145e2e786268a2b09fc81e4513831e1f2a285c25f0a2509be20d826e88df14e423740238882008a25dc4bb200514262a18b4e89f3130c05444f5846e1aea279c569101d06e60dc8c9289df0a8c7de44eb89c219720c5c56f0315135e00486fc863b07b418e402987f200a47aa44d39fa23eaa250c03d008232f224dc62b0c4a316c7e8850b091a03e2244c5750eb5012602483c088fb15442a78d7688f3152466e4181830205f40bf8aca88ef141c28485b288d705f40c18b9681df0c84077445387da16ca213c48913410f6605e841b0842368a1bac4f306e902e61ec8db10172338a1ffc5491a650f961e98e9086eb0dd426a855287c334cc2a48d4687b30f64108821318450f667938bf0878f0be40e882c08773148c29483b880bb1534648405980b21ef43dc805d0f750cfe33c81fa865f084c0c183258c5e38e2187c6931f990bd627f84730a461332179c2b90e3a408c0ba42f184c61d52113c221044e0262169c4c50e1e17ec15e856b0bf1060655e818116f90a461d1853b1d5e059a13ac53b07460cac3a58274850b41747ba826e84eb0d1c1a183eb0bd909be2358ec4803b251c00e881a84db026442f815582aa049a10cc53d07321e3439341f7988a07c62a48c4283a70e3c403415b8ba20ae481940fb8a3e15b407d41298572081a059ce4b1db61d1200cc6c50dd638c400c80b31a81045e0ba866909d618fa02ac67f00a904462e7873a80cb0afc03780dd00ca02ee18286fe813b07c4756809d02220a3c22e81170ac607c405d861b0e4a1f043b540bb851e11743ba85330175045e2b181f1051e186439287c482230a3c04e81f11d5a14e40f880bb825e1f1204ec1f11d5a162c1478073017602742f5873a813b18142e2809d08fa148c173809501e621fc3e240bb851e0bc423f89270a4607c47568111017606940d1809501e50446002809502c606940d180f281f70f3c2d540bb83e2056a04ec49b052211f2043c519078e3622039c073010e173404e8321064a03ec23f85230176120207dc08700e617c405f409d810e01cc2c480be810f01cc04385c505d6027205ecc11182a105c605409d89de107a043c087013a02ee2c28942813b3ab4190841c810f17c429b858504f101ce830807308fa117429185e90a6e161475683210ad6417a039d0610ce218b4192831f04da0a44145828f050a3ab42bb85850b1a163c29b81290bd23ebc229852308ee1234249841f0cb60cfc32386570ba6175432c80bd00e6027404388bf105e230c46488d31172233446882cf05da07541ef84d5065e13c41ff89f707c9021e07d80bb11d623b447a88ef0ff2021c47940fb90962164429884110ae1f64043c3df065e021c72140bb83aa045c05d890d120e2464489890b07fe0cbc67540bb83ee0bb44dc826f043203340429006813b04443fc87ef0fb21ffc08b81f7136d01ce07d842700e6027405d8615125628d205dc1110faa1fcc3fb811707fe26f204ec2d309f21a9404e81d5129202ec47188dd11be1fc41ef832f010e11e205dc6a505e60c3c13a409d8d4a02742ef87b50f6e0f840e980bb05ea135426b884e85eb2124269884481771a943b283d907be210c2d38826813b0bcc17a883080e713e4352809d0bbe1ed405d8073105a20ac26a83df0ec9)) (q (ReplayFast.packedGroup 6 0x151c6b140bd817a0f6420c8dc4932b15345514993800e31aa37cc03f110d0c96109832489e3070404c44d580022aa2243c03d110d11ee0178b28880325bc1f2803b07bf152c4c943358e5e25e419b83350802100c27884d508f60f7c2434065857e131403286f8932715446fb44af83620372169c5511b5d02be2a88d4e80cb02bc03242a7898a0b4c2fd8ecd057a28cc257827f04861a0415346fb889e1bec4d34949842200524a1c53b20192506249862288a715ac3498453204119662b580bf1ffa3eb4150865889c31a4c2e6856b1282199c27084809277152c2a78dcc9227153c77d490d8a9a36fa02ac56500a9239603d8c5490e7152c6be47778b9a39e20c1c18307261dda357c2170d5d202601f80371e011436000804a87cb20241f2850c8cc71544787450d85de198c500866311ca1434439803912323c82481c02f161920262a8866311ca0bbc65846638aa2202433189131e0e0e944818067000e33a4671801b1879240e404890d0cc6244c48c8cd91013154448983e50cc6244c78383a51012240c4918919015a236c00d892d80722d72481c6631226246478383a51aba202448980ad0cc6246448148098cc6244c404892b8262249e01c8974901324640568f07074a0e2c404435186660cdc1a884130939248e01c8ba49013000c6ae8a871a9e050c40480df17fd2466783804d030d06360c68e8292272394234490d80722de22c9c5930cc9012e003804a8cc7198c1f2850c80cf131c74882bd00cd240e625801b1a9d198e2a8862f11ca14343318c988a1b154448140ad898e3a442b880ad0a19240e47288f50e8a24344818b08921b1d14019890b805e2e3a337c033162914362ea82bd12161434337490b9d9a0af432680dc921300bc5d249078066240e01c8ac491ff10641088ee091f700bc58448f595ce00bc5b847459e0e01bc3a28186815b131c76682bd015a0372479c03315751d163a2901291e31f4c2d645bf806200dc55e4055844e16fc02a40ef81de0202477c6850e36079a059ca83028602ca476c419135e01c22e0c83707a61702475c54d1b4d23962a888e491d300c401e80371581239e2a58b2c91cb3c0c331854b11c700dc5db48e1871620da46fc54f1ee1198e2b8866291bb00bc5cf48db9a9e234e01c8b9e91a3000455748cf8de21c3447d443784ea10da466c67f048523262a58dde918f13042b8852a918705fc36c489583961e4a443c887112923060bc8fec917f1d8c3db48bd8ae61a4c0e2875d20420fb435d48878012221c4344075876a01d245dc54d1d3522e62a48b72916f326444dc0091141221e44d8549110d22d62a68547196522960028a72914300e45b8489b80762dc244cc18b0131225e4d78ebc912b11a4449d03508d23232448c3b51d1113362e784331cbe103423284cc911f140c425488d875e0d0a445ce7517d5221e01d8b72910b084c20b8e48910710643554881807231ea43dc21103f121e60c5892f16a60262234c54b0aa232ca048c469012121de49081cb05263f9c3c947958f2a3f9243ac4590e451cee29d873a8f071e843c148738aa232c2438cb71000229ba3cac5d505761e5410541df8ac6077a437c237014e39dc75b40f7846e053422080f68da31b443a446ff9fa21bfc78d402b846e029c0158eb690db174482d904c909b08a48188e6088af0d6422b426184521c62048c33b0c920984048895d109921a67138cae899b138c26640158286091c00a47199f761c6410d48678a82202a32cc53b0cb10bb61768f9a900310ac422436586ca20023bdc387123e3cc204ec3ed013911161f4877a880f101c222486586b60d7459148598a0618aa42bc5511b61215680580dc90a70c6c19082c2909f0fac0dd461f8a1a187a250c4a11af9031624780c4909b141438a484b8c463bbc3154849943e0b32174c2e9035e20544ac48478b8625522d3c5a70b3d201640281dc908b173c4f684b7081d210e48181dc8c330f2430c432b87da0caa087c8430866043c1a046418ace16621e5c3cb0c81210e2199055068d122e248848b0c91210628d851d088d20fe10a85de907b12b480d483b8bea06344ac48398ada0e141c383c9074d20d66e086731b7520ce19d864909724052418c06b000e0c04084482f8bae40ca416c429074d20ae6108c270ce6308a407c80f1a9e3bdc64c480f9056203c14e8db49057328c14c8cba905314d41c4482789da2832412ce930f0a3c8a1b3c3f106cd206e1d284f903ad203e14d82971af1201629a840e89a7316c1d2875b070e043c26983409007043c74146e98bae1ba4819479181f213944f646e98e1e0a8c15786e90f210ece07c836f076510be21789ff0ced0ece21783b28cef10bc33b480186c603e2175c2eb09010ce629f83388e2f0e8438b47ff8b9224ea3fec41b042a1ad23fcc5cf20191fde1c983328feb00dc61a47f3805e29023f8c02f161d1fbe5c687ed805e2c1a3f5c03916b5187e30f87aa8fd300e43f3c03315851f962a58dee8fc708a43a847c582561de43e242d9841a0b6410447df850e18023eec02f16311f660178afc8bd700bc52343a7896e17aa1cec3a7073a03e22d5c7d90b551f6e65687db053a0a6465047db9d2e325a3ecd01d084a16bc18d86e28faf00bc59f47d5970232023e5c143023511ae0c08ac108d62dda3e2ceb3035e) (ReplayFast.packedGroup 6 0x52432185550de1210e0028727005e2c2459681c502923fb44ab81790526227c19285f913c2083c598853f0882029c421809509320dba393c02f148919660208ac686733d4429c85a680330ce4469801883cf19ac349856b0b9a002c32c853718b63f4432d81e70542032a19cc72700320ce43b9c04117651b667048aad0bd2384219cc0190e4e2de43b98bbb176e1b6456282ef067200145da8ba514a2002c5ae80a116e23c1c786838b11862ee236cc17d0ee62eec5db903b1f422e945dc83930db21c223b9c571042600cc56282ef176a1dcc5d28a0782d634e23b9c3a51e0e25c2393c03900311bbe2e68772866b0e8c783401980320cd45cf8573807636aa19ac019173e353c3be80371945042e017803715cd006600c810b19b1060e01d8cee82172de40e2806f006e31f200cc10b00322e3c01d8d6c8033042c00c857117fe08440c18d5d001600141778c4b150e35bc05a84190dde01c20c1c10b00322ffc5c7800b000a0bbc6258a871ade35c426d802f1aea0ce4584410b80320cd408582ef000a15cc5da8b4b14a2060c562833900162eec5db84db16b915ce3be8183006e001457387271c4d060e1b9818282170cd42b98019000a371c3ac8bb516962944108800b16ba233c2be8f190216106c5dd4759806e388219ac019066a1df43ac8a6f17491d66177877d0ae61d64476890917691d66177877d0eb10cd619a8ba50076376a19ac0190ae6191c5f18dc7188a37d45038a091766106401b8335119d31165f1857300762ed462288ce9b8f38746e38f9497c7306c01d8b4a8eb3002c5f1401980321d645848b8f1c53037c6e4c037193100663ac8019000a37245628727176e151c45e8bbc9b93372413a877d006e389e6598547117a32e26e4c03b1652242e06f89f68eb3242c01a8183805e00c43ac8bb2803337240c180191aba35bc584800b1896028406f8c98803300147138019174a2c8c06f8a6f806e329a00cce29014238843be8a6f15ce0b2c65980190e0e071445e8f351de632e2714ce290efa002c5ae8e3b806e30da714c00b18d600ec5ae4e27976a2cac06f8909806e32c20c1c90b1b9200d40c147598efa2dc20c1c909005e2ed45d986cd177600142e3875914a22edc5dc835d0292060a710c757110d387e0058b5c9b93371c6e482ef1f2937266e48e1d80ca37be17788869b930bbc6b64dc7807600fc5c7806516e1371601d8b8e9a0f15342a48d069b533dcc6d9461f8ac61cec2d6861f0b5d06a62e481a89b473e0c6b64c7b98f6393a6adc07718a9350678f8dfe9a6f15342a48e289a073dec6bb4d0182fe160a675c54d0a9237323a0c74118c9339e2a68d98995b0ed46564ce585ba0b1a64fc54d193d338e2a68b1299c315345904cdd8a9a35a266dc2171e3133062a68e1a98f715342a48e2098ef153463b488b9976222c65a474b8a761d2a4c3c9871d8931de2a48c7694c735746f389851bc119165318c1f17fe191461045259b5a381c6b78c1d1cea3802223c5250a52111a466cfb71f850b9617288cc96d324c44ac4ae18aea24662618238903b10cc3dc80a9204a12dc2448c7a8b7f16fc5b48ae084af095c04c41c98b9627fa08bc1170b8e0722393c3b505920664393881d009d1df648c87448e673f0c3be833a8aff15fc2084227844e1cca65ec5670e7d075e78384c703ad134613a84d0995f14fc2e4900c995b11047444ca188663a223cbc41b0f2d2d065a0820c8b4f169c1cc421f8bae123c216821f0129004e0de8012992f0e7441c474b8746057c3a584cb09ca0d1a649ce411e15169e38d83ab0e4e18840cc84eb0b4d30b61298c2c98f717d40768fb30e2d20062b68685047220041d34c71874e31b621688448443094c1108fba988b10641bb4c3d846e1c42221c44301291b863708f4c96772cec6c08041006a2c4a61ac041185f00d45794afb95f6343a4adc4fd04b2256a616c22104110f6e2e4843507b6180259dc04100662cea608c02f15c5302e01c8d6896fb1e1c3884ae5805e00e45724b77942220625adc4c30a55261e4c388a2969f00e466d401982920d7400c4b4184120b641218319058d0fbe1f78930967f04b47e7812e9633064469d4711825a1c440974afd8072364255fc03919bd2af62a7854b1a0d2aee01c8d5a8f7b19cc3de495b87c6026411182a3043506c635e895b09de06c2557c035007601045604aa3807601045c64a1581be2852539c037191918561b986148ed305243b44a47806a033a51ac5c90eb128ce5c180371909185601d8614904b010462043d78a8620921bac3d706e902f619680bc85d30ca4174483b90760d0a348c2a30d21158610b85608bc70c842f145898ba2162246fc28d200910de29d84369093212410d484387360d1a40dc4c31035193e2b3864e809313b402444dd8aa2237a203c4dd080d024606d8090805700ac2d1483d8986210a3dcc3a11079167601a87b8815b15d4295401d803a1672033c06701591e1e17187869423138c5084a1f8ba23f1a506c11513390a1620d8284811f0a3c04741178ae6045a2bcc5410af1280e18c9048940315bc4ffc2f30a6d27de01b888693db12c42748fc2937b154460f49a1808200d4587499d934210044ce83e51373072c03786f8936f00d459649a187ca0f7a4cec54b0aa226740208d70933b15441f28df687b3))))) (q (q (q (ReplayFast.packedGroup 6 0x3a9246ccd8907de1f5a465c017202e232c46c87611b192366465801702c60cbc46c80df07de23ec2a48555180923ee2a48d9291b3005c01787610a922c3a25ec4bd1f1d232e00b8163065e00bc46583ef1d51232e2a48b42865f15c42638f0702be0e841d2874511962e645cb8ac1065e0bac149866d0a9a17345cd48cb898e057c78383a5005e154c67148c394b21d5452f48c1806628f245cc02f14961d8452048b598e208e2445c9f112d240da442c00b18b120f61d18ca082c7058c41e8ecf002d20f601b8163102f279400b47098596290a383c00b1891161e05e89a68a5b00bc58e40ef81de14b20b1c0170b0e22e400b81630b0e00f4322c5491729190e20b89a68b0f005c0b1803700723ac2031c3a5009e018c3ad41839b3621446cc4163802e058c45c8163002e060c2c2c03f0ab115ce2b785848ab315245e1430d8a6214d48064183861a058c0c180170aea207417785590aea16145d680310a9a2b345ed81eb11110c360b181830016161c2b781c51fda05dc0bc8293064a0c342b984410a7e0fec1a3458782c6005c7f6857500161b644bc89c70b0e28620b1c037110e15d43218e1d038a25f40bb82c506320c6c3e18163027d190e00b8037110e002c2ba8fed0db225e432185491871190e2c38549197d161e22c8405093e3dda2c2c1c51fda190c0bb4573807e3d1c5af80a1174d15662e481c512fa14dc4ab82c50cba1f342d6430d807e2f120c1c183002e1ac44da4183802e00dc358854917d9028e2a68a5c802f005c5bc80a300723362051c01716f2060c00b8b791f0e31f4051802f01be2bba051cb79038a3fb44ab802f061a2bba00bc0a3002e2e7c2ac8ca3005e037c58a4559802e3bf2051c017173e028c01c8d4e8147005c5cf85730146071450889568147005c5cf802f162a006613c8fec802f006400b80a3107a2e3a124c03d0ab1006600b87090032005c5df80a3171e0a645a5889d0e0e1bac1088585176d028e00b80a31766092444585868493005c12443db806a2eca051c0050aea028c00b8a5104920f6c26184f903ba15fc5d2838b1776084c40b8bb687b7005c00c80a304922efc5b8829b0c8a0b2c4428685038a25f47f683a712ae20540bc842d058a0c9444f884506322eec10783da910b15d42bf8bbb11820c92322c88516e1028e002801701462e3c3b98019002e2efc0518b8f176a19145a5883d80661fdc4b84645971e39d40198bb9158a159c3109017093e20f45d240a3802e028c1248bb30c8a222e01a87f781be2b12322c0170146161e37c8bb284931ac45a540a38032005c5da86b1169619142ba8a51158a07147f686d90016255c0bc85870e5e2d74149889f064a083c5dd80a3177a1d0c7fe8bb9174a2edc1ae87f68147116c1248a1b1f8a028a442c03115891da60058c4a8a4b161451b8768805300a40274017802e14943e7c03b0dfb00e46b645258076005c3588c1b1216149236cc70d0de215bc0e28fed02ee05e414989ef02311ac6108856f038a3fb477381768aab084420d86d90f2d149601d847a802f155400b85250f9e1ac437e809f0986218e01c8dc88d63005c29287ff0032155400b85250f9e15b435884c30aff17242bf8fb08d63021401b86b08f9f187401b88010bd322d465c4525800a17a400b855500321f3c29286fd007238a237ec03917fd149629285670c42127c46188030dfa20f6108841911b201c472487490b721adc14c8e3101123a347f48a86900700e46ae45258422021429288c314c6106440185b90bba022444e800b0532312c05a8a86900710642b680708f9f14fc1d28e830ada403a358c88b193117a600c85550bd2191606f81c51fda25f44ab82c50f9a1d741e783fb01d63d5a2f4c1c51fda255c186ca1104f301344ac401780321554186803704f2005c2b383ab03ba1ac200bc5e9000a191443182130d62298c06f8213002e0a646b98bff0842228c36cc7cf0115005e1098017084230844928bfe8c8b405c21788fb196d10be1d284c3204e20f42178803070509e600280190aaa0c3401b86450bd209e4310849f10c6084c35880df0dfa1b6414c9019150e021c1b8c3711ae11b6610988851c92106c60c46b18072326213cc0190aaa0c3401b86450bd2218c47d801901be084c5318525004e112420b8017053235cc33982791195005e1098e39067e1c3441586730afa1cbc2fc86b10112005c5564645800a13442f4800b10c623ec06f85250c8a0a645438c4b1ae2136c5ff46459c721c1c26486eb0db21e5c32248fb99321d5465a4863807235d2186c555061a00dc30e8cb70ec307147f689570c8705e4321461d8aea1872186c0190aaa17a401b801907de15d416587ad061a380c658902b1c0219cc06f8ddd1c06307401384490842232a186c01907de15d416587ad0ec2084c3668ca71bc219cc06f802708920c3460c47618aea32dc6f188ed01be308a1f7c575074a12243b0838703ba409440e83ef10591d862ba83a510c60e1c06c876090c715d41d28489070e140628088628bd3385c2f488c3807235e22f4c5e91c1d18760ee804d1fd917a60028ab30c3a17a2432c5750986247c0ee84ed0781210e2ba81dd09ae206a2aac0390aa91c9e0198b2c8c870a4c19245559086001439388fb038a3fb44ab81790526227c1078211005e2c8c596886515a6) (q (ReplayFast.packedGroup 6 0x1d0c5cd426f8ac60b2c39f8ace838f15241378b9d172e128c0e3426f86b21b64005872f12f22f5432589ad0e45071e1ac864b038e1cb41a686a883ab295452f8a4f0db2002c4bc8875149905ae02085490eae2e5207ec0530082006401380170a922e5429f8f5913bd014e00c805302c6009c00b814b0ab1014e02980270032058c00b816b01fa15620c1c00b16bd03f607e81830ace1cfc4ef41838a9215342ed8bd50066060c7af83e7159239d406f89ba83072f645678e7501be2d5207ec0fd098e3c1c1c59043030615342a48ba917a61db4332872b0ce2136468041838a922f3a0b5c027002e156400c853f004e3d7c4ef405b9592037c5a8405380a6009c00c80170c8a15245e18549179215d42a4805b02de2ea452b81c50db2002c1ac865d0e6e2d8445884591cc9016e2a68baf14ba26344c5800b0db20d645b287370e5e25e422c885b066610141a7841506e9014e0138019002e15342a48bd30a7e17142af8f591721009e01d80390032009c2e480170a9205ac1a481831afa0f0c2b781c51fda22c429b827d063a016c02987be830717240a4816282d7005c0b18019004e1524218814b1afa172436c8ab51bd20d6439b872f0df60d3a0a5c5c90293409c2af40fd8a721b0a013c0390076005c0b180271dba1ac401785491852037c59b40278032058c00b80fd1d4a00bc2b68a8d0a9a15240138b0f0292037c60241499c8e051e0058c4e804f009c6b140fd82c6005c017854901fa07144ab8fed02962cf207ec0170032058c36c8737038a255c7f686b101fa1524017800b0bb615340a38f590cba22c41e181490297036413c4149964a2b741ac8ea6828f2d1406f8c3081fb00bc35885491492037c53240279ffa364200cc0270032005c2ac89b1008203f20a2c66509ce196a08dcb491c9503f62a485731729009e01c803b0032005c76e8573004d028e0178b0a804f058c0138019007635fc35880df1855009e00c802f00762ce200cc163002e0bac00c82ef0986009c05180fd0426051431081470236230a0a3cbb10eaa2eaa0a2c2130fce230408dc08702d61cc207ec54d01fa2f6a051c027014618742a68b9b01fb15b448c40a3804e05140a382130986028c1ac854d02362e6c560891901fa159c5cb40a3949e2b840514147971a2b8472c414597322b8446c40278072009a043c3590986269c199841307162012013c027010e051430e8147029215b41ac84c30c42077448c838b06661cb427b854d1b2e037c4518c0882930bbc2b689191ec1051e2b689191de9051626188b906b20cbc08dc9591e8a0e2c0a34087804e130c155861d0a9a35a42e78e5d081e039c50a4027804e18742b6891919cd009e0178b1115c215345a3401985d6058c00b8019004e021c098811b1c5a271c20b814914be0a6471c85dd0695046e5d68033159a046c06f89cc82372f2c0b2890b02d6159c03880df12f5021e0138f07071615c404382130236051452a835902d6051e3988332828b084c503411b898e00cc561877b1cb1021e2638033159a15343bd8bda804f04c401387610262009c52d8bad06b2253c36c89570e5e0ccc1c580d912b1009e5c98a4f173205245c64019807200640c18017004e04c447d86cd082e05244ea8a9512ca0d2c10986b70bba047408d8e390d460754167829504e215240a5402785d6006401387611ac1009e00b816305d6060c00c8273064a010c10983730ec227546b589d308a235941d5862101be127c013808708922ff472486b5118a09bc2f982cf052a19d41cb8147028a0c52228c16305d6155406f8bfc864b1d84542427385560c9409881490ec2240a0a4c3590426281432184171386115c42e81490e621cb422885dd09ee38e413986a2864b17ac36687f2855700bc3b08b06803300e41758163002e0aac00c846b1b11006600b816305d60aac192801702c60bac00c83590c7e15b435389a701be3afa353c7290e5a1cd43a786a708b2002c628463f82c611ae0e2879304f203644ab40199ace1b644bc846b080a127c00c446b88b211aa192cab715222a9c2ba88ed01be299a155c7d7064a3e44155838b0bea0f0c31f8359005e1b6439b800b069e116456f463f805e2c9a235c00b18d10aae0178b271faa1b620c1c2eb02c6005c0c18039098e11ac31f8f0d0556361c6b28a8f0ef6115c6cb463f9e0e0e2c3a287ed005e2c34774800b15ad11ae783838b098e15dc23582ab0ef618fc7e58cdd1dd2115c0058c528ef715c44d58e8a8c7f2a145458ee9001629a2235c577098e15c43a2877b0cca00bc5838b0d1482115c589418382c6005c01c81830c7e3c34235463f88d60aac6ca4183898e191c2bb846b055615346cc89ab03050aae78383a91d22131c155806f057e120449f446b8e8a3e42175c16305d60bbc27c842f202e009c42181ad11962734235863f10d6242c492896900662b2a4b4c75500662b42492cb970ce62e72485cb9917ae26145ee48cb82c60bac4218017007210bc197c02f0ada24646714325805e292a175c8cb065e005c0b182eb202e0c94109854917aa26145e7432597ae2f744c28033139a037c56642eb82ca15c42638f0702be0e841d2846b0a922f44192803305d60a4c336854d0b9a2b3a46cc54d17b5232e01c832f802e0cbc4d887610c890cbe00b8163065e232c46c88fb8ec2) (ReplayFast.packedGroup 6 0x15e01b8d03038607140d38fed12fa00140bc810b03160264127813f044e050465b868f00ad06e600b89390f2a06e413789e900ce09c62a68a2c84df1e5449c803900ce080e01b8c9e83731e54033897300ce1e5443140fd807a2d5a05ec00514da391c4e18be9208e327202dc5750391006607e805b0032005c05e8ba70a9a2ebc3818aa2817b03f402d801713ee02f40d3c1c50ade1c7207ec05b003238b400b80fd0032016c38180390a92358a07ec05b0032005c07e854d181503f62b681c50e3a153401b8caa80b7016c00c80fd138e00e475240fd802e1c0c0e2856f0f2a03f438e88870e0600fc660405b800a00640dc805b034e19140dac0410ab1069e01c818180763b720b6c041178d018e0058c7480b7005c0ea81a70ba2097c49c8a03041a082416c8293058e080c32280630066016a031c0170ba21cec2b681790302018c1d2868514623d54027405b841e005c08e86ed0e0205b40da8a31050e090c042854900b5080e00b81d50ada174412f82090a161a341068293127200e40058e2b08b200bc2a48d93161e0c4c1d28394834f069c01c8f7c83ab172c7f741c780721fc20dcc0170e06006400b81c50ade1e5407e871d110e153401b803f178d006600b8019174a2ed44ef8703171e1dcc0058b5d0e062e3c12f85d112723fd429f8005041a0b645dd8a03176e294416384db00661fdc5a5406d80662b1200cc01700321c0c40180170ba21c0c12f820d007200dc0178c99161200ec6b6856d074a03641c3401980da005c00c8803038a15bc38e8a6e82d700cc56d40198032005c0e2856f0e3a27dc07ec017038a15bc0bb82af1fda25f438e83ef0e9606cc3b181b9147222c2036c0170f2a24e400cc0391a05005e00b8019129a0064036826f002e00642b681d501fa2464036827c81fb01b400c81c680db09c40e281d502d603f44ab897d00da0aac162406d8ade077430e8ae100da21920eac0170032080c00b8019052a05ac0ea800b1a0e33fc61f81c5055600147f6897d005e152453b8af11386216c165818b04f2341420982f10132205409f86390fbd0aae18c831b0f86125214ac017003203f42a48cec828b1a4c2e98145081d09f62a68abe838f00dc440416b84e205ac00b801903a905ae00b8019038e0b2c0b540fd800a03f2139c5bd06dd079e086885481fb006407e8203002d03f607e856d03ce0e94342875b070e20b481241e7801603f40f3856d09f20da40ee83cf10360e84086831701e5079e00c85be838f22f468340fd838e03f40f38271802e0064101426f80762d3a101c03b19f5079e00b801907de075601c847881fb005c00c81c701fa075429d80bf1a0d075600b80190eb215340f38cfd0082337a07ec017003215ac1d2868501fa3c1c259851d01de17b4005834109a6125c2bd8d06838f005c00c802f0a922bc20b5c019007216fc017877d15d9058e2a685491be103f62b884bb070e0e241e7897e8033001400c40bd807200ec6af4087807200dc64a4053807200ec6bd40278222277a00cc019102e00ec04380170032058c0138eeb0ac6130c48c862100a5009e04380170032009c05e8743121902f60438cbd002e00646754027802e0064013808701fa396c05e8db7040636f205ec0170032021c0b1854902d6188406f849f017a161c396874f0806370a0b5c01700321f740178b1f1386002c56c40fd80722a0c0178708810f00ec00c801702c6021c07e85c902923baa07ec0170032009c72d80fd002e152400c8dc3002e1524005801918ba058c00b85490032391c0178c1301be2c6a07ec5491539021e013801902c6005c07e816b010e36f46d08dbb038e370441a811b181e07546a8888b01be2c5a0eac56f0a9a36fc2a28888838f01940ea40878ada0bbc261823906d207741e183cf11d60d6404387290e6a0d3c2a6844f1baa37646e9840b023611142168c1682d7005c0b18019004e03f40b581c68407270c44241c79cb6002c2a48dc3038e080c6e889c318bd080e1378c610406046c339861117c2037c56c426f9386391c0178b1f01be30520e3cdd71386318a0b5c75703aa1d5c00b8e911e0e0f0c1c5816b06b20ccc3948735069e09bc22c81c684df00e4383416b898e15346d386050cc903f654c856d01fa24644ca40fd953e2a8454b8a9b082e03f455286730c22290c0b5856d1fda071413c8177093e0a4c3a640fd8efa05aa013c03b004e14fc00c80fd1ebe3d640ea40fd81fa005c00c854d157503f600b801901fa00bc48683ef19c103f6335802680a71534029406d9fda07142c881770b5a22c415a87b4804f00ec00c8163004e01b401c802f1aa210bc582406d82c6005c4218eea804f00ec00c8017004e405c77540278032009c0368dbb01fa00e46ab40fd87de14b2036c01900da03f20e3c0391aa503f675c801680db03f4013801900da071a0eac0391aa1071e00c80170a9200e46aa406d802e15bc7f6897d0f5a002c77581c5002e0fbc1a981b303d206e409f83610a92372c6e78c5d163619cc22c806d0f8d03f60138019153203f40b5c039150503f61f7802f1485009e00c8163002e15242a6802680a700bc59040279b72154c6e6401980a6009c00c8163002e03f4020816b208638b41ac8549172a1ffc36c872f0c962f3a0b5c04102d607542a48ba91792153401a81c704de))) (q (q (ReplayFast.packedGroup 6 0x2eda069c3df0aa2034a1d8cf5909b9034e37c854b006a034a14ac56f036a1be204dc1310019008e192809b004610dc80b409b80460a5404d83a187be0d4e2a58551136d026e2b1853b059222441da8cad087216642de809a852b0a5406f8486837700e45de4023804604540dd835280470c942a58551004638221cec033165d008e2a8854b06920cbc01184dd063a36bc2b687551ffa382a1cbc033019d008e0bf85510a9604c4011831d1c1619cc1cb86ed0d722aac1ccc001124d0e5e09884d9007234044708974872b3fd45de43919fea2ac21c4cff516650dd60008bb886e301041af4361806a2cba1afc03316510d5602080391765082e10489f504150ca62a5872681ef15440208efe811f077c1138441029a029c2d188f9046e03dc194808e86a71544782434f8a9e154470940a3852a028a1a5c2290695028e55780a31721081e00381a6837704c40dd832f04e2081c4b7850d0a9615446b8861b0e4d0d360198b348697416c1054271805609c2103c6630a860d247a0820712de0c742a585511b5e382c6fb8f33124240b433984a3165a0a4c0bc839106be1dbc2c142078692150c7a08229025e062435e8eb51e6e237c04c82af040e0bfc105853502ed0d262a585511ae20cf60208df68667266c5d9432f8a96154467941bb83761372138c14d0b4609c40f4902e837701440d380390aee0cbc2a585511ae206ec6fb41c38f9211fa0ddc56f0a863d043d187b101f60e6c0e1871703763b1c24c8095045e06f428985ac865f00e42a183250a96154479989b6864b154478e431d8aa2152c7074315806a2d0a187c1bd0ade40b40bb82b583120ad404c42f59e660bae01a8b1485bf150c79942d38a9e154470c42cf8a960b4a13cc32d0dc1015e13c805685973df468142ab986a2bea153c5d10d210a5601c865884fb17146164279806e2b92138c2371d6d01261fa804884df002400b408f892e023a102c0ad105e127c7f141a7802e08140d38ccc844f14ec113405380a63ee2113c3b1087e0d1a0dcc569037108162a581a719e5080e1548194838720ec828834481f71a6407d41b98a760ed41cc8199068e168427482de836b17444ff41a7802e39020c1c04119b106062b685cf0a6e06044228529073620e20c0c429067a20e20b6c4f91039025e1e7845480a7287c43c4019879e0e7200bc0170032275a00bc01700a60064381803900c711e466c40538032014c5bf854d16f1014e00c801700a6018c0d38abe80c70064029803718fd014e3678019802e00640318703012e014c0b681b50e06025c3b9416d8c8a2e3a031c0170032014c03181a713d604740b6854d0ee504762eb814880c7018c243801900c6014c08e801680c70604031805304e10606031805312e1018e00b805303060dcc00c806313d206020c1c017118e006208ec9eb0f2a04720c0cbb3171e0bbc031405791d22db2029c039002e00640298703012e060402b4053802e014c0d380190bae052401d8da2823b002c2eb81c50ade047417a864917461c54281875c823b0cec23b873280a727dc00b801900a6018c101805680a7014c00c40bd8072312a02bc03900ad025e12f8ed1144623542eb81490abe0c3c1e28fbe80af015c00b80190076025c32380bd1ada1c0c6fd40bd8bae05246e4870300c5025e102809712721c0c6bc409785de386202bc03b002e006402b80970dfa175c0e2856f0a6e02f443c847a817b1c3c51d40978072182403185d702923722031c6e9023a28a202bc2a700a70bbc4fb40198032015c0298bc1002e018c2a68bcd0e063cba031c05300322ed2029c1c30032015c00b803b1c361c0c02940198032025c03180570082005c01f8549110e069c5ca401980c6015c0c1809700c6006402b8017017a2f1c0028a531c8e270c5a69047178902f62a68097817a010404b40bd80ae018c04b8b8f002e069c37c409780c6015c5d94063807600e402b80bd00c6005c3818edc80c702f40e180571b0206e40318e23002e025c22c847109ae069c44384cf06a908161028e230e06360a102c9390f2a36020e1c54d017b02f402b87ce83731e5400b40bd80ae005c0d389f680af015c4e48039002e015c05e8ea50e0634da08ec1c512ae25f40e1856d049e081404c88bf0abd02f66b781a71211015e00c8057017a04740058a18823b005c0dc854d023a176c4e18033138200147fa81eb1479047600b81b90a9a15245e9825f0ea23fd410783e7006605fc784811d208e1adc75e8b50837315342a48bd30e062e5205ec03900ae005c05e81b9001638aa0dcc00b0e0631da05ec0570ada006400b81b913863ba41c58037070e1534113826f0ba2097c05e80d9041909be0028a92844f1c0c0d388a48373015c00c8017006e00bc2a480050372326c11385770a9a36447fa898f151a411c7238c04844f0f9c2af85cb16222a4406f8e47180d06e62a48703034e153466240578372006402b8bbf1c3e005c1138b8f0ada09bc5dd8417007a2dc469c85b900662b140028a5101be336c5a5426f976e00145288e3d13be411c5a54227838607140058703034e3fb44be8b5d177a2dc40bc845b08ea1d2401886eb158a04640c581411476026202bc0390032005c02b87690016069c71d4057802e015c12f8703000a1d44543820f044e105c1b842279aea35c4823852517fd) (ReplayFast.packedGroup 6 0xbdc183853103422cb4025803507bd0c1e168801085ef15442a58d7100662cb406f82f5807a11a20aac3710aa205546b6409b83a204c404d85310a9615444ba80391ae206845bd409b80220b4404d42eb9ff236ca168cff909b909de4918d5c8137026c2a88277055300f445042778aa2028e4e88c988137037c00881310136028a0aac5511ecd030e1af8d6c815710d411b84fb0156025204dc4c3001a1184735883909da1862008c01101361af42a8854b02aa030c13b83c705da0f7a0aac0110452026c0aa84dd054e3a8213bc54b0022154404d86bd04ee2eda008c5510a96008c6ff80111bbd0a0659580351be906860c888190342037c80f41258a62083c09288b2818708a412086bd1e82030c426828e82e3062409581e302e109b60aa828e84833cdc0c8892f0a6214cc093824102e60824140826d10f9004600884dc851f3e5c69d40c3845e237c096407f831e0aa43af401183a204542a5855100fe00443528f29000e0c746d784170d560cf2008c00101363d043c7855103a204c414780c30ade202c4c18011025a34ec46f8e611202144c0bb82f70645004604d81d10046083c117801102ee012c14984a5000e0b4417a8daa85a3392420b8741014232da061c09b0aa2152c1cc8f37000e36bc5968035067901fe2a8854b013607440118131018614c44ba802f165a064440c807f0482068406f82c48187030c04d40e185d636aa061c5510a9604c47998cce80ff01fc00180e10186150429982d108d5030e18f80c3163239b2168c30702aa026415ac18f05ba1d7a070c531046604944c1407f8a8214c424a8155056a03840ab80c305a2110c2948491005a037c03f40e18a8214cc0708307860e0d8a070c0e101310ad62a08531077e05cc15a80df0242030c16884430a52124403f802c892b14c4117823308f306f415a447590121674434447385fa1dd2235c531077e05cc0bb8191058a0bdc4e28d3a882b147427f888e86470c8c76942b582ee0ad40b94399845e08cc18740f18ade06f434d80f10de616b204dc023013609262a585511bbd026e04d866282c308a475087e304ba339204dc161069204c419283990a96153c2a88249064a026c0ddc83712c224f204dc1bb013509de2a8854b006e32ca124cfb5022a3ca420a8e14837715442a7904b0375058633181610aa209da0b0c34902c200042a888db0aa2000400d8249000611ca124c003189505862a8854b069209246d7801b03a211ac0a685510a9e04c40b081a5051e31cc0ddc0070375058623585510a9e04c401c8975000e0584639446b8a823d7c23e42498aa2152c6d785510692008c098801b04921d04006856d132d09261a4832502d615440038039049105ae00d855108d605aa239c551125911ae2a88007120d0a3e11b85a3029a15041474161829a168c65e816083430c8418f823303423a72147c5c5167e15e414785fe88af00e45e141e9846622ba0d7c55106e23da20b0c1e9035e0c7c0b041d183a2115c260809f08b713042e98f2d1fae051426e445783a20d24032845187be111601f84688577264c5d941d1888a074415d871283a30744167444583a2152c2a883251b5e08a430185fb0a7a13741e38df70b82110601c8bb6887f01046d544158452162207ec415007203f220ac7f516b1103e626803916bd0f0e3f487ee8737217c09541d18aa23c3c2a881d107360f0c0c881870a960f1e01f8cb28787152c596802f007e2edc3908cb2873715440e883c3073609da1e1c3c30322061c003854b11c632ca1e1c54b165a001c1e141d183a213721cdc54b067b31bc00d8df683a30c942a881d10a9614f4428833c86db2514377436385fe1dd20e8c55103a213742a08f1d0a963d7c19e432fa042114c76341d189ba15440e88f1d065217041ef803f05ab037c2344277804623220e8c55103ea04c416a8693017e0cbc0e8868512ee23bc81082771d590cbe1948f1c85ab07d4098856b02ba0744051427784ce2dd20e8c1d109c2037c1e3415d8d26173422985b305420f54283884a8047008c506832f02ba137211dc543076a06944a387851d2a0b540b041ad819e00bc5de415d9cce008a078c1bd0b65008e01180f10a861fe426e40f1804610cc0788fc30c9213fc0ae81ad01d626fa0d6c3a102bb008c21980f10c923f0c27f85d7061a1ee427c816d01da0574247840f074d05b63dc830d087d0576078802309f204c43dc84331f86175c076848f074e0d8c1b640f180461054078815d01be13340b680f1110e00f423e415d865e008c1cd813108820574011841502da001c11d8319063e0b0c0d6854b0aa20c747c582771b5e35c414c814310450e6e1cd89428883000420a40f1861a1ee400384f9000208ec078843f874a043c3ad40f1863e03c220ac16d02f704c42a5855102f625d21cdc5cf09b90db626e843306da00321b1c36307360d020b6c16d09b908ee657843304763ecc064416d80460c343fc85cf0a76397c0b68373099a037c07080d902ea24d40bb416d804610cc2e7840d08ca117c72f830d02da138c07c83df081f1c5c82b416d804605b41ef440588ee11ca1fac4770c510f162d685b307e60f52011c0d3004614341e243cf9ca6054a1e2c02301a60f141e743ef805e00c45b843cf8aa204c42a58cce878b15d41d28489070e037c28043c3805e)) (q (ReplayFast.packedGroup 6 0x45e7838e91098e0afc03785a9022d025e25b809681c30f7c2a8854b02520d4c07081151e523cca070c12906a603842a8854b0006045479986a51b5e0e3417a41958946074a070c12901c2004400182490322150c74983d70efe065411e40e181c2152c18a40e182521e3c0708249025204c42a18311148d0a060988a4681c30384140855106c2085420d8551139600d459a40e18aa20382140c2df0aa20a0217ac21508420cdc39885b901150b7e0948003022a153c2a585511b5e0bd410a83df07420b7c1248f330a621a9440c86d305261b2a16fc2df02510bd670a8f291ff10ad62a18f370efe080c11e416b8a6a14cc4054129864a00cc18282f5056a15441a48129003a05ac5954305856a0d240948131049210dc49342f58aa20d24094801d000619ba15ac349025208ec00e81310b9e0e5a094c349059a04a415a84dd0aa2152c008811502623ca435281f303620c742e08926856b00441a482cd056a154409482f5184a30744288e351056309c14c874d093e24f40aa42f5869215b416682b50aa204a42a7830510a20bd47024305860a15b401c833d0362380c7ae8bba867b15b45dc8f5d1c010c162b68e070bde00e47b141298aa2152c09482a78a86377a094c551069200440948c190f3e00cc5694129856a1544166854f069204a42b6879f1bc2378c6ee82a7042a106c2ef8de682530d2416682b5026204a44288396825315440948033166104a62a8839d060a106c0944305842a15442ef834c856b0b342a8854b0692004408a82b5060a3ca4352845b03e606c418e4305860a3fdc61243059e5a3fdc2a8854f069e0b4c0d88e14860319cc10a8421067d0ad615a834885ff3fdc1cb42b58aa2152c26e82b51bbd0b3600182ce8593152c6d742b58a863fda128ce4d085210bc3dc83a507960e0c4168079126101d603a8029928e06941da8029059101ee020845680eb069403a807a83df044423e41b1842a10842ef417380822ca2070c00301c104a60198b2a80ff00e415a400380fe000c2a8854b002213740ad80db1bda11a203fc0030022036c0b984750022036c0d8807f01e615bc50e871d03120c144f98099059a094409440f38a3603ca0b9c00308a20ae449040db832213bc0f7853105e62d4c0b982410bc6036a0f7c4ef0322202c3bf855b0a6a020c62a81ef01320abc7e482ff0419000e00183248567153c2a88de480070d241528003002207cc3cf82b285eb00e477c42b38ada04c42a585511bbe17bc01c83d312e90a962a585510e4d08ee2b3872483e7152c4de41e38ada24f441b83d3039e137c2d9869f0995000e001866282ab00e45a540c788361b4476040038bae031c50080c7023a15440018154805b0f34016417184460a92091c4150ca5031e063846881b7087404c40c78aa2000c01888e6808f2c240188c98805b07040f9806a8007175c0088131005a020c00185431e5619dc38c842904460874023836306020ac406e84b906ca223407c40478a861c6410e82230bae3cac2148677008e078c04c885f133207bc19e408385e60ae4277877f20123f240b882ff0131000e008802d05ea020c001847c81070bd4016808301b611f2041c2f501063fcc23e408385ea11f47da8131005a003400880b108ce217c21a8443098612c41db807901ca13c41c8407b8476077a016c07b005a09040c88fc1145608740de402d80f60bd4008802d010611f2016c2f500f60044098802d08f901ee00880c705ea01ec0008551104235b203dc01100f6031e120822308c101ee03d82f508f901ee03d81310122004434580b10566031a03dc09101620044098807b1da2086c12e812280f702c403d82af0546226203dcfb50162175c098835f00f5020e05880831da2086c12e822310be239404c408381620bbc7da8ce50bae0974239402d85de02c4016807b0436020c091c223018f0e64006407b858e088c0bd402d862e1182001cfb50006039c1e385d70162031c233885f1422086c11183630132048c03d804f06ce00b2233c5d706470974191436789160d9a230c933119911367e189fd0e65110e02780e500ee0262203c4071282113221acfb51f8613a41e3cc8b06750e46073804f07220edc7e183e9077f035c035439990be356c04c439193f63edc2f8804e867b0de400683b308ce20ca0f1c2b1067a0032023c5430e32087411185d71e5610a433b80470132217c03b899918aa0de40f183b310661414283806a808f150c38c82230bae3cac18d86d713323edc18085d70a863cac21482b10722011c0268849076601ac1f5834287230c0415884b901b90d8e04c885f1cd10d7e12e869b0ee90cf612d8ed086570e54000839086470ac410642f78842179a17ac4dd01ee1d9417a42b5807a23ca153ce8b1bc90a463dc8a170e2109b61d1829102ce0d1c1b7832b0c8107462b686c48137177469c40118022026c114870509ba02c44a581d10d7a0904151826d054d074604d84dd0a9615440e8832500662cb406f816082f70c8416d8e9c813715442a5809b0022074417b8531067a00040bd81911cda0ad419184451bed0cf62a58551013604c45968001060f00bc4ba42f7860e026c000817a8157150405582f6864701fc23c42b58a62409c15a898285ef10d411b85a30b92146414f809483431a1445a409b8aa2152c04d81d10262) (ReplayFast.packedGroup 6 0x4bc31985bd040208a44d9820f039a39ec00585d904c61a6c15180ff04ce089c150801d04da113c314862d06622f245db8ba91dd22d82198c3310a922e92198c5491426149a136c26d078615241988bb484db2f241988ba8844f158c23f83f50c9e0f52100c0170a7a39ec1ac85630e76023c13681cd0402089c09d8343030a0eb421985ed087211dc34f847f0c5216b42ec85911ca909b629e8e7b10c20a344cc4227802e14f40028359011e09b41138563062e107c21283ad07ed08060e6808f0e763ad44cc813f0402098c30f85d90b223282212c1cd06de0a842d9869b13bd0d664ef82918ac6005c29e8e8a8347152417e80cd008e0d6400189630b0a15b41b68061000a068c4d984250aee295c4ef8bd503020a6c339827b052208e44f18904884b0bf44f24359802e260217ec5d712de258c00b8359084a3eec76882d913be10d428582fd0f8110964b7896306b7097c4ef4359802e0d644ad86d486b30c9c4b181f502023d6a193cfb5002d0a461ac835b1751068e0018963000a068c2188047015617242a080c504f6277c0b78291174a2efc5a58b9f176e2d745b88a5106ba02d414d87fb0ade0182148c5410b92011c05584310346277c0b7827b018a15244dd89e517522d845ea8b7314ae15bc4ec80b5053601843fd41a38006002c4b14137826e0bf43e08a30828b130c27c815f085e0a42065cec5034d011e19384250346005c7ee82ef0a6215044ef8939028a22f406584c5008d0c9e21282ef17660c9c4cd443591aa28c47da81370a1510962a481a3002e0bbc5e1803515921b6c4cf44018ad6051444441a383460bbc5c3861500ca3cf20d1c003080101fe29e812d025e068c3e040478c5e011a02bc07f00ad105669588071a610f960198c8086eb00e479e8d0e851b14f41ba428985120a3409643a986da12f41d4436d84de07147f6897d07ae255c3e6851309fa0b1212ac04b0d0a062c1d2808116d105763e084fd1bfa08a4820828e8197005c1f2823502ba06fc12a800b0195095600b815106d9032e2e683e5046a1a4c20a831f04aa13844ae8625058208fc24684810cca131406544158d261734377885f024e283c36342358a821a2411a839a87cb0c6c0e686e708a63ab21eec211113d0a8e34d83d6832f0a8c0ba8177032e06f21e5c4fd07950f5e13781c51f4a1d721e5c1510d1240fc73d813f0a2a04b21e4cf4904dd0ea61378fed038a3e9c3e68513207e1092129c52b074e089431d82530a2d0e861b481dd0792038c1e043638cc2197c32b8362873b000c1f24397842621da1cacd1d0a92346a1c8c53d04d90dd63e088610cf90abe2a882af000628340d3837313710abe323837485470a8c15780128713000c6798a0d1c1d0dd60018cd9141a35e21b3cb89000229fa1b2c54d1a410d8e4ab893f08a90d866408c410142342a1a9cd2b069b152469e41eb83d62e0a1a4c11504dd0cf66a48bf706571e5c4d787888653105c6988fa11a690c560178b0286232be416fc02f17090a165fa82851a610b261648c1116d50b2601887ba844b117c3c842218ade2224110887883c700046e2416982020c9208cca010df104062a882c901ef0b7c2a881e301ee046419481010072283426e8cbd07fa04c42b6897501f624f41e9883709be17bc265813581be07ca080c03906520c542a5854f141a000c195816902860ff4196856d062214dc20b81eb1c2a0f9c29788370202287c0bf838b007a160465b85b5044a04d404c432b8a9e17447c2832a82d30c440b4855e862b0ca401c8e35062a0cae2a785350a6625ac1e98394862b38d400183118ada157c4b583d303d505a60f5841711a1046607b82df0aa204640f1413587a607042d741198622152c08c8dff0b9600f4400833c8233152c6ff854f0bae00e401e831502860cf40bd832b0f021e2437b86b702321f2c0b4820f0f1a04d219ec54f029232e2195c54f0656047465c432b86561d945b8852f19690cae5068765197632dc4518bea862b21c4813832a8623153c0198b2b0712409c317430f86ea2ab216fc131059b000c64942a58ada3d72118c039007a2dba0d7c801035d078e49581e3049106ae0d585571d1d078e07b861b0549074e0208cee835f15b449e83d3106e14bc34284b70b5506860018abc82f715b40d041578ace2d6a094c03d194d04962a5855118dd04061e98837039e078c080804900d5000e00184dc802315d443340038022000c070c5411ebd00461ef80110006150479980e081e300d40208b0881c3010419240d5863203c2060c5410b8a225406082310c722542060c895031e0c3a008c1af000615041d84003800600440f94003825203842ba81d3101606443d88fc100060b340608305037a055c093831101aa04942ee879d049103567518db081830b340e980e1025215d4405819110321ec40018011026205ec16f88571f820a4c09886850316072c0de8081001a013c62a8a1107160ea406a84550c3203043f2879d0c6a17741ee417b863e28ac0bd42cd825203840e98311083615d440c8293059a08547bc431183a6038409485751016064440c8003060a198c183c575204e0bbc80f43058aea0b7440c42df825203840e981911f82072c0c586850aea206440580110102013c41390270cc50afe2ae82f683a704a4070854b0aa204c4596850d060d)))) (q (q (q (ReplayFast.packedGroup 6 0x2428e83b9021a075a049c08d04de14f40a88093098e3a440c785650cf6166c2d28668812705440c380e30185023613780e30a7a03c47f081fb1ca203fc15b8fa10a7a39ec7f0845d025e01fc3a3827b18f6162c005810308e20234049849d0c9d07ee2638c7a81e303fc0fd81fd098e03c20fec2b70cd20c2406e41fb8b1e1b9a078c2b70aca1a5474386e70b1e16f433484bf00120f52071c0e304de06940c980f081c700d4071418f855a0adc0c741bb8a7a09ba071c0e302a301542b2826f0a7a251c43f8785029e07640a881898b8e19fc740823482a3037c36f40e3965a151c5998009052101960a88065199a3e84071878f02fb0384686415180ca3f74666406582a234ac177806502b3114c09b4151822a01fc691864702a204dc3be8f0d1e0e343457c838b02fa0ca477082131f420a2a0a8c0411a1a1cf4390831080ff05440ac877700fe09bc7cc41598eee283403f8abc82a3154403f826f0eee100a03fcfdd00fd05364aa8185075a17b203fc07f00061e3c19a844e81c7000c02a80e31a5501fe0a6800500fe03fc21c81890dce09cc4aa407f829a19ac22380090052159419a884107aa3a1c3c3807e829b002c29d8347075a0d14002836f02b2053c0a881d90a760d1c39d83350aca14740048139078a197c0a641598a760d1c1d68891068a001439d878f066a00243bc812b06d60dbc373851d054203fc08681590cc212ba0c4c0ff056e0eb42f684bf0d2e024c33485971d2501562ea8e7913220af40fa80550e2606240808a0d1d75062602a82bd0e2609bc06f899100ce0aaa02ac5fb1d9a09fc02a85390a7a06ea02ac5650bf63b3413f80671fb20624172805503f60b847d0824283f716842cd83f30e3d01567668565057a17542fd827f1fb20b9433383030bf63b3413f819f00aa06ee1718242831f1f0409541898aca17ec766827f0baa0af448e866d0d023f6412140e397ea038c691845707163c1c09b81fd15f2251c43f82870dbd038e1458bf51a36085420d853d00ea2be405f8d331442093462140e181be0f6a010c1bb15f20e4c2bb83fd022e34d40708bf50d7a346c034818905d2038c4ac849f082a1ab411b85a308260254300831100420eea071c32d0aee045c69a80e117ea1af468d806901c60cb40dd857701c22fd457c839307fa127c25a84150d5a0f0411b85a3082614a404a8311000e0a7a071c575123e038c3f040e183762be41c980850832038435686f5093e063c3c589588377037c5fa81fb08ae0e2c0dd8d0d0aea2ddc4ac41bb83f60a2c0dd822683f7037c5fa841900223434100838b0d5a00e424f81fa840300446868039106e258a034c6f51f820a4c3c78d2f0f5e150414584170ce61d3419f849f042a11545fa80df15f201a410041fd871e017a070c419066e1cc42ee829308ae017c09b80850bee1ab424f80e108b607ee49e896281c3346c0fd81fd084e185c66680e11a65115e02f813707fa0a2c20a82f5093e346c2b6893d070e258c22b845b857216ea22bc085087a1bd42dd405f88ae346c02f833088af22a469a899108a5017e2288457000202144548d3500be114a22bcccd11fe22a40bc8d35030e114e0208d0c88a300d457c444f80ea0aaa21bc0411a1110d609b81011ad9109e5fa82111a3510962a68d3e86bf17441af441f8202346a201c5490a9a351a200c03b12e90ffe6928d2284eb008c13a813687ef15446ba43e380720b2a1edc03315f10f0e01f8f3e872300f42438c870a9a05ec648437582f6345a144c28901910d6e020813686b31314200434383222252198c03b12c50c8e01a8136858700fc09b42a3807604da146c0370a1a258a06dc0db048308a4120428b9d3234c212bc6230c4e1f3412b426d84da14ec088854707fd09b629d81110d82351a133c83d0a76094480b424d800e080205bc673122d022621085490426392c398872d0b72177427b8f19011207ec0fc85e5016e0932115c001044f00e44b14201805e258a0f3c81f12a505be2e8832282d30dd44b1414d8a22037209bcedf1a5104860fa8168804b277c0128fed002e0f8c090818f05e228a2012c9df13920014012806d0a9201ca036c06d171d009600b85431c5e047c00b85411366150c20b8a03004a2edc00580ba804b005c2a089b3004a1cb43a784170a92100c24f8b8f002e15040138355007a002c07d89ab03ce2dc2012c41713ba009208fc11f0956277a08fc35b002e277c04ec223045617442858137041901ce56480331729009e00b853d004e005c002814d14a201cc5a5809d176e047c4d9814106b22ed420d816f174a002c2db8b5c82df00a41c883db1589053608f89b3002e01cc00285630a7a277c0889043001615245a88bc916c2031c10a8e571741047e00b89df0ac614f40b740bb94ae2ea45e4885b16c1027608f801713be002c29e809d128e01cc1ac812b0326067443082f109fa40fc161812d051602ec25780568177144405d8628823f005c29e8778813b073404e4073802e01cc07fc53d1cf62184146812a80e70734039809d827e098c4ef4073802e14f40138017001601cc08f89df039a158c131869b01fe16b404e83f50c52109c2364073802e14f400583590ac604bc0a686330b7a277c08882630d3601cc50182010b4101ce03984a918b618a2100c38b0ac6005c29e8359029a) (ReplayFast.packedGroup 6 0x289c21087a50f361cbc26483371146062c0798ccc821f1e0c45140a98042004417782cd002615d45ad8205191d012e010810f022e012c0548010822f00840878011000202a600982c9015215d41d0410f821e0084086410f82f6004204bc7950aea016c29f82d68023004401083528027004401080131a5600440108013084a004401080131e9614344b185a70fb1004e51a810f00420bbc166826d0aea045c2999027021a025c64b823908be148c2948c6d091e127c2068f6d0926101c3e1868d02ea17d42d489570ece0b14129801282eb15d41c5859506a205d439582930f42195208bc0211ce6173c086410f804209b41ff4069976e2f3c0d18b7280230044010c021022e0c1a010c1d704dd0046008810f05720084034832d0aea043472b850d030e15dc2a2827d10f20b220c3c50d12c600440868795059a043c15c802103ee061c6438d2f094e3fac0cb828b143e1abc5fa41878a9229ca087c011206617440864069802207ec01083fd00d20a3408782b91125043e1b982750f2a15d481986f512ae14cc0f082e70366037c16b406980d2061c03485750a1a258c2a6810f1cae0c52087c2f3059101a63ca83fd0aea1d6c1d289590a1a063429f801f85e60954498896d003e0d02010c0110aea043472b81b5037500461ca810f0f1e01a4008810f004215d42a1880b030d00860348011021e15d41ff8d2f004206ec643880b1f1101a60878575071617d43d183ff102213cc0c780691015063e7b2854903172be41c98d2e80d3256408781bb096a17d40c580688023043c00881bd07fd00462868963034a043c2ba880b00220b94145818f05ea3a7a0dec50d12c615d42a1880b034b15240178afe821f06f42868963005e043c06f90390621043e0fa81f70aea043c0fb83ff0a1a258c01781a483ef14340d341bd8a1a258c1868549037901a619c82e50022150c0c881bb059a063c14583ff00d207dc2a48ecb1a860a1c5fb418b86f615d40c581bb01b220620c5c10d06720ff4021850d0c32069c23181a5031618dc2a2418b831614cc2ba857b04ae080c225432981be29820d2c1a5065204541379038865315d408a826f0a1a258c13383a5107614fc14580370a92350c646877d01be0cf20d2c50d0aea045413781a515f21df406f8267074a0b345fa8d2f10760cac29f828a834b045413781a4861b00dc643410f861a043c5fa430d8a92225c5fb410f883201c44d78d1a821b1b041f040ed821a2be2054c7b901520c3421984f9096e03b47d98717021e0e12060c7210181063e06f818e828b409c0a2425182da0942184c69907e900962998024832f15bc0cb43078ada0ea20f8c54b03e10c162b7847886070c641af41f7800607da0b5c56f07ad045e00c8116810705ac041408f9f42023a174c9a904dd0b9624181ba85c71b6c137426784ce1342170c003026d08b6116904f09ea09ba16fc009002e12ac12f809c85af39341d284e508950b367ff8d34857b084c43b8330856f21fc82c8601090a108a156c26f19990a7e76b8cd88523106c41f42878a421e5a142c54d1fee345a02ecff700b909fe67880031a5500ae015886e84e7044468b424d8dca16b2120c1a70a1a336210cc551026d08064d281b883fb0a3416141fb8a1a07ec693815b146507ee2a68d2283b300f464241d783ae06ec2ba853706c60f5a0ebc57506d906ee0dd857503ae0bbc1b641d78376075c0048533004a06ec01b802f0db62ba20ebc54903ae06ec0048533021600920ebc6db0377000c0dd81bd851a32320ddc0030a920696643850d1f4506763238c87007e34a40c785751f8206748168983037a08a43648d3a833b0b7437a418f8aea0c140c88241130504360868189806634320c3c50d0621043601a8d290a1a0b7a02ac055025634c202ac1031a460dcc0868bf508320b0c64380551a6a3b0c3a48187199a086422941878ac234b20a8c0df029f00fc643412b8e863e62086c0df021a321a081c53b076a01d46668563025634ac2688103026d04ae29d81111f31040e0958103190e037c02a8285094634d2095c563076a14ec44882d70b420664229410d808600f401b8d0d1f1a2e12081c3fd09a20b0a049c093026e175c020803f1a1a28046434093812633340718d0d0aea03ce18281911032036c183880a8127024c68680e3807a00e464390531709024e2ba8093011a321a049c0df09860774177842f17ea18842bf838b1a6a348c697828b08421574451408d807e34a401b8b85007a1434686407f87ca2b8a032c0030202335a00cc01900fe024c02ac05500ca346a03fc07f00320154731807f0032023478384c70806164c42840938006267203fca0d059a006604984c71e0e09bc29e80e3003239ec07f81d90b160c24334858d0dcd0066049826f1fc21acc098800b05de3c1c1c58f0d00323df40198f7e803301fc02a80191b5a315c6068db3115a367a049c1bb012503c60058009095e03cc086409381e23fec13780930d66153459d40f180aa3fec09880191b51038e0ce80c3829e04aa049c53d00aa037c0d2894710fe1e140a781d901260b8c11e40938aca0622046c137011a1cf400c80411e71023615581370e423cea00cc06501c609bc0498193034a006478380c280330234049859104de0694071807f00161b9c004802701e211ec00c8e9081e3)) (q (ReplayFast.packedGroup 6 0xec0048b58825704ac00180c1104904ae02080c1025604d61378ee2825703040208c4a823315347fb8be481eb03cc00180070016258c01d82e081233ed406081f501e609bc07a843500820304048824b1aed03d62a880f5018203cc1378091134503d613780f706b503ce07a8041025603cc060815102423432079c0f50256046406d80f3018204d40a88d0d18962ffc108801500760ccc0008a8682a315440a7c0c11e7104d60608d09015f030405740f381e6037c09580f501823d9c2a485511a2504ae13781198232000c07a80c11a1a048e01d80090665046600180c11e7203d406080090076191207ac0c101ea3b746b640f581ea0f7c09b40f584de048c1aa80390ab103ce079800301ea046407980f5000604ac00482c2825703cc060804101ea000c0048c808247000c08cc009026d03d624380f50182208207ac5c9009603cc2a08003018204dc5c88869189a394407a8005064e01840558d83151203146a88c01053602d43e840f381e6035400b88870aa20b0a079c0f3110d045e060810f883e353a079c0c11f25035600480d5110d036e060900081ab00f4161803f018221ca067c5050211032e22980c18022154406080cb01b60354067850d0159036e17e8b9e81ab032c00885510a9e14cc2eb82ea819f0dcc00880cb0a96154408c8dae81970304008854b0aa2000c0988cf312ea0b44176889512420f7c0bc8293007e00d444f8887165a084409a40c1807600dc056801105a200442a58551204e32ca056c3df0021027e2ba8e83074a1224726900f07a2213a041c259041901be329846510b1017628f852913cd015609180f9085a123c22f86830939012e30589f90821004e2a1900c8023004c00882e3001215bc4be816b04de07141e4800b08ea0c14037817707960c6481f87b70f52147c35d4013802204dc19880c10106032c02e80550bb6012c0098011026e027c664856f0e4224840e582cd000e0a4c2518c3b08b222ac1898e4519aa334c34682450c56189423b848d08d9027e04180cb00ba012c0088137000e1c844908895059a0a4c0bc8e63015a00d404183dd013d02b606684590e461d4c2ee889d006a02b2060c0550a82020c0088137006a00ec4b18f33112a064c06080ce819701542e58a010107004437c813680ab015402ec04b00260d3202ac05d00aa004409b808307860d0c30a408383fa31e202ec011026e00d402a828b0096004409b80cb00ba2bac0418af701aa150c580854d1606036c05f82cc81b7106c251867313961ff4107858915e9020e20d8011026e3cec1bb8771112a1c840bc8193059a1ef4580405d819601540088137010601740c88895066101760088137034e332c44a872100ba22a416640838516032c20d808500aa004409b80d50106069c66889210e420a4c46b82cc8107020c15a40d58f1e00640dc8aea8197033402580ad8a920082054c329147d00860108bf6813f2f7c06f8ad480ab004409b804b0076258c145803f110e15241cb892105723472025c013002204dc695804b00aa2fd404f8d230a7e02a416681fd190e15bc7fe81c91a66346c0568ccd1e661142056c4a3135e1d4c3d387230c2e184c31e88f70ca902a604f8d230cd6012a04fc05517ea012c0098d2b002204dc02f812b1a5d017e1c6803f00be321a02ac011026e053c06f809e8097004409b8451002634ac00881370096348c1618c8701be2fd402f838d00aa34ba025c0131a560a2c0088137020634bc0548ccd0096346c3ca82cd0946229c0a88bf480970a2c054804b199902a60818d2f002634ac00881370a86064479b8f81041e0b344e5841b17ea037c0ce409f95f200441914013802204dc1988013013e33340088137006a00fc57c8c870126037c68d842710ed027e44a8013002204dc0c8845080bb004409b838d00ba2bac0c9827880bb06440cc8cd080432bfc06f8c8c8027004c2a48011026e15bc0868d1d00420a2c0d486c51c8200ec4b18e25112a072c43b82db065e035410882c517ee036404f40218a92004c68e8011026e01744b18895072e39040c8802080bb0044151404b80220af409b40138bae004c2a48011026e04347378a01191a00d457f80db044215140cc8895006e257a009c0110026175c50081fd110d008601a8afe8027152408680131a3a10c41458011026e0af472040138b9e39c2008c0210022045c01080f31a4a03cc2a48011004202b4261801305160434646803110022bfa009c0cb002202b4261805d0bae39cc0dd850d034e012c01082ef059a004c6478be7021e02a2065c0210519017607985490042347400880ad098603cc2a4802100ba0a2c2e48e73021a323417688011c1901760798549009600845fb801101e6152401082ef059a004c02e86731a85017610a8421002202b426180f300420bbc166833f05ee0a4c14d87890dea248402e86b702f206ec06540ad81e61534025802100220bbc16680130aea02b41c3857f04720e2c1458d4b1a422fe43398421042a0afa079c04b0042004417782cd002615d46978bf502ea348c0c380f3093e02b42bf8d1b06020a2a0c3c04b0042004417782cd0aea0a4c41786f51a360a6c643843d03b905d60088021022f060408640f3804200442ba80f3051615fc261810d190e20047c440f38042012c0088bf5002634bc17782cd0aea) (ReplayFast.packedGroup 6 0x2f431083ab0e36007407984b7095a03940868b4104ba067c7f8859f08de0fb42d282250c45043602b8047013a03bc07b8107026e05ec0494107808203ba049c057008e027407780f70152024a07cc48f019103ce18c831f058e23f2023c047015503be077809301823ce4060809300ae02747be4093812603be02b80db81ee036a049c0470125039602b8015095213ac10d404780ae175c02340dd85b60ba2041c2b10105027612f88d5013a09ba05ec15700ad024e02b80bd01262be205ec0c10311022601e8c8680af022402b80c1017a343406dc0c1064902f60448057017a036c11340bd8112015c08b80270072152c0038bb680af015c137407b80f6353a02bc07b0112015c6d4408981ca01ec07280bd01123904170808100060462044c081034e000c00e853d01120372072c0bd018201940728365017a030403280e500ae3322072c0470b9e33aa05ec551022a09bc072854d0a92347401380bd0ac606a40198d4715fe2224003803903d5039608a826f029d0376060854d04e502f605e80c101ba03940778d0d02060f6a077c53b018207bc2a5844081cb037405e85510a7603044b1854d0ac6222401c8d1681bb03740408551017a14ec2a681111a41037605e80db8102045a05ec3490a76044406d8ceb00f602f206dc0bd00f614ec2b188891b5102f606080db017a056408b80270006081a06dc26d0746000c41b81a6817b154400a80c1017a077c15540bd817a04da062c0c1086d02d6121820a802b15942e987250029018e78b84871929005613780b501b6005406280c10202018a06dc0b5040d031671f8ccc816b00646f782ef141a09bc161407d83ca01f47ef40ab89ba0432040c007004d01ee005802680d31f041cd4059900203ca013c0810b9e005401380090182016403d854900d2052401b8c9a80f703043224069818200ec6be405980b202042e78015004e00242a4807b00720524034407b804e152400a800900f5016600a80590103009c2a680150012277c01380c10a922bf202cc26f00af14f4088404b80122e52023cfdb04dd010e0048056804f00540048043004e2b1402180c1004e00e458440278246011c00a802703ea030400e800905de051402c80df0156203c030840900960aa404040a3974a37846f38ca71026378a040c0c11ae62e3c6bc8c99102635d2025c04b020e27e406d40598246028c3858123014600540238009028a07d400280ef05de007401380c1073e052c6ae8a871ae62e3c6bc8bff016a03741498853010201641808d7480b300142e482350d8a031417c82fb06fa016206ec39f0986409c06e804d01ca24443c2812f01f208f42158fb0829700e4051804702460054002800901de0bbc00e8ba517722efc5a581b1029626ca051c0150012028a0a2c4ad047e13a420540a38552030405140ef818205141d2816d0f72255407783f907d624c41c14123802a048c095c00906a9048e06081231ad9038e1538cf2808f09bc00a4043818200cc00a802f1cfd005602180e3002a030478e4015804e011c02180e3025600f401c801500662b9c8298ac4802b00e401e854b02d6130c06f8621002a084460f40158072091c00a863102fe0c3a0b5c39d10e22dc400a8213035e32da095c003018233640d3893d098600f463e40e38aa2010e021814f01c5010e02180e3015315240198afe811314f417f40438086000402380e312c600e40608b811902409c1424043808e038c0548043001a04ac044828b029e05ac82981d882d70bbc166801d029e15245fb81b11a85022617781ae80870034054804705de0b340608043198e2fbc30d852f035e332c66881b10515010e0548043008e038c044861b008d022617780c10a9a06bc49e828b0986022409ac1d91a1502260448bf3007a2f9a054c04701c60304054854d06e902a606f83908087011c0068043010a037c054404380860074540812b14f60bbc16680c114f229840d881af051504ae2a182508153011c17780c103ea01840718043003a2a040068051059a29e414c8a6102da02ac075828b081219cc53d836704f60d5c4824043818229e453a8043007a29aa021c0c114f20bbc1668043098602a43108e751501038e0608d0d01c6011a06dc50f1051011e06d835b01b6011c013812b026a00f444380df06aa00040208aa91292306a09ac003008e074c06d412b81b6011c1b840db808e030468680c1000633640138d6d01e635d4109801503c62a1a023c0db0aa203040238a79000204dc08cc0c11e79011e07980db004e08640238003029d036e0208218808f011c05ec04101b5011e2a8828b0182010461a803f1902037c5f98e371a25009e09580bd004e08640958027018200242074027817a05ac0ba8177026a09bc0c38047004e2d8c01981a315722d5c81380df023206c40e889b2830f00e40ba417782ee04d60b58135001905de0ba816b0fd609bc0b580c1028a03f20bac0bd018238aa0b5c009017a15b41e98369018215440ba8c40817b31bc05e8b5d001207c205ec0c1017904d6095813518d60304625816b204e00f461b416b825604d46358ff718e6153c0b54135826a000c0028ee4826b09bc09a8551025604dc2b68c47123205d601e8c32826b030409a80c100060014620416b800a310a0a8c13705de0b32023c04716cd04ae09580410182))) (q (q (ReplayFast.packedGroup 6 0x2e940ad8a6e808f037c58440158aa2011c00a8ac4808f1544085801580a60482006c00d000a005201fc033005500a60098c7b08e2011c024400d801a008c00882cb005200b601c89de8053002400a400d801a0054137802d001200a2016c543004600440478c3c805300540058013005a003400a826f0a8639ec0e180290046004437f86290d3609bc73d80ff007e01ea016c01504de150c00680230022098c07f802d007f08cc388402d802a09bc2a1802904ca00b413180ff0c9a0034822802300220bc43e080c316fa06dc1f884ed07f60ef4428885507020dfc3e2402d802a09bc2a18029001a008c0088185029a2df2014c01504de147428f836f014e2554014816701f500a613785431cf6070c006811301fe098c34e86250a6a07341844015801a008c01580a907b5003600a826f0046003409b80df007e224a00bc01306a5003600983a504ce005413780df0c361a142b680ab0eb60e1c07d83cf0bda00341a080eb02a61e6451284ca802b150c01480bf005221b4011801704e20a2c03a854303d2037c166841d0f3e004c0088061026e133c64480150082320468a829b016d00ae0088f24802b004c64484cf002200546844029802e02aa00ac01100c2005448b86731a3d005e009854303d2037c0118011001239ec014800b0056070c034831b005a11c400b879f18f6011c02486e70dc6211a024c0130106018420e84cf094a203c8148915122e243c339860d1c25011e01f88ba805b150c0f48e7b00d2002c01580090052098c0e68a030d3604fc29a824c804f0074013802d0a96037c4d0402d8aa22ffa00ec01d17fa342c137904507b235a200ec02d004e007406f804704de30ba023c0df045217ec7da8f25208a011c2a389a0808f367458981951b3100b60098c03008e3444016826e808f004c790402da08a3d4c6c54027804e09bc00e90450595009e37c8873026d0076602854917fd005e1378543000a13f4005834b045214d475a812f05ce0fec3e0828f036e25540e68009005210e42e190110b5d004e009801712ea00e40608325003a00b400b80270ada004c06089190fa9009e0608017002605a200ec0170039008601e8020803b004c113401585320a746414013802a03041928012802b004c04081008027030400b8f25002e004c0608015026e24f4261801c802b030400b8c350027009c00980c1008e00540098017026e010401640158026005c00a893d106e0f4c342861b096e130c1d3804f000e009c2eb821f0416012441881cf0382178449b4027800e009c009805c809f0bbc0d7861b0026000400b8007004e013c08b806506c9013e00382ef035e24f426184b707a615b400980170182175c079820b009e088c1cc81cf0b661eac3d48ed0809f03042eb80f3002e2d0402b826a808f03dc23e402d802e03047ce4013802e173c0098373127a20dc0c0868502f6200424f84ad09860e2c4228413080e1a34023804f0516054400b8007005a009c19b8d18809f004c023880102f60604000808100c9011e2e78013127a12b4400817b03021a1442284070d1a104c41b838b0986127c1b980c10242005c060828b02a200b419b8134805b005c00a80c10e561e8432886731a2a00f464740138002005c0278003000e03d41708027005a031403580b100260ecc03c83790606217a009c017009e0b840038027000600b406285430b12088c05885cf0026276c037825d073100b60278007004e005c1708003018210dc0168059009e03d40008017002a02c442f804701320e640e080770886039c1db83e9077e0f1a023c32104463a72016c059009e03d400385cf0002030406f80eb008e05840588229019e1a4c345827b00aa00b404c4059809e001c013801705c2000c060843702de010400b80c100c63202027c059002e001c03e8137010e013c4ed86f8809f01ac000804f076501ae22f84290c91013e2e7801501820f3403c83af009e06ac0e081ed00d620c433c85b101ae076a02cc05901a9019608080170182045c0328d5917f602cc6a64059802a001c02c83590002037c00b80c100fa04dc14582cd019602446638d1517e629e408d8d0a8123005c1ad4087804e005c062407d804e040406d80ae80c7005c1614047804e030403140178012002c0138017008e030403f4047801201f42e781490016009c00b8087087e011a043c07d0016005c2e7802702923bac0058027002e00ec4f2407f810e08c45c5407d802e002c013805d99d636a200bc0150bae0274005801704b2093c03f811d012209bc0b88009000a04f409d809913da03e404980b503fe03c442f839b133214c402e83c7076e12e40278b7500f902d604e800b00fe09bc00b85d7027a093c00280f9012627b412c8171013204ec08e809104361c641748eb50a6207b447883c681271c141148261012a14c406c842d080a0cea041cf6f1c1501fe137807f00120bf203fc051064e01fc005801704b2093c10d80930a12027422687d30106037404c4093800a0b740ae408380fe086c00b825901820c840df82c705d215ac3d9407f844608a423040178bae00247dd82d9002e0874114807b0106118203dc009002e1f04517809880af0c5c18c825b04ba02d2023c0c1013a01ea00ac7ff0029007601e807e802b015c07780f70bae00540608047013a024c08381370ace) (ReplayFast.packedGroup 6 0x7401380210036003c000802500520d546b640298ada1dac12489270ada11f47fe83f6804b0594012401d802e000435b801c800f005c00086f10e1a001a013c021002e08440134025802e0844010856f119e15f44d787310ea6006c0008029004a009e20d808a804b152c007802507ce009c4894029802e00842b789af0e621d4c00d80010a96003c19580251bed009e7ac8df8804b152c0078f430492006470540218026198c000401d8bba001e0038e8c803701040068001002e0c940f9821110ee100200cc53f07620c9200bc00f0002152c00181a1002e038c00c8cef00363d640c1401b80260004001800f034200342a5801701c602fc67c827f003233bc2518bf1034e07d467b80b90836351414f8e488033004c0008003001e0684006854b002e038c67480bf19f22fc40d3827f0dba09047af8cf5052233da00bc0130002000c007800d17e2069c13f8017054a33ba00bc013001e09fc0008003001a2fc40d3803515de010466c82af112a33e40cc888319e9001e099887a8003004c00b8011001e00345fa8d2b1a1a348c20c801b190e000400c8d2f00be04dc2b88f0700e20e2c35b82f50d420a2c7a78ccc8003007400782cd000e33340068bf5041e0854000828a803b004c00782cd0022343414c800d17ea34ac00b8d2308323de2003c013001e00446868299001a2fd469580171a461064108889f02fe00cc7248d451a5e2be424f8621026d0006007800d17ea005c69180130022343469584190d7e050401c89630002001c53e8c430b6e34b200dc00f0119005e0098011001e003400b828b17ea34ac68682150836006c6438ec91415006e009801d093e006c09b800f1a56005c145800d17ea0044686815f1a5e0a4416685fd07b50076009801b026e003c6958017051600345fa841b042a00446868ef10ffa39243a487530ce20a4c14c8297099217741668c870bca1a1c2b884c70c1e19b42e68d328037003c0088452802f00ac055853f1ebe0d6a007c017003615440088549001a003c01582cb180a00746be803b0095007616f8d5504de15b44068d8f042a031c0a3400f802e15242a8800d008200cc01c800f17ee007409b8aff12c6186c692400f807201042a480a5002609bc01c80170036003c2a880110a921534006856d001201cc5e9879f101a002c5d489670175005e00985510022152400b8d85007200245e4401b8036152401080250012295a012c5490042154400887388043001400dc5510a9229fc008801b1a2500762a88041007204dc1528962803715441154015801200e408f400d80360054066800d02620044021401b801a00540988011003a002400d401d802a00342a481310022071c00480728037006c036400d802a002c07480130042148c00a802704de007407f848101be147408487c102620044004800d1ed6049c2998025033600c41f1400d802a09bc00480ff02620044006820f045208bc160807b048a09a401b803f09c21f6c016401d802a008401380df04de007400a826f00120c6c010852901be21fc75680290a6a14cc096812f009a04e400985230dce16bc22582a08063004c17889c51eda0252014c0130042005401380090052009400a81310022280c1f1402d81463192014c0210a520c6c00a826f10fe3ab4341802701be04c4008812d0276082450186e70abe00a2013c52304de08d411b843b062e1a0c15b402181be00541378131002203a401887c1004208b4004813b0272181c0308027005a0b2a013c0130d36171424d830a8043005413780df00420034013801d8452004c00a81310022011400e804700aa00f40278d6e80ab00540988011116d013e050803d1895011e651803d1a9d007600e8015026200442a480471aaa00f46524047808e313c01e8c38808f004c0238cbf14e2270c66140478026028401e8d84808b00540988011001a01142a48ca9007a358a022c00d002a04c400881291ab900c600a826f01be00840748131002200342d18947004e083c1148031027e00241228e7d006e00fc6ae8d9f1bbe31946538547052e379413184e1020a1074051403f802615240b18deb1952319c6d284e108b201146f94037802a04c400880370a92004c410807f1c66128406881f90ada026c65f403781fa01fc01b801b16e100de0098037007a02845c94031802a09bc00680210b46009c11780e9027a00540e6807a804f004c4e780948043004c00e801504de04c400880c9051200243448283004a27141f1401d800a005200dc039005e011c64c4015803a152c2a8800d1bbe00742a58551002a36bc010801d0aa2009c192801b00620284443803301be05ca018c01b003a009c19280390aa2010415d401b803a008401383250072006c092800712e9009e018850d003a152c2a88975005e00dc013403181a60072013c2d5165900860098663003b00fc0098011002a003400e8d111a122bcc06f8c8106c2001c5c0401d809e15240104015801a0054013813700220214020801c804f00540188551010a003407b802700a700d40564031810a003400a855101ee009c01880aa804f009c6b640318aa215bc02981b50df22ca200ac0ab002a00c4027c0111a1a03840444031802a00fc2a48015004200540154021810a008200ac1210aa2056c00a850d00a623d200ac15b0062143400a40498a1a)) (q (ReplayFast.packedGroup 5 0xc137800b000a348c09b800304de0032002c013000609bc000800b1a1a001c20f8d2b055a04dc0818d2f02fe00f464380df17ea07541458217083619cc4c48ec4800700240028003002204ac09b401180820026000801d00310016000800500123ed400c4009800e00140088fb50011004600380051f6a107a002c013000a000c6958007002e36b2002c011000a00040038d4f00130024469401180220016011800505be000400a8d76800b004c011801b003e00140018a7d05160b346998d2d0ba205c40108bf5083608ec7fa8d2f083a150c3398d2304f611241ae892880471b04304800100120f8c08f4021800600040be401b8036000c0008c991136321a00fc01b0006019c64382df0bd1005e16f8016803700f400d801d8006000468682df1a05006e000803d003100460018010801704c400080070016043a002c001000a0c9400381008033001c6a74005800a00041158d0c801b00640068bf48033004c69580011a1a15b42f783d3044d00460038d1a80170484000c00100220b3c008800302ca002c0d3824119de248415c86f880170044005802303e6008400f801d0036004405684a300321744500844480330084008854b0036002c0b2834f0032229c705402180221e5418e401f9fd6002c100853b0ad200740568e570502004200ec00b003a143400f82f31075007e008850d026225d4005801d0216004c4ac801100461e5404b801f013d0076008850d026225d400e800b074a042a00ec00b0022008c21e891a8037004400986628017004426e800b015a15bc37c8007002206d4167400b8022001c1ce85750a1a007400582d31b6a06d465d400b801a006c19c801100060594120854f000e002c010893b19723094709805b123638540bc89868043004400382cf002215d42a581b5196500760988f9e8037006c47380108037014c00880010a1a23742a7813107de056c0d6400b8016000600881310001002e6cf801100160dcc14a82b28017367c0088ddb00920aca003c013000e0004098801104de003c0068005003600846b78d71150e00245c7803b005e35b4584856d0f3e002c4068d5d189635d475f801c8043004c01980390082006c000826f000a001c0988011001e00340048bb514a22edc5628bb30ada1e7c005880d04ee2d7471a89b3003b08540f3401b800204c400882cb00723a1200bc013001e3502003c00102620044007800d001205545ff40018002003c00680070a96307a003c001001e152c1c4801704220004003801b10ee0c9200dc00700a2007401080170036003c00082991cea17e40a184d50ada20dc187876b07460922003c0070afa) (ReplayFast.packedGroup 1 0xf0006002c13780ed0016000c13780011a1a0104005800304de04dc00282cd000609bc0008d0d000e107c0338088800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27339 : (runProg 6 (evenMask 217) (s27339,get4 s27339 0) p27339).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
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
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 58] [15] 0 0 (by decide))
  have Z6163 := (m.poolC false [6, 58] [63] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h5 h9 h50 h51 h57 h67 h78 h99 h116 h119
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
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
  have u14 := (R u78 Z671 78)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u115 := (R u51 Z2575 51)
  have u55 := (R u119 Z2787 119)
  have u80 := (R u112 (R u96 (R u78 Z819 78) 96) 112)
  have good : Claims4 f s27339 := ⟨⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z5014,(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨Z1284,Z6560,Z1284,Z1284⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7230,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2995,(R Z7777 u99 99),Z2995,Z2995⟩⟩,⟨⟨(R Z404 u80 80),Z5463,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u96 Z1444 96),Z6813,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2255 48),Z7411,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3193⟩,⟨⟨Z764,Z5712,Z764,Z764⟩,⟨(R u96 Z1604 96),Z6966,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2429 112),Z7550,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3521⟩,⟨⟨Z1105,Z6140,Z1105,Z1105⟩,⟨Z1911,Z7095,Z1911,Z1911⟩,⟨(R (R Z2757 u50 50) u53 53),Z7665,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3843⟩⟩,⟨⟨⟨(R u67 Z175 67),Z5312,(R u67 Z175 67),(R u67 Z175 67)⟩,⟨Z1337,Z6636,Z1337,Z1337⟩,⟨Z2156,(R Z7260 u99 99),Z2156,Z2156⟩,⟨Z3044,(R Z7806 u116 116),Z3044,Z3044⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5498,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1489,Z6836,Z1489,Z1489⟩,⟨Z2307,Z7434,Z2307,Z2307⟩,Z3260⟩,⟨⟨Z922,Z5760,Z922,Z922⟩,⟨(R u96 Z1649 96),Z6990,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2475 112),Z7586,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3617⟩,⟨⟨Z1138,Z6268,Z1138,Z1138⟩,⟨Z1955,(R Z7122 u116 116),Z1955,Z1955⟩,⟨Z2785,Z7689,Z2785,Z2785⟩,Z3869⟩⟩,⟨⟨⟨(R u5 (R u1 Z213 1) 5),Z5381,(R u5 (R u1 Z213 1) 5),(R u5 (R u1 Z213 1) 5)⟩,⟨Z1358,Z6719,Z1358,Z1358⟩,⟨Z2182,Z7320,Z2182,Z2182⟩,Z3101⟩,⟨⟨Z601,Z5611,Z601,Z601⟩,⟨Z1513,Z6889,Z1513,Z1513⟩,⟨Z2338,(R Z7474 u116 116),Z2338,Z2338⟩,Z3339⟩,⟨⟨Z989,Z5836,Z989,Z989⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z7022 u116 116),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u113 Z2557 113),Z7617,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3661⟩,⟨⟨(R u119 Z1184 119),Z6392,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1976,Z7145,Z1976,Z1976⟩,⟨(R u119 Z2876 119),Z7711,(R u119 Z2876 119),(R u119 Z2876 119)⟩,Z4848⟩⟩,⟨⟨⟨(R u67 Z333 67),Z5416,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨Z1402,Z6751,Z1402,Z1402⟩,⟨Z2219,Z7350,Z2219,Z2219⟩,Z3144⟩,⟨⟨(R u78 Z703 78),Z5657,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u96 Z1556 96),Z6932,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2377 112),Z7512,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3434⟩,⟨⟨(R Z1040 u116 116),Z5872,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1844,(R Z7062 u116 116),Z1844,Z1844⟩,⟨Z2648,Z7645,Z2648,Z2648⟩,Z3760⟩,⟨⟨(R u96 Z1229 96),Z6488,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2045 48),Z7177,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2965,(R Z7736 u99 99),Z2965,Z2965⟩,Z4971⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z5028,(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨(R (R Z1304 u73 73) u81 81),(R Z6571 u99 99),(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2112,Z7236,Z2112,Z2112⟩,⟨Z2999,(R (R Z7782 u99 99) u116 116),Z2999,Z2999⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5470,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1451 96),Z6821,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2269 112),Z7415,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3208⟩,⟨⟨(R Z773 u80 80),Z5719,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u96 Z1608 96),(R Z6973 u99 99),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2433 112),Z7567,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3555⟩,⟨⟨Z1122,Z6160,Z1122,Z1122⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z7101 u116 116),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2771,Z7670,Z2771,Z2771⟩,Z3849⟩⟩,⟨⟨⟨Z186,Z5342,Z186,Z186⟩,⟨Z1341,(R Z6656 u116 116),Z1341,Z1341⟩,⟨Z2164,(R Z7266 u116 116),Z2164,Z2164⟩,⟨(R Z3050 u115 115),(R Z7821 u116 116),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R u67 Z546 67),Z5506,(R u67 Z546 67),(R u67 Z546 67)⟩,⟨Z1500,(R Z6848 u99 99),Z1500,Z1500⟩,⟨Z2315,(R Z7447 u116 116),Z2315,Z2315⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R Z931 u81 81),Z5772,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u96 Z1656 96),(R Z7001 u99 99),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2481 112),(R Z7597 u99 99),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3633⟩,⟨⟨Z1142,Z6288,Z1142,Z1142⟩,⟨Z1959,(R Z7131 u116 116),Z1959,Z1959⟩,⟨(R u119 Z2833 119),Z7696,(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z3874⟩⟩,⟨⟨⟨(R u78 Z288 78),Z5385,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1376,(R Z6725 u116 116),Z1376,Z1376⟩,⟨Z2186,Z7332,Z2186,Z2186⟩,Z3108⟩,⟨⟨(R Z616 u80 80),Z5624,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1517,(R Z6895 u116 116),Z1517,Z1517⟩,⟨Z2342,Z7490,Z2342,Z2342⟩,Z3359⟩,⟨⟨Z1005,Z5850,Z1005,Z1005⟩,⟨(R u51 Z1771 51),Z7042,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u51 (R u49 Z2578 49) 51),(R Z7622 u116 116),(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩,Z3697⟩,⟨⟨(R u119 Z1189 119),(R Z6428 u116 116),(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨(R u119 Z2006 119),(R Z7152 u116 116),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u113 Z2927 113),(R Z7718 u116 116),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4900⟩⟩,⟨⟨⟨(R u67 Z345 67),Z5437,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨Z1409,Z6767,Z1409,Z1409⟩,⟨Z2231,Z7359,Z2231,Z2231⟩,Z3154⟩,⟨⟨(R u78 Z714 78),Z5667,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u96 Z1560 96),(R Z6940 u116 116),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 (R u78 Z2387 78) 112),(R Z7522 u99 99),(R u112 (R u78 Z2387 78) 112),(R u112 (R u78 Z2387 78) 112)⟩,Z3460⟩,⟨⟨(R u5 Z1045 5),Z5992,(R u5 Z1045 5),(R u5 Z1045 5)⟩,⟨(R Z1866 u99 99),Z7068,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u113 Z2714 113),Z7650,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3764⟩,⟨⟨(R u96 Z1238 96),Z6516,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2058 112),Z7190,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2973,(R Z7742 u116 116),Z2973,Z2973⟩,Z4982⟩⟩⟩,⟨⟨⟨⟨Z158,Z5225,Z158,Z158⟩,⟨Z1315,(R Z6584 u99 99),Z1315,Z1315⟩,⟨(R (R Z2135 u73 73) u97 97),Z7241,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z3009,(R Z7788 u99 99),Z3009,Z3009⟩⟩,⟨⟨Z501,Z5476,Z501,Z501⟩,⟨(R u96 Z1458 96),Z6826,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2279 112),Z7421,(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R Z3236 u55 55)⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5741,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1632 32),Z6979,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2437 112),Z7571,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3564⟩,⟨⟨Z1127,Z6168,Z1127,Z1127⟩,⟨Z1934,Z7110,Z1934,Z1934⟩,⟨Z2776,(R Z7676 u116 116),Z2776,Z2776⟩,Z3860⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z5352,(R u5 (R u1 Z199 1) 5),(R u5 (R u1 Z199 1) 5)⟩,⟨Z1348,Z6680,Z1348,Z1348⟩,⟨Z2170,(R Z7281 u116 116),Z2170,Z2170⟩,Z3075⟩,⟨⟨(R Z561 u73 73),Z5550,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨Z1504,(R Z6854 u99 99),Z1504,Z1504⟩,⟨Z2328,(R Z7454 u99 99),Z2328,Z2328⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z936,Z5787,Z936,Z936⟩,⟨(R (R Z1734 u2 2) u33 33),(R Z7006 u99 99),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u113 Z2507 113),(R Z7602 u99 99),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3641⟩,⟨⟨Z1146,(R Z6328 u116 116),Z1146,Z1146⟩,⟨Z1967,Z7136,Z1967,Z1967⟩,⟨(R u119 (R Z2838 u115 115) 119),(R Z7702 u99 99),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩,Z3881⟩⟩,⟨⟨⟨Z300,Z5401,Z300,Z300⟩,⟨Z1389,(R Z6739 u99 99),Z1389,Z1389⟩,⟨Z2191,Z7340,Z2191,Z2191⟩,(R (R Z3126 u53 53) u57 57)⟩,⟨⟨(R u5 Z633 5),Z5642,(R u5 Z633 5),(R u5 Z633 5)⟩,⟨(R u32 Z1523 32),Z6900,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2347,Z7496,Z2347,Z2347⟩,Z3412⟩,⟨⟨Z1017,Z5859,Z1017,Z1017⟩,⟨Z1818,(R Z7047 u116 116),Z1818,Z1818⟩,⟨(R u51 (R u49 Z2591 49) 51),Z7635,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z3704⟩,⟨⟨Z1195,Z6452,Z1195,Z1195⟩,⟨Z2018,(R Z7160 u116 116),Z2018,Z2018⟩,⟨(R u113 Z2934 113),Z7724,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4926⟩⟩,⟨⟨⟨Z377,Z5445,Z377,Z377⟩,⟨(R u32 Z1418 32),(R Z6787 u116 116),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2239 u99 99),(R Z7367 u99 99),(R Z2239 u99 99),(R Z2239 u99 99)⟩,Z3158⟩,⟨⟨(R (R u78 Z721 78) u80 80),Z5693,(R (R u78 Z721 78) u80 80),(R (R u78 Z721 78) u80 80)⟩,⟨(R u32 Z1575 32),(R Z6953 u116 116),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2402 48),(R Z7532 u99 99),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3495⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z6020,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R Z1870 u116 116),(R Z7073 u99 99),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u113 Z2724 113),(R (R Z7654 u99 99) u116 116),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3816⟩,⟨⟨(R u96 Z1245 96),Z6532,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2067 112),(R Z7206 u99 99),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2983,(R Z7757 u116 116),Z2983,Z2983⟩,Z4991⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5298,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1328,(R Z6608 u116 116),Z1328,Z1328⟩,⟨Z2145,(R Z7248 u99 99),Z2145,Z2145⟩,⟨Z3026,(R Z7796 u99 99),Z3026,Z3026⟩⟩,⟨⟨Z518,Z5493,Z518,Z518⟩,⟨Z1484,Z6831,Z1484,Z1484⟩,⟨(R u112 Z2286 112),(R Z7425 u99 99),(R u112 Z2286 112),(R u112 Z2286 112)⟩,(R u119 Z3254 119)⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5746,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1644 96),Z6985,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2471 48),Z7578,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3613⟩,⟨⟨Z1131,Z6221,Z1131,Z1131⟩,⟨Z1950,Z7115,Z1950,Z1950⟩,⟨Z2781,Z7685,Z2781,Z2781⟩,Z3864⟩⟩,⟨⟨⟨(R u5 (R u1 Z206 1) 5),Z5363,(R u5 (R u1 Z206 1) 5),(R u5 (R u1 Z206 1) 5)⟩,⟨Z1354,Z6708,Z1354,Z1354⟩,⟨Z2177,(R Z7301 u116 116),Z2177,Z2177⟩,Z3082⟩,⟨⟨Z588,Z5597,Z588,Z588⟩,⟨Z1509,Z6885,Z1509,Z1509⟩,⟨Z2334,(R Z7459 u99 99),Z2334,Z2334⟩,Z3331⟩,⟨⟨(R u67 Z968 67),Z5813,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨Z1749,Z7013,Z1749,Z1749⟩,⟨(R u113 Z2553 113),(R Z7606 u116 116),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3651⟩,⟨⟨Z1175,Z6359,Z1175,Z1175⟩,⟨Z1972,(R Z7140 u99 99),Z1972,Z1972⟩,⟨(R Z2865 u55 55),(R Z7706 u116 116),(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z4734⟩⟩,⟨⟨⟨Z310,Z5411,Z310,Z310⟩,⟨Z1397,Z6743,Z1397,Z1397⟩,⟨Z2204,Z7345,Z2204,Z2204⟩,Z3137⟩,⟨⟨(R u78 Z654 78),Z5652,(R u78 Z654 78),(R u78 Z654 78)⟩,⟨(R u96 Z1546 96),Z6921,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2360 48),(R Z7503 u99 99),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3424⟩,⟨⟨Z1036,Z5867,Z1036,Z1036⟩,⟨Z1822,Z7056,Z1822,Z1822⟩,⟨(R u51 Z2638 51),Z7640,(R u51 Z2638 51),(R u51 Z2638 51)⟩,Z3735⟩,⟨⟨(R u32 Z1216 32),Z6468,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2035 48),Z7165,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2942,Z7732,Z2942,Z2942⟩,Z4951⟩⟩,⟨⟨⟨Z383,Z5454,Z383,Z383⟩,⟨(R u32 Z1426 32),Z6806,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2243 48),Z7398,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3181⟩,⟨⟨Z741,Z5706,Z741,Z741⟩,⟨(R u96 Z1600 96),(R Z6962 u99 99),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2407 48),(R Z7538 u99 99),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3510⟩,⟨⟨Z1095,Z6084,Z1095,Z1095⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z7086 u99 99),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2748,(R Z7659 u99 99),Z2748,Z2748⟩,Z3829⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z6544,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2074 112),Z7225,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2991,(R Z7773 u99 99),Z2991,Z2991⟩,Z5001⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z5015,(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨Z1287,Z6561,Z1287,Z1287⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z7231,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2996,(R Z7779 u99 99),Z2996,Z2996⟩⟩,⟨⟨(R Z405 u80 80),Z5466,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u96 Z1445 96),Z6818,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2259 48),Z7412,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3205⟩,⟨⟨Z766,Z5713,Z766,Z766⟩,⟨(R u96 Z1605 96),Z6969,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2430 112),(R Z7552 u116 116),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3522⟩,⟨⟨Z1114,Z6144,Z1114,Z1114⟩,⟨(R (R Z1919 u69 69) u97 97),Z7097,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R (R Z2759 u50 50) u53 53),Z7666,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3845⟩⟩,⟨⟨⟨(R u67 Z176 67),Z5316,(R u67 Z176 67),(R u67 Z176 67)⟩,⟨Z1338,Z6641,Z1338,Z1338⟩,⟨Z2158,(R Z7262 u99 99),Z2158,Z2158⟩,⟨(R Z3046 u115 115),Z7817,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5501,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1497,Z6837,Z1497,Z1497⟩,⟨Z2312,(R Z7435 u99 99),Z2312,Z2312⟩,Z3264⟩,⟨⟨Z924,Z5768,Z924,Z924⟩,⟨(R u96 Z1651 96),(R Z6992 u99 99),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2477 112),(R Z7588 u99 99),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3619⟩,⟨⟨Z1139,(R Z6272 u116 116),Z1139,Z1139⟩,⟨Z1956,Z7125,Z1956,Z1956⟩,⟨Z2786,Z7690,Z2786,Z2786⟩,Z3870⟩⟩,⟨⟨⟨Z247,Z5382,Z247,Z247⟩,⟨Z1359,Z6720,Z1359,Z1359⟩,⟨Z2183,(R Z7323 u99 99),Z2183,Z2183⟩,(R Z3103 u116 116)⟩,⟨⟨Z605,Z5616,Z605,Z605⟩,⟨Z1514,Z6891,Z1514,Z1514⟩,⟨Z2339,(R Z7476 u116 116),Z2339,Z2339⟩,Z3341⟩,⟨⟨Z992,Z5837,Z992,Z992⟩,⟨(R (R Z1761 u66 66) u97 97),(R Z7024 u116 116),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u113 Z2558 113),(R Z7618 u116 116),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3672⟩,⟨⟨Z1185,Z6393,Z1185,Z1185⟩,⟨Z1977,(R Z7146 u116 116),Z1977,Z1977⟩,⟨(R Z2892 u116 116),(R Z7712 u116 116),(R Z2892 u116 116),(R Z2892 u116 116)⟩,Z4867⟩⟩,⟨⟨⟨Z336,Z5417,Z336,Z336⟩,⟨Z1404,(R Z6755 u99 99),Z1404,Z1404⟩,⟨Z2225,Z7352,Z2225,Z2225⟩,Z3147⟩,⟨⟨(R u78 Z704 78),Z5658,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u96 (R u78 Z1557 78) 96),Z6933,(R u96 (R u78 Z1557 78) 96),(R u96 (R u78 Z1557 78) 96)⟩,⟨(R u112 (R u78 Z2378 78) 112),(R Z7513 u99 99),(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,Z3436⟩,⟨⟨(R Z1041 u116 116),Z5942,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1857,Z7063,Z1857,Z1857⟩,⟨(R u119 (R u113 Z2708 113) 119),(R Z7646 u116 116),(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,Z3761⟩,⟨⟨(R u96 Z1232 96),Z6492,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2047 48),(R Z7179 u99 99),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7738 u99 99),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z4979⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z5053,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨(R (R Z1305 u73 73) u81 81),(R Z6572 u99 99),(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨(R (R Z2131 u73 73) u97 97),Z7238,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3005,(R (R Z7784 u99 99) u116 116),Z3005,Z3005⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u14 14),Z5472,(R (R (R Z484 u2 2) u9 9) u14 14),(R (R (R Z484 u2 2) u9 9) u14 14)⟩,⟨(R u96 Z1452 96),Z6822,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2273 112),Z7416,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3210⟩,⟨⟨(R Z774 u80 80),Z5724,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1624,Z6974,Z1624,Z1624⟩,⟨(R u112 Z2434 112),Z7568,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3559⟩,⟨⟨Z1124,Z6161,Z1124,Z1124⟩,⟨Z1924,Z7107,Z1924,Z1924⟩,⟨Z2773,Z7671,Z2773,Z2773⟩,Z3854⟩⟩,⟨⟨⟨Z187,Z5343,Z187,Z187⟩,⟨Z1342,(R Z6664 u116 116),Z1342,Z1342⟩,⟨Z2165,Z7269,Z2165,Z2165⟩,⟨(R Z3051 u115 115),(R Z7834 u116 116),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R u67 Z547 67),Z5507,(R u67 Z547 67),(R u67 Z547 67)⟩,⟨Z1501,(R (R Z6850 u99 99) u116 116),Z1501,Z1501⟩,⟨Z2319,Z7451,Z2319,Z2319⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5773,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u96 (R Z1658 u80 80) 96),(R Z7002 u99 99),(R u96 (R Z1658 u80 80) 96),(R u96 (R Z1658 u80 80) 96)⟩,⟨(R u112 Z2482 112),(R Z7598 u99 99),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3635⟩,⟨⟨Z1143,Z6304,Z1143,Z1143⟩,⟨Z1960,Z7132,Z1960,Z1960⟩,⟨(R u119 (R Z2834 u115 115) 119),(R Z7697 u99 99),(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩,Z3875⟩⟩,⟨⟨⟨Z289,Z5389,Z289,Z289⟩,⟨Z1380,Z6728,Z1380,Z1380⟩,⟨Z2187,(R Z7334 u99 99),Z2187,Z2187⟩,Z3109⟩,⟨⟨(R Z617 u80 80),Z5636,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1518,Z6896,Z1518,Z1518⟩,⟨Z2344,Z7491,Z2344,Z2344⟩,Z3393⟩,⟨⟨Z1014,Z5852,Z1014,Z1014⟩,⟨(R u51 Z1773 51),(R Z7044 u99 99),(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u51 (R u49 Z2579 49) 51),Z7625,(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩,Z3699⟩,⟨⟨(R u119 Z1190 119),Z6432,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨Z2007,Z7155,Z2007,Z2007⟩,⟨(R u113 Z2928 113),(R Z7720 u116 116),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4902⟩⟩,⟨⟨⟨(R Z350 u69 69),Z5441,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1411,Z6780,Z1411,Z1411⟩,⟨(R Z2236 u99 99),(R Z7362 u99 99),(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3155⟩,⟨⟨(R u78 Z715 78),Z5671,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u96 (R u78 Z1561 78) 96),Z6946,(R u96 (R u78 Z1561 78) 96),(R u96 (R u78 Z1561 78) 96)⟩,⟨(R u112 Z2388 112),Z7524,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3488⟩,⟨⟨(R u5 Z1050 5),(R Z5996 u99 99),(R u5 Z1050 5),(R u5 Z1050 5)⟩,⟨(R (R Z1867 u99 99) u116 116),Z7069,(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨(R u119 (R u113 Z2718 113) 119),Z7651,(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,Z3810⟩,⟨⟨(R u96 Z1241 96),Z6524,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2061 112),(R Z7193 u99 99),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2975,(R Z7748 u116 116),Z2975,Z2975⟩,Z4984⟩⟩⟩,⟨⟨⟨⟨Z159,Z5266,Z159,Z159⟩,⟨Z1316,(R Z6592 u99 99),Z1316,Z1316⟩,⟨Z2136,(R Z7242 u116 116),Z2136,Z2136⟩,⟨(R u51 Z3016 51),(R Z7789 u99 99),(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨(R u78 Z504 78),Z5480,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1466,Z6827,Z1466,Z1466⟩,⟨(R u112 Z2280 112),Z7422,(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R u119 Z3248 119)⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5742,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1633 32),Z6980,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2462 48),(R Z7572 u116 116),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3579⟩,⟨⟨Z1128,Z6193,Z1128,Z1128⟩,⟨Z1943,Z7111,Z1943,Z1943⟩,⟨Z2777,(R Z7677 u116 116),Z2777,Z2777⟩,Z3861⟩⟩,⟨⟨⟨(R u5 (R u1 Z200 1) 5),Z5353,(R u5 (R u1 Z200 1) 5),(R u5 (R u1 Z200 1) 5)⟩,⟨Z1350,Z6684,Z1350,Z1350⟩,⟨Z2171,Z7294,Z2171,Z2171⟩,Z3077⟩,⟨⟨Z565,Z5583,Z565,Z565⟩,⟨Z1505,(R Z6855 u99 99),Z1505,Z1505⟩,⟨Z2329,(R (R Z7455 u99 99) u116 116),Z2329,Z2329⟩,Z3318⟩,⟨⟨(R u51 Z945 51),Z5788,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z7007 u99 99),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2508 113),(R Z7603 u99 99),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3642⟩,⟨⟨Z1147,Z6340,Z1147,Z1147⟩,⟨Z1968,(R Z7137 u99 99),Z1968,Z1968⟩,⟨(R u119 (R Z2839 u115 115) 119),(R Z7703 u99 99),(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩,Z3883⟩⟩,⟨⟨⟨(R u5 Z304 5),Z5402,(R u5 Z304 5),(R u5 Z304 5)⟩,⟨Z1390,Z6740,Z1390,Z1390⟩,⟨Z2193,Z7341,Z2193,Z2193⟩,(R (R Z3130 u53 53) u57 57)⟩,⟨⟨(R u5 Z638 5),Z5646,(R u5 Z638 5),(R u5 Z638 5)⟩,⟨(R u32 Z1530 32),(R Z6908 u99 99),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2349 48),Z7498,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3417⟩,⟨⟨Z1018,Z5861,Z1018,Z1018⟩,⟨Z1819,Z7050,Z1819,Z1819⟩,⟨(R u51 Z2633 51),Z7636,(R u51 Z2633 51),(R u51 Z2633 51)⟩,Z3706⟩,⟨⟨(R u32 Z1203 32),Z6455,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u119 Z2019 119),(R Z7161 u116 116),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u113 Z2936 113),Z7725,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4929⟩⟩,⟨⟨⟨Z379,Z5447,Z379,Z379⟩,⟨(R u32 Z1420 32),Z6791,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2240 u99 99),(R Z7368 u99 99),(R Z2240 u99 99),(R Z2240 u99 99)⟩,Z3163⟩,⟨⟨(R (R u78 Z723 78) u80 80),Z5697,(R (R u78 Z723 78) u80 80),(R (R u78 Z723 78) u80 80)⟩,⟨(R u32 Z1576 32),Z6959,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2403 48),(R (R Z7533 u99 99) u116 116),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3496⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z6024,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z1871,(R Z7076 u116 116),Z1871,Z1871⟩,⟨(R u113 Z2725 113),(R Z7655 u99 99),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3823⟩,⟨⟨(R u96 Z1247 96),(R Z6536 u99 99),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2070 112),Z7215,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2987,(R Z7758 u116 116),Z2987,Z2987⟩,Z4995⟩⟩⟩,⟨⟨⟨⟨(R u67 Z172 67),Z5302,(R u67 Z172 67),(R u67 Z172 67)⟩,⟨Z1333,Z6612,Z1333,Z1333⟩,⟨Z2146,(R Z7257 u99 99),Z2146,Z2146⟩,⟨Z3029,Z7801,Z3029,Z3029⟩⟩,⟨⟨Z519,Z5494,Z519,Z519⟩,⟨Z1485,Z6832,Z1485,Z1485⟩,⟨(R u112 Z2287 112),(R Z7428 u116 116),(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R u119 Z3255 119)⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5749,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1645 96),(R Z6986 u116 116),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2472 112),(R Z7579 u99 99),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3614⟩,⟨⟨Z1133,Z6236,Z1133,Z1133⟩,⟨Z1951,Z7116,Z1951,Z1951⟩,⟨Z2782,Z7686,Z2782,Z2782⟩,Z3865⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z5375,(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,⟨Z1355,Z6712,Z1355,Z1355⟩,⟨Z2178,Z7307,Z2178,Z2178⟩,Z3088⟩,⟨⟨Z590,Z5598,Z590,Z590⟩,⟨Z1510,Z6886,Z1510,Z1510⟩,⟨Z2335,(R Z7460 u99 99),Z2335,Z2335⟩,Z3333⟩,⟨⟨(R u67 Z970 67),Z5815,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨Z1750,Z7014,Z1750,Z1750⟩,⟨(R u113 Z2554 113),Z7611,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3654⟩,⟨⟨Z1177,(R Z6368 u99 99),Z1177,Z1177⟩,⟨Z1973,(R Z7142 u99 99),Z1973,Z1973⟩,⟨Z2866,Z7707,Z2866,Z2866⟩,Z4737⟩⟩,⟨⟨⟨(R u5 Z316 5),Z5413,(R u5 Z316 5),(R u5 Z316 5)⟩,⟨Z1398,Z6745,Z1398,Z1398⟩,⟨Z2205,Z7346,Z2205,Z2205⟩,Z3138⟩,⟨⟨Z660,Z5653,Z660,Z660⟩,⟨(R u96 Z1547 96),(R Z6923 u99 99),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2362 48),Z7504,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3428⟩,⟨⟨(R Z1037 u116 116),Z5869,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1828,Z7058,Z1828,Z1828⟩,⟨Z2645,Z7641,Z2645,Z2645⟩,Z3756⟩,⟨⟨(R u32 Z1218 32),(R Z6469 u116 116),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2038 48),Z7170,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2946,(R Z7733 u99 99),Z2946,Z2946⟩,Z4954⟩⟩,⟨⟨⟨Z391,Z5455,Z391,Z391⟩,⟨(R u32 Z1431 32),Z6808,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2247 48),Z7399,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3182⟩,⟨⟨Z742,Z5707,Z742,Z742⟩,⟨(R u96 Z1601 96),Z6963,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2409 48),(R Z7540 u116 116),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3512⟩,⟨⟨Z1099,Z6092,Z1099,Z1099⟩,⟨Z1899,(R Z7089 u116 116),Z1899,Z1899⟩,⟨Z2749,Z7660,Z2749,Z2749⟩,Z3830⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z6548 u116 116),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2076 112),Z7227,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2992,(R Z7774 u99 99),Z2992,Z2992⟩,Z5002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z5016,(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨Z1293,Z6564,Z1293,Z1293⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7232 u116 116),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2997,(R Z7780 u99 99),Z2997,Z2997⟩⟩,⟨⟨Z459,Z5467,Z459,Z459⟩,⟨(R u96 Z1446 96),Z6819,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2260 48),Z7413,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3206⟩,⟨⟨(R Z771 u80 80),Z5715,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u96 Z1606 96),Z6971,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2431 112),(R Z7554 u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3528⟩,⟨⟨Z1116,(R Z6148 u116 116),Z1116,Z1116⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z7098 u99 99),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2762,(R Z7667 u116 116),Z2762,Z2762⟩,Z3847⟩⟩,⟨⟨⟨(R u67 Z177 67),Z5321,(R u67 Z177 67),(R u67 Z177 67)⟩,⟨Z1339,Z6644,Z1339,Z1339⟩,⟨Z2159,(R Z7263 u99 99),Z2159,Z2159⟩,⟨(R Z3047 u115 115),(R Z7818 u116 116),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5502,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1498,Z6838,Z1498,Z1498⟩,⟨Z2313,(R Z7438 u116 116),Z2313,Z2313⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z927,Z5770,Z927,Z927⟩,⟨(R u96 Z1652 96),(R Z6995 u116 116),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2478 112),(R Z7591 u116 116),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3620⟩,⟨⟨Z1140,Z6276,Z1140,Z1140⟩,⟨Z1957,(R Z7128 u99 99),Z1957,Z1957⟩,⟨(R u119 Z2821 119),(R Z7691 u116 116),(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z3871⟩⟩,⟨⟨⟨Z263,Z5383,Z263,Z263⟩,⟨Z1360,(R Z6722 u99 99),Z1360,Z1360⟩,⟨Z2184,(R Z7326 u116 116),Z2184,Z2184⟩,(R Z3104 u116 116)⟩,⟨⟨(R Z613 u80 80),Z5618,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1515,(R Z6892 u99 99),Z1515,Z1515⟩,⟨Z2340,(R Z7477 u116 116),Z2340,Z2340⟩,Z3351⟩,⟨⟨Z1001,Z5848,Z1001,Z1001⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z7025 u116 116),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R Z2574 u116 116),(R Z7620 u116 116),(R Z2574 u116 116),(R Z2574 u116 116)⟩,Z3675⟩,⟨⟨(R u119 Z1187 119),Z6396,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨Z1990,Z7149,Z1990,Z1990⟩,⟨(R u113 Z2921 113),Z7715,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4875⟩⟩,⟨⟨⟨(R u67 Z343 67),Z5433,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨Z1406,(R Z6758 u116 116),Z1406,Z1406⟩,⟨Z2227,(R Z7353 u99 99),Z2227,Z2227⟩,Z3152⟩,⟨⟨(R u78 Z705 78),Z5665,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R u96 Z1558 96),Z6934,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2385 112),Z7515,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3437⟩,⟨⟨Z1042,Z5983,Z1042,Z1042⟩,⟨Z1859,Z7066,Z1859,Z1859⟩,⟨(R u113 Z2712 113),Z7647,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3762⟩,⟨⟨(R u96 Z1235 96),(R Z6500 u99 99),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2048 48),Z7186,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7739 u99 99),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z4980⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u99 99),Z5055,(R (R u67 Z139 67) u99 99),(R (R u67 Z139 67) u99 99)⟩,⟨(R (R Z1306 u73 73) u81 81),(R Z6576 u99 99),(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z7239 u99 99),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R u51 Z3007 51),(R (R Z7785 u99 99) u116 116),(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨(R u78 Z497 78),Z5474,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨(R u96 Z1456 96),(R Z6823 u116 116),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2274 112),(R Z7417 u116 116),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3211⟩,⟨⟨(R Z775 u80 80),Z5737,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u32 Z1627 32),Z6975,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2435 112),(R Z7569 u99 99),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3560⟩,⟨⟨Z1125,Z6163,Z1125,Z1125⟩,⟨Z1930,Z7108,Z1930,Z1930⟩,⟨Z2774,(R Z7673 u116 116),Z2774,Z2774⟩,Z3858⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5347,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1343,(R Z6668 u116 116),Z1343,Z1343⟩,⟨Z2166,(R Z7278 u116 116),Z2166,Z2166⟩,Z3052⟩,⟨⟨(R u67 Z555 67),Z5508,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨Z1502,(R Z6851 u99 99),Z1502,Z1502⟩,⟨Z2326,Z7452,Z2326,Z2326⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5784,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1712,(R (R Z7003 u99 99) u116 116),Z1712,Z1712⟩,⟨(R u112 Z2484 112),(R (R Z7599 u99 99) u116 116),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3637⟩,⟨⟨Z1144,Z6308,Z1144,Z1144⟩,⟨Z1962,Z7134,Z1962,Z1962⟩,⟨(R u119 (R Z2835 u115 115) 119),(R Z7698 u99 99),(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩,Z3876⟩⟩,⟨⟨⟨(R u78 Z293 78),Z5397,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1385,Z6732,Z1385,Z1385⟩,⟨Z2188,Z7335,Z2188,Z2188⟩,Z3115⟩,⟨⟨Z618,Z5637,Z618,Z618⟩,⟨(R u32 Z1520 32),Z6898,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2345,(R Z7492 u99 99),Z2345,Z2345⟩,Z3394⟩,⟨⟨Z1015,Z5855,Z1015,Z1015⟩,⟨(R u51 Z1782 51),Z7045,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u51 (R u49 Z2589 49) 51),Z7633,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,Z3701⟩,⟨⟨(R u119 Z1192 119),Z6440,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u119 Z2013 119),Z7156,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u113 Z2930 113),(R Z7721 u116 116),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4903⟩⟩,⟨⟨⟨Z354,Z5442,Z354,Z354⟩,⟨Z1413,Z6781,Z1413,Z1413⟩,⟨(R Z2237 u99 99),(R Z7363 u99 99),(R Z2237 u99 99),(R Z2237 u99 99)⟩,Z3156⟩,⟨⟨(R (R u78 Z719 78) u80 80),Z5679,(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,⟨(R u32 Z1573 32),Z6947,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 (R u78 Z2389 78) 112),(R Z7525 u116 116),(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩,Z3491⟩,⟨⟨(R (R Z1064 u17 17) u53 53),(R Z6008 u116 116),(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R (R Z1868 u99 99) u116 116),Z7070,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R u119 (R u113 Z2719 113) 119),(R Z7652 u99 99),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,Z3813⟩,⟨⟨(R u96 Z1242 96),Z6525,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2064 112),(R Z7196 u116 116),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2978,(R Z7754 u116 116),Z2978,Z2978⟩,Z4985⟩⟩⟩,⟨⟨⟨⟨Z160,Z5269,Z160,Z160⟩,⟨Z1317,(R Z6596 u99 99),Z1317,Z1317⟩,⟨Z2138,Z7245,Z2138,Z2138⟩,⟨Z3018,(R Z7794 u99 99),Z3018,Z3018⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z5488,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨Z1479,Z6828,Z1479,Z1479⟩,⟨(R u112 Z2281 112),Z7423,(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R u119 Z3252 119)⟩,⟨⟨Z883,Z5744,Z883,Z883⟩,⟨(R u32 Z1642 32),(R Z6983 u99 99),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2464 48),Z7573,(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3589⟩,⟨⟨Z1129,Z6205,Z1129,Z1129⟩,⟨Z1946,(R Z7112 u116 116),Z1946,Z1946⟩,⟨Z2779,Z7679,Z2779,Z2779⟩,Z3862⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z5357,(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,⟨Z1351,Z6701,Z1351,Z1351⟩,⟨Z2172,Z7295,Z2172,Z2172⟩,Z3078⟩,⟨⟨Z567,Z5587,Z567,Z567⟩,⟨Z1506,(R Z6857 u116 116),Z1506,Z1506⟩,⟨Z2330,(R Z7456 u99 99),Z2330,Z2330⟩,Z3326⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5801,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z7008 u99 99),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2515 113),(R Z7604 u99 99),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3644⟩,⟨⟨Z1148,Z6348,Z1148,Z1148⟩,⟨Z1969,(R Z7138 u99 99),Z1969,Z1969⟩,⟨Z2840,(R Z7704 u99 99),Z2840,Z2840⟩,Z3885⟩⟩,⟨⟨⟨Z308,Z5403,Z308,Z308⟩,⟨Z1395,Z6741,Z1395,Z1395⟩,⟨Z2202,Z7343,Z2202,Z2202⟩,(R (R Z3131 u53 53) u57 57)⟩,⟨⟨(R u78 Z647 78),Z5649,(R u78 Z647 78),(R u78 Z647 78)⟩,⟨(R u32 Z1532 32),Z6919,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2350 48),Z7499,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3418⟩,⟨⟨Z1027,Z5862,Z1027,Z1027⟩,⟨Z1820,Z7051,Z1820,Z1820⟩,⟨(R u51 Z2634 51),(R Z7637 u116 116),(R u51 Z2634 51),(R u51 Z2634 51)⟩,Z3708⟩,⟨⟨(R u32 Z1212 32),(R Z6457 u99 99),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2025 u99 99),(R Z7162 u116 116),(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨(R u113 Z2937 113),Z7730,(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z4940⟩⟩,⟨⟨⟨Z380,Z5449,Z380,Z380⟩,⟨(R u32 Z1424 32),Z6793,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2241 u99 99),Z7375,(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3164⟩,⟨⟨Z735,Z5701,Z735,Z735⟩,⟨(R u32 Z1579 32),Z6960,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2404 48),(R Z7534 u99 99),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3498⟩,⟨⟨(R (R Z1093 u69 69) u81 81),(R Z6068 u99 99),(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z1873,Z7080,Z1873,Z1873⟩,⟨(R u113 Z2726 113),(R Z7657 u99 99),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3827⟩,⟨⟨Z1254,Z6541,Z1254,Z1254⟩,⟨(R u112 Z2071 112),(R Z7218 u99 99),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2988,(R Z7769 u99 99),Z2988,Z2988⟩,Z4996⟩⟩⟩,⟨⟨⟨⟨(R u67 Z173 67),Z5309,(R u67 Z173 67),(R u67 Z173 67)⟩,⟨Z1335,Z6624,Z1335,Z1335⟩,⟨Z2154,(R Z7258 u99 99),Z2154,Z2154⟩,⟨Z3035,(R Z7803 u116 116),Z3035,Z3035⟩⟩,⟨⟨Z522,Z5495,Z522,Z522⟩,⟨Z1486,(R Z6833 u116 116),Z1486,Z1486⟩,⟨Z2292,Z7431,Z2292,Z2292⟩,Z3256⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5750,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1647 96),Z6987,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2473 112),(R Z7582 u116 116),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3615⟩,⟨⟨Z1134,(R Z6260 u99 99),Z1134,Z1134⟩,⟨Z1953,Z7117,Z1953,Z1953⟩,⟨Z2783,Z7687,Z2783,Z2783⟩,Z3866⟩⟩,⟨⟨⟨(R u5 (R u1 Z211 1) 5),Z5376,(R u5 (R u1 Z211 1) 5),(R u5 (R u1 Z211 1) 5)⟩,⟨Z1356,Z6713,Z1356,Z1356⟩,⟨Z2179,(R Z7311 u99 99),Z2179,Z2179⟩,(R Z3099 u116 116)⟩,⟨⟨Z591,Z5602,Z591,Z591⟩,⟨Z1511,Z6887,Z1511,Z1511⟩,⟨Z2336,(R Z7462 u116 116),Z2336,Z2336⟩,Z3335⟩,⟨⟨(R u67 Z979 67),Z5816,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨Z1755,(R Z7016 u116 116),Z1755,Z1755⟩,⟨(R u113 Z2555 113),(R Z7612 u116 116),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3656⟩,⟨⟨(R u119 Z1178 119),Z6373,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨Z1974,(R Z7143 u99 99),Z1974,Z1974⟩,⟨(R u119 Z2869 119),Z7709,(R u119 Z2869 119),(R u119 Z2869 119)⟩,Z4743⟩⟩,⟨⟨⟨Z320,Z5414,Z320,Z320⟩,⟨Z1399,Z6746,Z1399,Z1399⟩,⟨Z2209,(R Z7347 u116 116),Z2209,Z2209⟩,Z3141⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5654,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 (R u78 Z1548 78) 96),(R Z6926 u116 116),(R u96 (R u78 Z1548 78) 96),(R u96 (R u78 Z1548 78) 96)⟩,⟨(R u112 Z2375 112),(R Z7506 u116 116),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3430⟩,⟨⟨(R Z1038 u116 116),Z5870,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1834,(R Z7059 u99 99),Z1834,Z1834⟩,⟨Z2646,(R Z7643 u99 99),Z2646,Z2646⟩,Z3758⟩,⟨⟨(R u32 Z1219 32),(R Z6472 u116 116),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2039 48),Z7171,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2958,(R Z7734 u99 99),Z2958,Z2958⟩,Z4959⟩⟩,⟨⟨⟨Z395,Z5459,Z395,Z395⟩,⟨(R u32 Z1432 32),(R Z6809 u99 99),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2248 48),(R Z7402 u99 99),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3184⟩,⟨⟨Z747,Z5708,Z747,Z747⟩,⟨(R u96 Z1602 96),Z6964,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2410 48),Z7544,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3515⟩,⟨⟨Z1101,Z6096,Z1101,Z1101⟩,⟨Z1900,Z7090,Z1900,Z1900⟩,⟨Z2750,(R Z7661 u116 116),Z2750,Z2750⟩,Z3832⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z6552,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2083,Z7228,Z2083,Z2083⟩,⟨Z2993,(R Z7775 u99 99),Z2993,Z2993⟩,Z5006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z5020,(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨(R (R Z1301 u73 73) u81 81),(R Z6569 u99 99),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2110,Z7235,Z2110,Z2110⟩,⟨Z2998,(R Z7781 u99 99),Z2998,Z2998⟩⟩,⟨⟨Z475,Z5468,Z475,Z475⟩,⟨(R u96 Z1450 96),(R Z6820 u99 99),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2261 48),(R Z7414 u99 99),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3207⟩,⟨⟨(R Z772 u80 80),Z5716,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u96 Z1607 96),Z6972,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2432 112),(R Z7555 u116 116),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3553⟩,⟨⟨Z1121,Z6152,Z1121,Z1121⟩,⟨(R (R Z1922 u69 69) u97 97),Z7099,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2770,Z7668,Z2770,Z2770⟩,Z3848⟩⟩,⟨⟨⟨Z185,Z5331,Z185,Z185⟩,⟨Z1340,Z6648,Z1340,Z1340⟩,⟨Z2162,(R Z7264 u99 99),Z2162,Z2162⟩,⟨(R Z3049 u115 115),(R Z7820 u116 116),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R u67 Z543 67),Z5505,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨Z1499,Z6845,Z1499,Z1499⟩,⟨Z2314,(R Z7444 u99 99),Z2314,Z2314⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5771,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1654 96),Z6998,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2479 112),Z7595,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3632⟩,⟨⟨Z1141,Z6284,Z1141,Z1141⟩,⟨Z1958,Z7129,Z1958,Z1958⟩,⟨(R u119 Z2823 119),Z7695,(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3872⟩⟩,⟨⟨⟨(R u78 Z287 78),Z5384,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1374,Z6724,Z1374,Z1374⟩,⟨Z2185,Z7330,Z2185,Z2185⟩,Z3105⟩,⟨⟨(R Z614 u80 80),Z5619,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1516,Z6893,Z1516,Z1516⟩,⟨Z2341,Z7489,Z2341,Z2341⟩,Z3357⟩,⟨⟨Z1003,Z5849,Z1003,Z1003⟩,⟨(R (R Z1763 u66 66) u97 97),Z7034,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u51 (R u49 Z2577 49) 51),(R Z7621 u116 116),(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩,Z3684⟩,⟨⟨Z1188,(R Z6416 u99 99),Z1188,Z1188⟩,⟨(R Z2001 u55 55),Z7150,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u113 Z2924 113),Z7716,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4892⟩⟩,⟨⟨⟨(R u67 Z344 67),Z5434,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨Z1407,Z6761,Z1407,Z1407⟩,⟨Z2228,(R Z7356 u116 116),Z2228,Z2228⟩,Z3153⟩,⟨⟨(R u78 Z706 78),Z5666,(R u78 Z706 78),(R u78 Z706 78)⟩,⟨(R u96 (R u78 Z1559 78) 96),(R Z6937 u99 99),(R u96 (R u78 Z1559 78) 96),(R u96 (R u78 Z1559 78) 96)⟩,⟨(R u112 Z2386 112),Z7519,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3439⟩,⟨⟨Z1044,Z5984,Z1044,Z1044⟩,⟨(R (R Z1865 u99 99) u116 116),Z7067,(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨(R u113 Z2713 113),Z7649,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3763⟩,⟨⟨(R u96 Z1236 96),(R Z6512 u116 116),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2050 48),Z7189,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7740 u99 99),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z4981⟩⟩⟩,⟨⟨⟨⟨Z141,Z5056,Z141,Z141⟩,⟨Z1307,(R (R Z6580 u99 99) u116 116),Z1307,Z1307⟩,⟨(R (R Z2134 u73 73) u97 97),Z7240,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R u51 Z3008 51),(R (R Z7786 u99 99) u116 116),(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨(R u78 Z498 78),Z5475,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u96 Z1457 96),Z6824,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2275 112),Z7418,(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R Z3235 u55 55)⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5738,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1628 32),(R Z6976 u116 116),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2436 112),Z7570,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3561⟩,⟨⟨Z1126,Z6164,Z1126,Z1126⟩,⟨Z1931,(R Z7109 u99 99),Z1931,Z1931⟩,⟨Z2775,(R Z7675 u116 116),Z2775,Z2775⟩,Z3859⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z5351,(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,⟨Z1347,(R Z6672 u116 116),Z1347,Z1347⟩,⟨Z2167,(R Z7280 u116 116),Z2167,Z2167⟩,Z3054⟩,⟨⟨(R u67 Z556 67),Z5543,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨Z1503,(R Z6853 u99 99),Z1503,Z1503⟩,⟨Z2327,(R Z7453 u99 99),Z2327,Z2327⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5785,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1723,(R Z7004 u99 99),Z1723,Z1723⟩,⟨(R u112 (R Z2487 u80 80) 112),(R Z7600 u99 99),(R u112 (R Z2487 u80 80) 112),(R u112 (R Z2487 u80 80) 112)⟩,Z3639⟩,⟨⟨Z1145,Z6320,Z1145,Z1145⟩,⟨Z1963,Z7135,Z1963,Z1963⟩,⟨(R u119 (R Z2836 u115 115) 119),(R (R Z7699 u99 99) u116 116),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩,Z3880⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5398,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1388,Z6736,Z1388,Z1388⟩,⟨Z2189,(R Z7337 u116 116),Z2189,Z2189⟩,Z3121⟩,⟨⟨(R u5 Z632 5),Z5638,(R u5 Z632 5),(R u5 Z632 5)⟩,⟨(R u32 Z1521 32),Z6899,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2346,(R Z7495 u116 116),Z2346,Z2346⟩,Z3395⟩,⟨⟨Z1016,Z5856,Z1016,Z1016⟩,⟨(R (R Z1787 u3 3) u33 33),Z7046,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z7634 u99 99),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3703⟩,⟨⟨(R u119 Z1194 119),Z6444,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u119 Z2017 119),(R Z7158 u116 116),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u113 Z2933 113),(R Z7722 u116 116),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4923⟩⟩,⟨⟨⟨Z375,Z5444,Z375,Z375⟩,⟨(R u32 Z1414 32),(R Z6784 u99 99),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2238,(R (R Z7364 u99 99) u116 116),Z2238,Z2238⟩,Z3157⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z5692,(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R u32 Z1574 32),(R Z6950 u99 99),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 (R u78 Z2390 78) 112),(R Z7531 u99 99),(R u112 (R u78 Z2390 78) 112),(R u112 (R u78 Z2390 78) 112)⟩,Z3493⟩,⟨⟨Z1077,Z6012,Z1077,Z1077⟩,⟨(R (R Z1869 u99 99) u116 116),Z7071,(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨(R u119 (R u113 Z2720 113) 119),(R Z7653 u99 99),(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩,Z3814⟩,⟨⟨(R u96 Z1244 96),Z6528,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2065 112),Z7202,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2982,(R Z7756 u116 116),Z2982,Z2982⟩,Z4990⟩⟩⟩,⟨⟨⟨⟨Z161,Z5284,Z161,Z161⟩,⟨Z1327,(R Z6600 u99 99),Z1327,Z1327⟩,⟨Z2144,Z7246,Z2144,Z2144⟩,⟨(R u51 Z3019 51),(R Z7795 u99 99),(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨Z512,Z5489,Z512,Z512⟩,⟨Z1483,Z6829,Z1483,Z1483⟩,⟨(R u112 Z2285 112),Z7424,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3253⟩,⟨⟨Z894,Z5745,Z894,Z894⟩,⟨(R u96 Z1643 96),Z6984,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2469 48),Z7576,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3591⟩,⟨⟨Z1130,(R Z6212 u116 116),Z1130,Z1130⟩,⟨Z1949,Z7113,Z1949,Z1949⟩,⟨Z2780,Z7680,Z2780,Z2780⟩,Z3863⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z5362,(R u5 (R u1 Z205 1) 5),(R u5 (R u1 Z205 1) 5)⟩,⟨Z1353,Z6704,Z1353,Z1353⟩,⟨Z2176,(R Z7298 u99 99),Z2176,Z2176⟩,Z3081⟩,⟨⟨Z580,Z5588,Z580,Z580⟩,⟨Z1508,Z6866,Z1508,Z1508⟩,⟨Z2332,(R Z7458 u99 99),Z2332,Z2332⟩,Z3328⟩,⟨⟨Z967,Z5803,Z967,Z967⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z7010 u116 116),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z7605,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,Z3649⟩,⟨⟨Z1160,Z6357,Z1160,Z1160⟩,⟨Z1971,(R (R Z7139 u99 99) u116 116),Z1971,Z1971⟩,⟨(R Z2864 u55 55),Z7705,(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z3886⟩⟩,⟨⟨⟨Z309,Z5407,Z309,Z309⟩,⟨Z1396,(R Z6742 u116 116),Z1396,Z1396⟩,⟨Z2203,(R Z7344 u99 99),Z2203,Z2203⟩,Z3132⟩,⟨⟨(R u78 Z648 78),Z5651,(R u78 Z648 78),(R u78 Z648 78)⟩,⟨(R u32 Z1534 32),Z6920,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2359 48),Z7501,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3420⟩,⟨⟨Z1029,Z5865,Z1029,Z1029⟩,⟨Z1821,Z7053,Z1821,Z1821⟩,⟨(R u51 Z2637 51),Z7638,(R u51 Z2637 51),(R u51 Z2637 51)⟩,Z3710⟩,⟨⟨(R u32 Z1215 32),(R Z6460 u99 99),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2032 48),Z7164,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2939 113),Z7731,(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z4946⟩⟩,⟨⟨⟨Z382,Z5453,Z382,Z382⟩,⟨(R u32 Z1425 32),(R Z6800 u116 116),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2242,(R Z7386 u116 116),Z2242,Z2242⟩,Z3167⟩,⟨⟨Z738,Z5704,Z738,Z738⟩,⟨(R u96 Z1599 96),Z6961,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2405 48),(R Z7536 u99 99),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3500⟩,⟨⟨(R (R Z1094 u69 69) u81 81),(R Z6080 u116 116),(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨(R u5 Z1880 5),Z7083,(R u5 Z1880 5),(R u5 Z1880 5)⟩,⟨Z2734,(R Z7658 u99 99),Z2734,Z2734⟩,Z3828⟩,⟨⟨Z1255,Z6543,Z1255,Z1255⟩,⟨(R u112 Z2073 112),(R Z7221 u116 116),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2989,(R (R Z7770 u99 99) u116 116),Z2989,Z2989⟩,Z4997⟩⟩⟩,⟨⟨⟨⟨(R u67 Z174 67),Z5311,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨Z1336,(R Z6632 u116 116),Z1336,Z1336⟩,⟨Z2155,(R (R Z7259 u99 99) u116 116),Z2155,Z2155⟩,⟨Z3038,(R Z7805 u116 116),Z3038,Z3038⟩⟩,⟨⟨Z531,Z5497,Z531,Z531⟩,⟨Z1487,Z6834,Z1487,Z1487⟩,⟨Z2295,Z7432,Z2295,Z2295⟩,(R u119 Z3257 119)⟩,⟨⟨Z920,Z5751,Z920,Z920⟩,⟨(R u96 Z1648 96),Z6989,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2474 112),Z7583,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3616⟩,⟨⟨Z1137,Z6264,Z1137,Z1137⟩,⟨Z1954,(R Z7119 u99 99),Z1954,Z1954⟩,⟨Z2784,(R Z7688 u99 99),Z2784,Z2784⟩,Z3868⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z5377,(R u5 (R u1 Z212 1) 5),(R u5 (R u1 Z212 1) 5)⟩,⟨Z1357,Z6718,Z1357,Z1357⟩,⟨Z2180,(R Z7314 u116 116),Z2180,Z2180⟩,(R Z3100 u116 116)⟩,⟨⟨Z593,Z5607,Z593,Z593⟩,⟨Z1512,Z6888,Z1512,Z1512⟩,⟨Z2337,(R Z7468 u116 116),Z2337,Z2337⟩,Z3337⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5834,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R Z1759 u97 97),Z7019,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2556 113),Z7616,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3660⟩,⟨⟨(R u119 Z1181 119),(R Z6380 u116 116),(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1975,(R Z7144 u99 99),Z1975,Z1975⟩,⟨(R u119 Z2870 119),Z7710,(R u119 Z2870 119),(R u119 Z2870 119)⟩,Z4816⟩⟩,⟨⟨⟨(R u67 Z332 67),Z5415,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨Z1401,Z6747,Z1401,Z1401⟩,⟨Z2218,Z7348,Z2218,Z2218⟩,Z3143⟩,⟨⟨(R u78 Z702 78),Z5656,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u96 Z1549 96),Z6929,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2376 112),Z7510,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3433⟩,⟨⟨(R Z1039 u116 116),Z5871,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1843,Z7060,Z1843,Z1843⟩,⟨Z2647,Z7644,Z2647,Z2647⟩,Z3759⟩,⟨⟨(R u32 Z1221 32),Z6476,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2041 48),Z7175,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2959,(R (R Z7735 u99 99) u116 116),Z2959,Z2959⟩,Z4960⟩⟩,⟨⟨⟨(R Z403 u80 80),Z5460,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u96 Z1440 96),(R Z6812 u116 116),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2254 48),Z7409,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3189⟩,⟨⟨Z748,Z5711,Z748,Z748⟩,⟨(R u96 Z1603 96),(R Z6965 u116 116),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2428 112),(R Z7546 u116 116),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3517⟩,⟨⟨Z1102,Z6108,Z1102,Z1102⟩,⟨Z1905,Z7093,Z1905,Z1905⟩,⟨Z2754,Z7664,Z2754,Z2754⟩,Z3842⟩,⟨⟨Z1281,Z6557,Z1281,Z1281⟩,⟨Z2084,(R Z7229 u99 99),Z2084,Z2084⟩,⟨Z2994,(R (R Z7776 u99 99) u116 116),Z2994,Z2994⟩,Z5011⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27339 ok27339)
