import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s19505 : Store4 := (node (node (node (node (node (node (lf 122889) (lf 9297978760649094119464) (lf 122889) (lf 122889)) (node (lf 12416639157) (lf 137448886583316) (lf 12416639157) (lf 12416639157)) (lf 6376087639) (lf 3391797)) (node (node (lf 84628054252200188107210760) (lf 9371864833728054919240) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1564833) (lf 15838576682) (lf 1564833) (lf 1564833)) (lf 8255266891) (lf 3457393)) (node (node (lf 97318121824421) (lf 17248911468) (lf 97318121824421) (lf 97318121824421)) (lf 1695823) (lf 2023543) (lf 9150404794865009737744)) (node (node (lf 8855234388183685070992) (lf 14093533196) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 65426915254355) (lf 140204578824415) (lf 7895990175650529263644))) (node (node (node (lf 109961364504713) (lf 8855401018067335692328) (lf 109961364504713) (lf 109961364504713)) (node (lf 138001394393267) (lf 7231871364596804927524) (lf 138001394393267) (lf 138001394393267)) (lf 778333) (lf 3457353)) (node (node (lf 119859250970780) (lf 9298239990318203011150) (lf 119859250970780) (lf 119859250970780)) (node (lf 178126521434181) (lf 135251876560946) (lf 178126521434181) (lf 178126521434181)) (lf 138554573168844) (lf 3506553)) (node (node (lf 10994736881380318609451) (lf 9126903816) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 7583965201) (lf 113643749955257345633878072) (lf 9298113855443775946768)) (node (node (lf 64324987412501) (lf 11140382734) (lf 64324987412501) (lf 64324987412501)) (lf 5973401673) (lf 3318163) (lf 7896134290838605381660))) (node (node (node (lf 1187857) (lf 9297978763947629002798) (lf 1187857) (lf 1187857)) (node (lf 16980091061) (lf 1107976775717437478) (lf 16980091061) (lf 16980091061)) (lf 1777825) (lf 3391829)) (node (node (lf 1319069) (lf 270350) (lf 1319069) (lf 1319069)) (node (lf 114912455598217) (lf 15570108490) (lf 114912455598217) (lf 114912455598217)) (lf 1144046262788145326) (lf 3473791)) (node (node (lf 1062952877965025444) (lf 107761266884616) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 14363033811) (lf 13946306041455445884986) (lf 8855220865286147522584)) (node (node (lf 9002857885867424759956) (lf 15972810766) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 16711885001) (lf 3424537) (lf 7600815249972386922526))) (node (node (node (lf 116558702772373) (lf 9372080992216517935150) (lf 116558702772373) (lf 116558702772373)) (node (lf 17114325179) (lf 8560235097389424853030) (lf 17114325179) (lf 17114325179)) (lf 1621361844068098088) (lf 3260771)) (node (node (lf 3154452519) (lf 945847192018108454) (lf 3154452519) (lf 3154452519)) (node (lf 59928820162635) (lf 130857722298476) (lf 59928820162635) (lf 59928820162635)) (lf 2007157) (lf 9297861653864642740240)) (node (node (lf 3288719401) (lf 134148203331596) (lf 3288719401) (lf 3288719401)) (lf 134704470319301) (lf 139105067245805) (lf 7822131141761518780444)) (node (node (lf 135801968418967) (lf 7748380189865518874644) (lf 135801968418967) (lf 135801968418967)) (lf 6241869909) (lf 3227943) (lf 7896161313535881281566)))) (node (node (node (node (lf 319503) (lf 8855337967672552390696) (lf 319503) (lf 319503)) (node (lf 12416622761) (lf 91269531746326) (lf 12416622761) (lf 12416622761)) (lf 8523604055) (lf 3350935)) (node (node (lf 101715094446217) (lf 8855392028460266979400) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548449) (lf 16778215466) (lf 1548449) (lf 1548449)) (lf 68727060930637) (lf 3178869)) (node (node (lf 101716168335497) (lf 141303082745930) (lf 101716168335497) (lf 101716168335497)) (lf 12322920488879407095822) (lf 1684412239320891446) (lf 7822320286348798918672)) (node (node (lf 168229171789875) (lf 16375513100) (lf 168229171789875) (lf 168229171789875)) (lf 119311441748119) (lf 9445881518900173848766) (lf 7896026204447548293148))) (node (node (node (lf 24740957921293) (lf 9372026945722454507560) (lf 24740957921293) (lf 24740957921293)) (node (lf 16845889723) (lf 97867541135396) (lf 16845889723) (lf 16845889723)) (lf 663585) (lf 3244363)) (node (node (lf 14832345237) (lf 9372081014206750490710) (lf 14832345237) (lf 14832345237)) (node (lf 14228717765) (lf 13153943620) (lf 14228717765) (lf 14228717765)) (lf 1135039063399170220) (lf 3277179)) (node (node (lf 1417261) (lf 1125974681820708872) (lf 1417261) (lf 1417261)) (lf 16174948557) (lf 136905641238745) (lf 7822122132363240767512)) (node (node (lf 101716973740197) (lf 4966400014) (lf 101716973740197) (lf 101716973740197)) (lf 8120901717) (lf 3482023) (lf 8043735265026314502172))) (node (node (node (lf 114359947894920) (lf 9298059828740921819182) (lf 114359947894920) (lf 114359947894920)) (node (lf 4228341815) (lf 7748515307749944885286) (lf 4228341815) (lf 4228341815)) (lf 1958121) (lf 3473755)) (node (node (lf 1315079681447624741) (lf 1157552657516003348) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1044953874766045380) (lf 16509747274) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 111225898279995991730552880) (lf 5829855753602429288464)) (node (node (lf 25841409253391) (lf 129751499767816) (lf 25841409253391) (lf 25841409253391)) (lf 48933972369477) (lf 139654890217690) (lf 9371765728147973521432)) (node (node (lf 1499191) (lf 129749620441102) (lf 1499191) (lf 1499191)) (lf 1794139) (lf 3375389) (lf 9297915704756752678942))) (node (node (node (lf 30238650343447) (lf 9298059833138968330294) (lf 30238650343447) (lf 30238650343447)) (node (lf 17114325167) (lf 9076870032243798425638) (lf 17114325167) (lf 17114325167)) (lf 16712016073) (lf 3211625)) (node (node (lf 12282306727) (lf 141302814277674) (lf 12282306727) (lf 12282306727)) (node (lf 59928551710733) (lf 134156391448686) (lf 59928551710733) (lf 59928551710733)) (lf 68727329169461) (lf 9297870661063897497616)) (node (node (lf 7583703081) (lf 10066509836) (lf 7583703081) (lf 7583703081)) (lf 119311307415701) (lf 9445872513900345131196) (lf 9371657643955939688476)) (node (node (lf 9076653869361651925158) (lf 9932455956) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 8389369933) (lf 3457321) (lf 9371909846634584522782)))) (node (node (node (node (lf 22541666230281) (lf 7896134297435675148328) (lf 22541666230281) (lf 22541666230281)) (node (lf 16711622825) (lf 10066935830) (lf 16711622825) (lf 16711622825)) (lf 8523603999) (lf 3473729)) (node (node (lf 7969822190145161560200) (lf 9298239987019668127816) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 2105529) (lf 1126030756914511914) (lf 2105529) (lf 2105529)) (lf 13429788193594314408012) (lf 3211639)) (node (node (lf 128105521160357) (lf 1157555961956515948) (lf 128105521160357) (lf 128105521160357)) (lf 15973728463) (lf 16712130743) (lf 7822338300747308433424)) (node (node (lf 12215287987) (lf 1126034055449444364) (lf 12215287987) (lf 12215287987)) (lf 135804116164759) (lf 1056889) (lf 7600959364060951412764))) (node (node (node (lf 1207006483456327693) (lf 9371765739143089799212) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 8389107765) (lf 129753378816036) (lf 8389107765) (lf 8389107765)) (lf 1827025) (lf 3359055)) (node (node (lf 12819095703) (lf 1157552656710696968) (lf 12819095703) (lf 12819095703)) (node (lf 57730333745221) (lf 130855037943876) (lf 57730333745221) (lf 57730333745221)) (lf 62129856700463) (lf 3441021)) (node (node (lf 59926403964965) (lf 8781316786604770230280) (lf 59926403964965) (lf 59926403964965)) (lf 16174948497) (lf 9445854497302006923448) (lf 6420178589958019465240)) (node (node (lf 134702322573461) (lf 97861501337614) (lf 134702322573461) (lf 134702322573461)) (lf 8120901657) (lf 3244301) (lf 9298122869240100470812))) (node (node (node (lf 29139004497941) (lf 9298086850338686091310) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228309023) (lf 115459861659686) (lf 4228309023) (lf 4228309023)) (lf 1958055) (lf 3440993)) (node (node (lf 99517413531813) (lf 11006910500) (lf 99517413531813) (lf 99517413531813)) (node (lf 1044953874766045320) (lf 130855977467986) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 132507057856721) (lf 7822104113566684741648)) (node (node (lf 61026049777679) (lf 137448081276936) (lf 61026049777679) (lf 61026049777679)) (lf 64327135158293) (lf 139654822838458) (lf 9371864807339775852568)) (node (node (lf 65424633258007) (lf 137447141359630) (lf 65424633258007) (lf 65424633258007)) (lf 12765696389844770185298) (lf 3440927) (lf 7600878300367170224158))) (node (node (node (lf 118208171548823) (lf 8855392018564662329398) (lf 118208171548823) (lf 118208171548823)) (node (lf 466993) (lf 13153894442) (lf 466993) (lf 466993)) (lf 1117024664621220008) (lf 3309933)) (node (node (lf 22542605918217) (lf 13154394180) (lf 22542605918217) (lf 22542605918217)) (node (lf 130306155323589) (lf 137455463252086) (lf 130306155323589) (lf 130306155323589)) (lf 1675407238955171892) (lf 8855193839290336739344)) (node (node (lf 11879702673) (lf 945847186716147724) (lf 11879702673) (lf 11879702673)) (lf 134704470204565) (lf 2089087) (lf 7822176177757792567324)) (node (node (lf 3825655849) (lf 107762072190996) (lf 3825655849) (lf 3825655849)) (lf 16980353243) (lf 3244331) (lf 7379481348182792060968)))) (node (node (node (node (lf 110511187435657) (lf 7896161319033439420456) (lf 110511187435657) (lf 110511187435657)) (node (lf 34638576115755) (lf 130851950936086) (lf 34638576115755) (lf 34638576115755)) (lf 17114587351) (lf 3293509)) (node (node (lf 1532063) (lf 9372026965513663807564) (lf 1532063) (lf 1532063)) (node (lf 9445588753034933305504) (lf 127555295051826) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 139104396091597) (lf 3408249)) (node (node (lf 8560118005452542083208) (lf 1157560360539963508) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 7583965263) (lf 16577650871) (lf 9150512881256066826256)) (node (node (lf 31339638579237) (lf 10066509838) (lf 31339638579237) (lf 31339638579237)) (lf 1108004270019068054) (lf 2105593) (lf 9298059818845317169180))) (node (node (node (lf 43432789811215) (lf 9371873825534146887724) (lf 43432789811215) (lf 43432789811215)) (node (lf 12685107373) (lf 137449960325156) (lf 12685107373) (lf 12685107373)) (lf 1810641) (lf 3277139)) (node (node (lf 270365) (lf 17247584268) (lf 270365) (lf 270365)) (node (lf 12101460473106039078920) (lf 1126007667170033732) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 13503521126143666798638) (lf 3359103)) (node (node (lf 130304007577765) (lf 7748380183268449107976) (lf 130304007577765) (lf 130304007577765)) (lf 185823237144659) (lf 69827377979451) (lf 7895963151853741735960)) (node (node (lf 134702859460773) (lf 606222) (lf 134702859460773) (lf 134702859460773)) (lf 14564384921) (lf 3457297) (lf 9372080982320913285148))) (node (node (node (lf 117108525703317) (lf 9371900848231422787630) (lf 117108525703317) (lf 117108525703317)) (node (lf 8523341855) (lf 134151559610406) (lf 8523341855) (lf 8523341855)) (lf 66528037642313) (lf 3539297)) (node (node (lf 12080971941) (lf 882796795087323174) (lf 12080971941) (lf 12080971941)) (node (lf 1486246156383649867) (lf 130857453863016) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 9445818464107210014896) (lf 6198808649475800924176)) (node (node (lf 130854635831471) (lf 107756703039500) (lf 130854635831471) (lf 130854635831471)) (lf 119311307530437) (lf 114852675792889672658419804) (lf 9298140881439586730008)) (node (node (lf 105015642841239) (lf 82473304375316) (lf 105015642841239) (lf 105015642841239)) (lf 138003676356819) (lf 3227941) (lf 8855337962174994251806))) (node (node (node (lf 117659959230615) (lf 9298239977124063477814) (lf 117659959230615) (lf 117659959230615)) (node (lf 96718788214909369626001440) (lf 1126007667169984554) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 7315742763) (lf 3285391)) (node (node (lf 57727112224777) (lf 1157559257807093828) (lf 57727112224777) (lf 57727112224777)) (lf 129756332400836) (lf 138555110105268) (lf 7379481334988652527632)) (node (node (lf 16174686381) (lf 137447141097484) (lf 16174686381) (lf 16174686381)) (lf 9002984002601856041108) (lf 115457138711704186097745982) (lf 7822194192156302082076)) (node (node (lf 8120639541) (lf 129752305074196) (lf 8120639541) (lf 8120639541)) (lf 16980353229) (lf 3162419) (lf 7379517376979811090472))))) (node (node (node (node (node (lf 188425) (lf 9371765736944066543656) (lf 188425) (lf 188425)) (node (lf 12416639145) (lf 1098959680724090900) (lf 12416639145) (lf 12416639145)) (lf 6376087631) (lf 3424567)) (node (node (lf 84628054252200188107194376) (lf 7896134315027861192776) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 2105535) (lf 15972810794) (lf 2105535) (lf 2105535)) (lf 8255266859) (lf 3482023)) (node (node (lf 101716168335525) (lf 17248927854) (lf 101716168335525) (lf 101716168335525)) (lf 61028331806795) (lf 69826975031351) (lf 9297978747454954586128)) (node (node (lf 1466419) (lf 15570108428) (lf 1466419) (lf 1466419)) (lf 65427317907539) (lf 140204578824383) (lf 8855220867485170778140))) (node (node (node (lf 109962438246537) (lf 9298122875837170237480) (lf 109962438246537) (lf 109962438246537)) (node (lf 16845873339) (lf 91270471270436) (lf 16845873339) (lf 16845873339)) (lf 778273) (lf 3490121)) (node (node (lf 1286173) (lf 9298122900026426048596) (lf 1286173) (lf 1286173)) (node (lf 178126521466949) (lf 137450899849266) (lf 178126521466949) (lf 178126521466949)) (lf 138554573168812) (lf 3187075)) (node (node (lf 1342130966160048171) (lf 666607512983814152) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 14027448525) (lf 136905775554793) (lf 9298239956233342550032)) (node (node (lf 64324987297813) (lf 1071947978161569806) (lf 64324987297813) (lf 64324987297813)) (lf 8120901719) (lf 3350935) (lf 8855364982673246896156))) (node (node (node (lf 9346855575561) (lf 7600896323561772761134) (lf 9346855575561) (lf 9346855575561)) (node (lf 12684992669) (lf 7231925408891845099558) (lf 12684992669) (lf 12684992669)) (lf 2105553) (lf 3424599)) (node (node (lf 1319065) (lf 1318926) (lf 1319065) (lf 1319065)) (node (lf 128107668906181) (lf 15838576714) (lf 128107668906181) (lf 128107668906181)) (lf 1974385) (lf 3506559)) (node (node (lf 1433647) (lf 9127411720) (lf 1433647) (lf 1433647)) (lf 14631469267) (lf 13946297033705294348346) (lf 9297942723055982067736)) (node (node (lf 9002839869819446395028) (lf 16375513102) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 14564270233) (lf 3473689) (lf 7822176178857304195102))) (node (node (node (lf 116560313385109) (lf 9371765743541136310324) (lf 116560313385109) (lf 116560313385109)) (node (lf 12819292335) (lf 8781596026274342125606) (lf 12819292335) (lf 12819292335)) (lf 1621357445551554600) (lf 3309923)) (node (node (lf 3691323431) (lf 1157540564095877158) (lf 3691323431) (lf 3691323431)) (node (lf 59928551710789) (lf 134156257230956) (lf 59928551710789) (lf 59928551710789)) (lf 68727597867093) (lf 9371648630159615164432)) (node (node (lf 7583703087) (lf 135247849177100) (lf 7583703087) (lf 7583703087)) (lf 117112149942421) (lf 139105067245757) (lf 7895918118056491204636)) (node (node (lf 105015642742935) (lf 8781397857995132813332) (lf 105015642742935) (lf 105015642742935)) (lf 8389369947) (lf 3260711) (lf 9298113863140357341214)))) (node (node (node (node (lf 319511) (lf 9298059825442386935848) (lf 319511) (lf 319511)) (node (lf 12416622745) (lf 10066673686) (lf 12416622745) (lf 12416622745)) (lf 6376054815) (lf 3375425)) (node (node (lf 119307280490633) (lf 9298113886230101524552) (lf 119307280490633) (lf 119307280490633)) (node (lf 2105533) (lf 115454224449578) (lf 2105533) (lf 2105533)) (lf 68727060930605) (lf 3277173)) (node (node (lf 97318121808009) (lf 141303216980042) (lf 97318121808009) (lf 97318121808009)) (lf 14899871951) (lf 1684415537855774774) (lf 7896107262643771342864)) (node (node (lf 168229171806259) (lf 16509747212) (lf 168229171806259) (lf 168229171806259)) (lf 135804250415255) (lf 2105473) (lf 8855256896282189807644))) (node (node (node (lf 42333143965709) (lf 9372080988917983051816) (lf 42333143965709) (lf 42333143965709)) (node (lf 16845856947) (lf 107763145932836) (lf 16845856947) (lf 16845856947)) (lf 106390194915959185433296928) (lf 3260747)) (node (node (lf 990895282853224596) (lf 9372081028500401651824) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 14228750533) (lf 115461874925636) (lf 14228750533) (lf 14228750533)) (lf 1957999) (lf 3375485)) (node (node (lf 26941055131661) (lf 666607514460258312) (lf 26941055131661) (lf 26941055131661)) (lf 14027432081) (lf 9445854497302812360920) (lf 7895909108658213191704)) (node (node (lf 103915996995749) (lf 130849266024462) (lf 103915996995749) (lf 103915996995749)) (lf 5973385241) (lf 3514795) (lf 8855392004271011168284))) (node (node (node (lf 114361021759633) (lf 9371864819434403758126) (lf 114361021759633) (lf 114361021759633)) (node (lf 4228341807) (lf 8560172046994641551398) (lf 4228341807) (lf 4228341807)) (lf 2023657) (lf 3318163)) (node (node (lf 160531650773029) (lf 1157554856539291668) (lf 160531650773029) (lf 160531650773029)) (node (lf 972891882211803272) (lf 16778215498) (lf 972891882211803272) (lf 972891882211803272)) (lf 111225898279994892218925104) (lf 6420151563962208682000)) (node (node (lf 61026049810471) (lf 130851011411976) (lf 61026049810471) (lf 61026049810471)) (lf 51132995625029) (lf 139654890217658) (lf 7822320290746845429784)) (node (node (lf 65425170161715) (lf 130849266286606) (lf 65425170161715) (lf 65425170161715)) (lf 51133398278219) (lf 3391773) (lf 7379481342685233922078))) (node (node (node (lf 47830836387863) (lf 9371846809433940754486) (lf 47830836387863) (lf 47830836387863)) (node (lf 17114325151) (lf 11945787434) (lf 17114325151) (lf 17114325151)) (lf 16712016041) (lf 3309929)) (node (node (lf 12282355879) (lf 141303082745898) (lf 12282355879) (lf 12282355879)) (node (lf 44535388872717) (lf 135255903092846) (lf 44535388872717) (lf 44535388872717)) (lf 1675407239156768852) (lf 7379454313390888255504)) (node (node (lf 7583703057) (lf 11006148620) (lf 7583703057) (lf 7583703057)) (lf 134704738771093) (lf 9445872513900345000124) (lf 6715371533333206204444)) (node (node (lf 9076653869361651925142) (lf 945837291111530516) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 8389369885) (lf 3522857) (lf 9298239963929923944478)))) (node (node (node (node (lf 40133852274697) (lf 8855364989270316662824) (lf 40133852274697) (lf 40133852274697)) (node (lf 16711622809) (lf 115458787917846) (lf 16711622809) (lf 16711622809)) (lf 14967070935) (lf 3522881)) (node (node (lf 1302685) (lf 8855365009061525962828) (lf 1302685) (lf 1302685)) (node (lf 1450145) (lf 107764085456946) (lf 1450145) (lf 1450145)) (lf 13429788193594314407980) (lf 3252619)) (node (node (lf 128104447385737) (lf 1157559260491448428) (lf 128104447385737) (lf 128104447385737)) (lf 1712209) (lf 17114783959) (lf 9371864802941729341456)) (node (node (lf 12483723443) (lf 9932275726) (lf 12483723443) (lf 12483723443)) (lf 135804653068439) (lf 1056881) (lf 7822320292945868685340))) (node (node (node (lf 1207006484530069517) (lf 7600977387255553949740) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 8389107757) (lf 130852890460196) (lf 8389107757) (lf 8389107757)) (lf 2105567) (lf 3457359)) (node (node (lf 14966579351) (lf 1157554855733985288) (lf 14966579351) (lf 14966579351)) (node (lf 57729259970569) (lf 134153572876356) (lf 57729259970569) (lf 57729259970569)) (lf 69826438094895) (lf 3473789)) (node (node (lf 59927477723179) (lf 82472499068936) (lf 59927477723179) (lf 59927477723179)) (lf 8855378520966094717072) (lf 9445854496202495295672) (lf 7600770210677578252312)) (node (node (lf 101716973625493) (lf 945853783786012686) (lf 101716973625493) (lf 101716973625493)) (lf 14564384981) (lf 3293453) (lf 9371909845535072895004))) (node (node (node (lf 46731190542357) (lf 9371873826633658515502) (lf 46731190542357) (lf 46731190542357)) (node (lf 8523341879) (lf 127554489745446) (lf 8523341879) (lf 8523341879)) (lf 2023591) (lf 3473761)) (node (node (lf 98967590600869) (lf 17248321572) (lf 98967590600869) (lf 98967590600869)) (node (lf 8560262142083443753096) (lf 134154512400466) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 132507057660081) (lf 7895891089861657165840)) (node (node (lf 61027123585039) (lf 9003083039456151584776) (lf 61027123585039) (lf 61027123585039)) (lf 64327135043605) (lf 2072701) (lf 8855364980474223640600)) (node (node (lf 93696104730989123407757334) (lf 1071972167417741326) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 12765696389844770185290) (lf 3490079) (lf 9297978755151535980574))) (node (node (node (lf 118209782210711) (lf 9298113876334496874550) (lf 118209782210711) (lf 118209782210711)) (node (lf 1056825) (lf 107757106135082) (lf 1056825) (lf 1056825)) (lf 7449976939) (lf 3211631)) (node (node (lf 57727112241189) (lf 17248583748) (lf 57727112241189) (lf 57727112241189)) (node (lf 130306960629957) (lf 1126015363751493706) (lf 130306960629957) (lf 130306960629957)) (lf 136905641074869) (lf 9297915697060171284496)) (node (node (lf 16174686383) (lf 344076) (lf 16174686383) (lf 16174686383)) (lf 9003002018649834406084) (lf 69827243729007) (lf 7895963154052764991516)) (node (node (lf 3825655833) (lf 9932718100) (lf 3825655833) (lf 3825655833)) (lf 14832804045) (lf 3260715) (lf 7822203205952626606120)))) (node (node (node (node (lf 110512261177481) (lf 8855392010868080934952) (lf 110512261177481) (lf 110512261177481)) (node (lf 67623924949035) (lf 134150485868566) (lf 67623924949035) (lf 67623924949035)) (lf 14967038111) (lf 3342661)) (node (node (lf 1794207) (lf 9372062994310682837068) (lf 1794207) (lf 1794207)) (node (lf 1613893) (lf 129754318340146) (lf 1613893) (lf 1613893)) (lf 139104396091565) (lf 3424633)) (node (node (lf 8560118009301034123400) (lf 1157562559563251828) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5436465169) (lf 2039929) (lf 9298086833846011674640)) (node (node (lf 64325255864371) (lf 11006148622) (lf 64325255864371) (lf 64325255864371)) (lf 1108007568621101206) (lf 2105585) (lf 7822338307344378200092))) (node (node (node (lf 43433863553039) (lf 9372026947921477763116) (lf 43433863553039) (lf 43433863553039)) (node (lf 16980091067) (lf 882796790993469478) (lf 16980091067) (lf 16980091067)) (lf 2105565) (lf 3293523)) (node (node (lf 270361) (lf 141303082745868) (lf 270361) (lf 270361)) (node (lf 12101532535098593320968) (lf 8560235113882099269700) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 13503584176538449985582) (lf 3383707)) (node (node (lf 130304812884133) (lf 9127149576) (lf 130304812884133) (lf 130304812884133)) (lf 185823505580115) (lf 68727731871803) (lf 8855193843688383250456)) (node (node (lf 134702322458773) (lf 14093533198) (lf 134702322458773) (lf 134702322458773)) (lf 14564368585) (lf 3490065) (lf 6420223629252828135454))) (node (node (node (lf 117110136316053) (lf 9298122879135705120814) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819325111) (lf 135251071254566) (lf 12819325111) (lf 12819325111)) (lf 66528037642281) (lf 3162467)) (node (node (lf 12081004709) (lf 11140382753) (lf 12081004709) (lf 12081004709)) (node (lf 1486246157188956235) (lf 134155988795496) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 9445818464107209818288) (lf 7379400270195359711248)) (node (node (lf 1071961176731410598) (lf 114700) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 119311307530389) (lf 114852675792889672658288700) (lf 9298239960631389061144)) (node (node (lf 135802505322675) (lf 90169885884436) (lf 135802505322675) (lf 135802505322675)) (lf 14967070931) (lf 3309861) (lf 7896134291938117009438))) (node (node (node (lf 963870386419859607) (lf 9372026953419035902006) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1564861) (lf 606250) (lf 1564861) (lf 1564861)) (lf 8255299691) (lf 3375473)) (node (node (lf 57728185999369) (lf 1157562556342026308) (lf 57728185999369) (lf 57728185999369)) (lf 129757137731789) (lf 136355885252788) (lf 7600842263873569800208)) (node (node (lf 11879653521) (lf 11945787404) (lf 11879653521) (lf 11879653521)) (lf 9003002017000365523092) (lf 115457138711701987074490430) (lf 9371720694350722990108)) (node (node (lf 3825541145) (lf 130851816718356) (lf 3825541145) (lf 3825541145)) (lf 14832738461) (lf 3277107) (lf 7822239234749645635624))))) (node (node (node (node (node (lf 319497) (lf 7600959370658021179432) (lf 319497) (lf 319497)) (node (lf 12416639129) (lf 8781695095570539806740) (lf 12416639129) (lf 12416639129)) (lf 8523604059) (lf 3522871)) (node (node (lf 84122774184073) (lf 8855365006862502707272) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548473) (lf 16375513130) (lf 1548473) (lf 1548473)) (lf 7181262891) (lf 3506545)) (node (node (lf 92919941079177) (lf 17248977012) (lf 92919941079177) (lf 92919941079177)) (lf 61029271330891) (lf 1684415537923154006) (lf 9371765723749927010320)) (node (node (lf 32439284441139) (lf 15838576652) (lf 32439284441139) (lf 32439284441139)) (lf 65426781003799) (lf 140204578693311) (lf 9297942725255005323292))) (node (node (node (lf 109962438312073) (lf 9371909852132142661672) (lf 109962438312073) (lf 109962438312073)) (node (lf 12819325107) (lf 7748380198661611896868) (lf 12819325107) (lf 12819325107)) (lf 729169) (lf 3162443)) (node (node (lf 10478164998020239958036) (lf 9298239993616737894484) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 117111747322053) (lf 1125997771565383730) (lf 117111747322053) (lf 117111747322053)) (lf 131957301805228) (lf 3219847)) (node (node (lf 1342130966965354539) (lf 9126920200) (lf 1342130966965354539) (lf 1342130966965354539)) (lf 14027448521) (lf 136905775554777) (lf 5829873772398985314328)) (node (node (lf 93091568025198314593337380) (lf 1107976775717404686) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 5973401625) (lf 3416479) (lf 9298086840443081441308))) (node (node (node (lf 82209907429036952849072136) (lf 7600959373956556062766) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16980091037) (lf 97867675353126) (lf 16980091037) (lf 16980091037)) (lf 9445732885817342951584) (lf 3359067)) (node (node (lf 1319057) (lf 2105358) (lf 1319057) (lf 1319057)) (node (lf 119310502109321) (lf 15972810826) (lf 119310502109321) (lf 119310502109321)) (lf 62129856946281) (lf 3539327)) (node (node (lf 26941189349391) (lf 115457848393736) (lf 26941189349391) (lf 26941189349391)) (lf 14631485651) (lf 140204713140443) (lf 8855256894083166552088)) (node (node (lf 9002857884217955877012) (lf 16509747214) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 16711884953) (lf 3490073) (lf 7895963155152276619294))) (node (node (node (lf 116560313417877) (lf 9371864822732938641460) (lf 116560313417877) (lf 116560313417877)) (node (lf 12819292319) (lf 9002956955159259398182) (lf 12819292319) (lf 12819292319)) (lf 1621361843598065704) (lf 3342691)) (node (node (lf 3691372583) (lf 1157559255793827878) (lf 3691372583) (lf 3691372583)) (node (lf 42336231399437) (lf 135255768875116) (lf 42336231399437) (lf 42336231399437)) (lf 68727597867061) (lf 6198817656675055681552)) (node (node (lf 7583703085) (lf 9932275724) (lf 7583703085) (lf 7583703085)) (lf 134704470319253) (lf 139105067180253) (lf 8855148809891132719132)) (node (node (lf 135802505322647) (lf 9002758786880050085908) (lf 135802505322647) (lf 135802505322647)) (lf 8389369941) (lf 3408169) (lf 8855401012569777553438)))) (node (node (node (node (lf 1122313) (lf 9371864816135868874792) (lf 1122313) (lf 1122313)) (node (lf 16711622837) (lf 97866601611286) (lf 16711622837) (lf 16711622837)) (lf 8523604047) (lf 3408193)) (node (node (lf 6789122479188201341064) (lf 8855401035659521736776) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1515697) (lf 1098993765584617514) (lf 1515697) (lf 1515697)) (lf 62129722466349) (lf 3309941)) (node (node (lf 128104984289445) (lf 1157554862176436328) (lf 128104984289445) (lf 128104984289445)) (lf 15973613775) (lf 17114800375) (lf 8855337954478412857360)) (node (node (lf 102816619602099) (lf 16778215436) (lf 102816619602099) (lf 102816619602099)) (lf 135804653068499) (lf 1056895) (lf 9297978754052024352796))) (node (node (node (lf 42334217707533) (lf 7600842279266732589100) (lf 42334217707533) (lf 42334217707533)) (node (lf 4094124085) (lf 11006459940) (lf 4094124085) (lf 4094124085)) (lf 1827037) (lf 3293515)) (node (node (lf 10551960982613844549654) (lf 1157506477221642248) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 1646665) (lf 127556503011396) (lf 1646665) (lf 1646665)) (lf 69826572574799) (lf 3391869)) (node (node (lf 59926672416811) (lf 81372987424776) (lf 59926672416811) (lf 59926672416811)) (lf 16174948553) (lf 9445854497302812360888) (lf 8855139800492854706200)) (node (node (lf 99517816152213) (lf 137447141097486) (lf 99517816152213) (lf 99517816152213)) (lf 8120901705) (lf 3547567) (lf 9371900838335818137628))) (node (node (node (lf 936845490254913672) (lf 7822347324439237607470) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 8523341883) (lf 9002893904764476096550) (lf 8523341883) (lf 8523341883)) (lf 1908903) (lf 3375457)) (node (node (lf 160532187643941) (lf 10805755926) (lf 160532187643941) (lf 160532187643941)) (node (lf 1044949476249731208) (lf 127557442535506) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 132507192107185) (lf 7379382255796850196496)) (node (node (lf 61027123585067) (lf 134149546344456) (lf 61027123585067) (lf 61027123585067)) (lf 64327135158341) (lf 1144052860663316666) (lf 8855337958876459368472)) (node (node (lf 30239992635415) (lf 134148203823118) (lf 30239992635415) (lf 30239992635415)) (lf 52232909905995) (lf 3490077) (lf 9297942726354516951070))) (node (node (node (lf 47832447000599) (lf 9371864823832450269238) (lf 47832447000599) (lf 47832447000599)) (node (lf 516129) (lf 97861501337642) (lf 516129) (lf 516129)) (lf 15638012073) (lf 3178861)) (node (node (lf 100067236446375) (lf 11946696754) (lf 100067236446375) (lf 100067236446375)) (node (lf 51132458639373) (lf 137454926381166) (lf 51132458639373) (lf 51132458639373)) (lf 1675407239156768820) (lf 7600815242275805528080)) (node (node (lf 11879702701) (lf 882796790993436684) (lf 11879702701) (lf 11879702701)) (lf 134705007206597) (lf 9445872513899808129212) (lf 7379454319987958022172)) (node (node (lf 9076653869361651826838) (lf 1098959680723828756) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 14832853205) (lf 3162411) (lf 9372080983420424912926)))) (node (node (node (node (lf 40134926016521) (lf 9298086847040151207976) (lf 40134926016521) (lf 40134926016521)) (node (lf 1531963) (lf 127553416003606) (lf 1531963) (lf 1531963)) (lf 14967070927) (lf 3547567)) (node (node (lf 1794205) (lf 9298086866831360507980) (lf 1794205) (lf 1794205)) (node (lf 2105521) (lf 11945984050) (lf 2105521) (lf 2105521)) (lf 13429734148749316948012) (lf 3277175)) (node (node (lf 8560118009301034123428) (lf 1157562559026380908) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5436465229) (lf 17114783927) (lf 7822347307946563190800)) (node (node (lf 12483739827) (lf 81368826675214) (lf 12483739827) (lf 12483739827)) (lf 1108007568621101266) (lf 2105599) (lf 7896107269240841109532))) (node (node (node (lf 1207006484530167821) (lf 9371864818334892130348) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 8389107741) (lf 134151425392676) (lf 8389107741) (lf 8389107741)) (lf 1826977) (lf 3162451)) (node (node (lf 999903581619609750) (lf 1157559253780561928) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 57730333745161) (lf 135253084520516) (lf 57730333745161) (lf 57730333745161)) (lf 13503584177088541573198) (lf 3506557)) (node (node (lf 59926403964941) (lf 90169080578056) (lf 59926403964941) (lf 59926403964941)) (lf 1728595) (lf 2056315) (lf 9297870665461944008728)) (node (node (lf 134702591025317) (lf 13153894414) (lf 134702591025317) (lf 134702591025317)) (lf 14564384969) (lf 3326221) (lf 9298239962830412316700))) (node (node (node (lf 1243039680132481045) (lf 8855392014166615818286) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 4228243487) (lf 129753513033766) (lf 4228243487) (lf 4228243487)) (lf 135255904026790) (lf 3490145)) (node (node (lf 98967590600869) (lf 1157554857613033508) (lf 98967590600869) (lf 98967590600869)) (node (lf 50033081294923) (lf 137453047332946) (lf 50033081294923) (lf 50033081294923)) (lf 132506789224625) (lf 8855121781696298680336)) (node (node (lf 104465417232550) (lf 91262015356940) (lf 104465417232550) (lf 104465417232550)) (lf 102762974726248130400632852) (lf 68727732084845) (lf 8855401009271242670104)) (node (node (lf 101717107957927) (lf 1126015363751493646) (lf 101717107957927) (lf 101717107957927)) (lf 138003542139091) (lf 3522847) (lf 7600959365160463040542))) (node (node (node (lf 100066162573463) (lf 9371900852629469298742) (lf 100066162573463) (lf 100066162573463)) (node (lf 401441) (lf 945863679390810154) (lf 401441) (lf 401441)) (lf 8255283307) (lf 3244399)) (node (node (lf 57727649128485) (lf 1157552660737228868) (lf 57727649128485) (lf 57727649128485)) (node (lf 1062970472298815684) (lf 8781695129655400267858) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 139104664330421) (lf 7822194185559232315408)) (node (node (lf 11879686313) (lf 115454224187404) (lf 11879686313) (lf 11879686313)) (lf 8117540287063797563540) (lf 69826975227967) (lf 9297915703657241051164)) (node (node (lf 8120639543) (lf 115458653700116) (lf 8120639543) (lf 8120639543)) (lf 16980353237) (lf 3309867) (lf 9297942731852075089960)))) (node (node (node (node (lf 110512261243017) (lf 9298113868637915480104) (lf 110512261243017) (lf 110512261243017)) (node (lf 11585104751533025091634) (lf 135249997512726) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 17114587343) (lf 3408201)) (node (node (lf 14698373279) (lf 9372081008709192351820) (lf 14698373279) (lf 14698373279)) (node (lf 1459212463857270853) (lf 130853829984306) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 132507057627309) (lf 3449251)) (node (node (lf 8560118009301034107016) (lf 74767730311176) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 7583965257) (lf 66528440393833) (lf 7896161305839299887120)) (node (node (lf 29140480991253) (lf 1071946878649925646) (lf 29140480991253) (lf 29140480991253)) (lf 1108007568553951382) (lf 3187075) (lf 9371864809538799108124))) (node (node (node (lf 5301985295) (lf 9372080991117006307372) (lf 5301985295) (lf 5301985295)) (node (lf 12685058221) (lf 11140415526) (lf 12685058221) (lf 12685058221)) (lf 1777873) (lf 3342675)) (node (node (lf 270353) (lf 141303216979980) (lf 270353) (lf 270353)) (node (lf 99135754527527676485861384) (lf 9224317900536851087428) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 17114734831) (lf 3408255)) (node (node (lf 103365905588388) (lf 7231925392399170682888) (lf 103365905588388) (lf 103365905588388)) (lf 185823505596499) (lf 69827243499579) (lf 9297915701458217795608)) (node (node (lf 6936804533563976614036) (lf 15570108430) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 16711885013) (lf 3326229) (lf 6715371534432717832222))) (node (node (node (lf 117110136348821) (lf 9298239972726016966702) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819325103) (lf 137450094542886) (lf 12819325103) (lf 12819325103)) (lf 62129453998121) (lf 3195235)) (node (node (lf 1368103) (lf 11141390374) (lf 1368103) (lf 1368103)) (node (lf 1486246157188972619) (lf 135255500439656) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 9445818464106941382832) (lf 7822122127965194256400)) (node (node (lf 130854635823270) (lf 4966170636) (lf 130854635823270) (lf 130854635823270)) (lf 121510330785989) (lf 114852675792889672121417788) (lf 9372080980121890029592)) (node (node (lf 100617327796375) (lf 7231871355800711905300) (lf 100617327796375) (lf 100617327796375)) (lf 16846151899) (lf 3326245) (lf 9150512888952648220702))) (node (node (node (lf 117659959279767) (lf 9372062982216054931510) (lf 117659959279767) (lf 117659959279767)) (node (lf 1564857) (lf 14093533226) (lf 1564857) (lf 1564857)) (lf 7449960523) (lf 3408241)) (node (node (lf 89464347826477860678582280) (lf 14093533217) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 129757137707204) (lf 138554908508340) (lf 8855220860888101011472)) (node (node (lf 16174686377) (lf 13153894412) (lf 16174686377) (lf 16174686377)) (lf 9003002018649834291348) (lf 140204578889951) (lf 7600842270470639566876)) (node (node (lf 8120639529) (lf 134150351650836) (lf 8120639529) (lf 8120639529)) (lf 16980353181) (lf 3309875) (lf 7896026211044618059816))))) (node (node (node (node (node (lf 188431) (lf 7896107275837910876200) (lf 188431) (lf 188431)) (node (lf 16711622839) (lf 9003083046053221351444) (lf 16711622839) (lf 16711622839)) (lf 6376054863) (lf 3391803)) (node (node (lf 119307280507017) (lf 9298086864632337252424) (lf 119307280507017) (lf 119307280507017)) (node (lf 1548465) (lf 16509747242) (lf 1548465) (lf 1548465)) (lf 1941613) (lf 3539313)) (node (node (lf 128104447402149) (lf 141302814277706) (lf 128104447402149) (lf 128104447402149)) (lf 61028197556239) (lf 1684415537923153974) (lf 7600959357463881646096)) (node (node (lf 168228903354419) (lf 15972810764) (lf 168228903354419) (lf 168228903354419)) (lf 12618104422856315822102) (lf 9445881521099733975230) (lf 7822239228152575868956))) (node (node (node (lf 900812294652559497) (lf 9298239969427482083368) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 138001528610995) (lf 11006197796) (lf 138001528610995) (lf 138001528610995)) (lf 1056849) (lf 3195211)) (node (node (lf 12684861589) (lf 9298239994716249522262) (lf 12684861589) (lf 12684861589)) (node (lf 13691846853) (lf 9003083062545895768114) (lf 13691846853) (lf 13691846853)) (lf 138554371571884) (lf 3244411)) (node (node (lf 1342130966965370923) (lf 1098953083653832712) (lf 1342130966965370923) (lf 1342130966965370923)) (lf 14027432137) (lf 136905775554745) (lf 6715317487938654404632)) (node (node (lf 93091568025198314593222676) (lf 344078) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 5973385289) (lf 3449251) (lf 7896161312436369653788))) (node (node (node (lf 96767761850504) (lf 8855337970971087274030) (lf 96767761850504) (lf 96767761850504)) (node (lf 1564735) (lf 107763280150566) (lf 1564735) (lf 1564735)) (lf 2900074) (lf 3391835)) (node (node (lf 1351717) (lf 9932382228) (lf 1351717) (lf 1351717)) (node (lf 128106595131529) (lf 16375513162) (lf 128106595131529) (lf 128106595131529)) (lf 111225898279995991998988336) (lf 5756068777307456864272)) (node (node (lf 61026184060971) (lf 127552476479496) (lf 61026184060971) (lf 61026184060971)) (lf 1744981) (lf 140204578660539) (lf 9297978751853001097240)) (node (node (lf 9002857885867424645268) (lf 16778215438) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 9150562459341049888920) (lf 3522841) (lf 8855193846986918133790))) (node (node (node (lf 1237015) (lf 9150539922645040398388) (lf 1237015) (lf 1237015)) (node (lf 17114325175) (lf 9003083055948826001446) (lf 17114325175) (lf 17114325175)) (lf 16712081641) (lf 3178857)) (node (node (lf 1324087980348211239) (lf 2105386) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 59929625469003) (lf 137454792163436) (lf 59929625469003) (lf 59929625469003)) (lf 66528305913909) (lf 7379409277394614468624)) (node (node (lf 3288670225) (lf 82466190835724) (lf 3288670225) (lf 3288670225)) (lf 134704738771141) (lf 139105067180221) (lf 9297870667660967264284)) (node (node (lf 135801968320663) (lf 882786895388819476) (lf 135801968320663) (lf 135801968320663)) (lf 6241820701) (lf 3424553) (lf 9298122870339612098590)))) (node (node (node (node (lf 4899086345) (lf 7822347321140702724136) (lf 4899086345) (lf 4899086345)) (node (lf 12416524441) (lf 107762206408726) (lf 12416524441) (lf 12416524441)) (lf 6375989279) (lf 3440961)) (node (node (lf 7969822190145161576596) (lf 9298122893429356281928) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1515681) (lf 1126015363751493674) (lf 1515681) (lf 1515681)) (lf 68726792233005) (lf 3342709)) (node (node (lf 101716168319113) (lf 1157559260223012968) (lf 101716168319113) (lf 101716168319113)) (lf 130856783577295) (lf 16712130775) (lf 9298059812248247402512)) (node (node (lf 102266796671155) (lf 1126015363751493644) (lf 102266796671155) (lf 102266796671155)) (lf 122609976631447) (lf 1056893) (lf 9371765730346996776988))) (node (node (node (lf 42334217805837) (lf 8855220876281263800364) (lf 42334217805837) (lf 42334217805837)) (node (lf 8389107771) (lf 127554355527716) (lf 8389107771) (lf 8389107771)) (lf 1827033) (lf 3342667)) (node (node (lf 86441664369572614550765582) (lf 10805641224) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 44535120437257) (lf 129755526299716) (lf 44535120437257) (lf 44535120437257)) (lf 69826572574767) (lf 3416479)) (node (node (lf 24741897609229) (lf 666607516607741960) (lf 24741897609229) (lf 24741897609229)) (lf 14027399313) (lf 9445854497302812229816) (lf 6198817661073102192664)) (node (node (lf 134702322573477) (lf 11945787406) (lf 134702322573477) (lf 134702322573477)) (lf 5973286937) (lf 3178765) (lf 8855401011470265925660))) (node (node (node (lf 1220629) (lf 8043708253324154880046) (lf 1220629) (lf 1220629)) (node (lf 4228309039) (lf 11140677670) (lf 4228309039) (lf 4228309039)) (lf 2023663) (lf 3408225)) (node (node (lf 160532187676709) (lf 11006148641) (lf 160532187676709) (lf 160532187676709)) (node (lf 1044953874296242312) (lf 129756465823826) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 132507191877809) (lf 7600743184681767469072)) (node (node (lf 61026049810447) (lf 135249057988616) (lf 61026049810447) (lf 61026049810447)) (lf 46734814781461) (lf 138555311210682) (lf 9298059816646293913624)) (node (node (lf 65424633258023) (lf 135247849668622) (lf 65424633258023) (lf 65424633258023)) (lf 67626072694859) (lf 3359007) (lf 7379517371482252951582))) (node (node (node (lf 47832447049751) (lf 9298086854736732602422) (lf 47832447049751) (lf 47832447049751)) (node (lf 1056829) (lf 1125997771565187114) (lf 1056829) (lf 1056829)) (lf 136904835670185) (lf 3244397)) (node (node (lf 1384489) (lf 13153894433) (lf 1384489) (lf 1384489)) (node (lf 59928551661581) (lf 137455329034356) (lf 59928551661581) (lf 59928551661581)) (lf 1675405039931916340) (lf 7895963147455695224848)) (node (node (lf 11879702697) (lf 11140382732) (lf 11879702697) (lf 11879702697)) (lf 121510330671253) (lf 9445872510601273245884) (lf 7600815248872875294748)) (node (node (lf 3825655861) (lf 97866467393556) (lf 3825655861) (lf 3825655861)) (lf 14832853197) (lf 3195179) (lf 6715398561528040243240)))) (node (node (node (node (lf 40134926082057) (lf 9371873823335123632168) (lf 40134926082057) (lf 40134926082057)) (node (lf 33539064487979) (lf 129752439291926) (lf 33539064487979) (lf 33539064487979)) (lf 17114587355) (lf 3178821)) (node (node (lf 14698373277) (lf 9371900864724097204300) (lf 14698373277) (lf 14698373277)) (node (lf 2105505) (lf 115460666966066) (lf 2105505) (lf 2105505)) (lf 13429788191944845393964) (lf 3309943)) (node (node (lf 8560081976655523119240) (lf 1157559260625666158) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5436465225) (lf 140204310192311) (lf 7896134284241535614992)) (node (node (lf 1482805) (lf 1071938082556772366) (lf 1482805) (lf 1482805)) (lf 999917878962176150) (lf 2105597) (lf 8855337961075482624028))) (node (node (node (lf 25840603766799) (lf 8855364991469339918380) (lf 25840603766799) (lf 25840603766799)) (node (lf 12685107381) (lf 135250937036836) (lf 12685107381) (lf 12685107381)) (lf 1810649) (lf 3227987)) (node (node (lf 270367) (lf 270348) (lf 270367) (lf 270367)) (node (lf 12101532535098593321028) (lf 137452107808836) (lf 12101532535098593321028) (lf 12101532535098593321028)) (lf 13503584177088541573166) (lf 3539325)) (node (node (lf 59926403915789) (lf 91268592222216) (lf 59926403915789) (lf 59926403915789)) (lf 50033618231379) (lf 69827377979483) (lf 6715371531134182948888)) (node (node (lf 103915996881045) (lf 1044942872669356046) (lf 103915996881045) (lf 103915996881045)) (lf 16711885015) (lf 3440913) (lf 9372026939125384740892))) (node (node (node (lf 99516339658901) (lf 9298113871936450363438) (lf 99516339658901) (lf 99516339658901)) (node (lf 8523341871) (lf 130853024677926) (lf 8523341871) (lf 8523341871)) (lf 1908841) (lf 3514795)) (node (node (lf 11544101029) (lf 882796790993436705) (lf 11544101029) (lf 11544101029)) (node (lf 58829979623499) (lf 129757942218856) (lf 58829979623499) (lf 58829979623499)) (lf 9445818464107210014928) (lf 9297843639466133225488)) (node (node (lf 130853696299174) (lf 97859890429964) (lf 130853696299174) (lf 130853696299174)) (lf 102762974726248130400518164) (lf 68727731888189) (lf 9298122867041077215256)) (node (node (lf 105015642841255) (lf 1126030756914511886) (lf 105015642841255) (lf 105015642841255)) (lf 16846135515) (lf 3178789) (lf 7896107270340352737310))) (node (node (node (lf 117658348617879) (lf 9371927874227233570870) (lf 117658348617879) (lf 117658348617879)) (node (lf 1056817) (lf 1098986069003108394) (lf 1056817) (lf 1056817)) (lf 7315742795) (lf 3260783)) (node (node (lf 57728185999397) (lf 1157555959272161348) (lf 57728185999397) (lf 57728185999397)) (node (lf 120960239378628) (lf 9224471030620763357266) (lf 120960239378628) (lf 120960239378628)) (lf 138555110105300) (lf 9371720687753653223440)) (node (node (lf 11879686289) (lf 134148203560972) (lf 11879686289) (lf 11879686289)) (lf 9003002018649834406036) (lf 115457138711704186634616894) (lf 9371702679952213475356)) (node (node (lf 3825639465) (lf 127553281785876) (lf 3825639465) (lf 3825639465)) (lf 14832803997) (lf 3326251) (lf 9371729708147047514152)))) (node (node (node (node (lf 92369178460297) (lf 9371900844932887904296) (lf 92369178460297) (lf 92369178460297)) (node (lf 12685107379) (lf 137449020801046) (lf 12685107379) (lf 12685107379)) (lf 17114587295) (lf 3424585)) (node (node (lf 1794235) (lf 8855392031758801862734) (lf 1794235) (lf 1794235)) (node (lf 178125984563269) (lf 134152364916786) (lf 178125984563269) (lf 178125984563269)) (lf 139104127393965) (lf 3473785)) (node (node (lf 32438747504683) (lf 801715503818178568) (lf 32438747504683) (lf 32438747504683)) (lf 5436416017) (lf 66528440295481) (lf 8855391997673941401616)) (node (node (lf 64324987412517) (lf 882796790993436686) (lf 64324987412517) (lf 64324987412517)) (lf 5973401685) (lf 3252619) (lf 7822347314543632957468))) (node (node (node (lf 43433863667727) (lf 7600869301964008489006) (lf 43433863667727) (lf 43433863667727)) (node (lf 12685058205) (lf 945847186716180518) (lf 12685058205) (lf 12685058205)) (lf 2105561) (lf 3375445)) (node (node (lf 1319071) (lf 141304022384652) (lf 1319071) (lf 1319071)) (node (lf 128107132035269) (lf 14093533258) (lf 128107132035269) (lf 128107132035269)) (lf 17114718415) (lf 3441023)) (node (node (lf 129754989985965) (lf 97865662087176) (lf 129754989985965) (lf 129754989985965)) (lf 120410953392339) (lf 67627146502203) (lf 7600842268271616311320)) (node (node (lf 9002857885867424759972) (lf 15838576654) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 14564368537) (lf 3408153) (lf 7379454321087469649950))) (node (node (node (lf 98966516727957) (lf 9372026949020989390894) (lf 98966516727957) (lf 98966516727957)) (node (lf 12819325087) (lf 1107976775717699622) (lf 12819325087) (lf 12819325087)) (lf 1621361844068098120) (lf 3228003)) (node (node (lf 30239724216359) (lf 11141128230) (lf 30239724216359) (lf 30239724216359)) (node (lf 1679437) (lf 137454523727976) (lf 1679437) (lf 1679437)) (lf 9445818463007429755056) (lf 8855139796094808195088)) (node (node (lf 1450033) (lf 127550328258572) (lf 1450033) (lf 1450033)) (lf 121510330785941) (lf 114852675792886373586534460) (lf 6715326497336932417564)) (node (node (lf 135801968418983) (lf 91269397528596) (lf 135801968418983) (lf 135801968418983)) (lf 16846119123) (lf 3211559) (lf 9298086841542593069086))) (node (node (node (lf 84628054252200188107210772) (lf 9372080996614564446262) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1564849) (lf 15570108458) (lf 1564849) (lf 1564849)) (lf 7449960491) (lf 3441009)) (node (node (lf 89464347826477860678565896) (lf 14093918290) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1062970472298815684) (lf 1135043461982617780) (lf 9297942718657935556624)) (node (node (lf 16174686353) (lf 606220) (lf 16174686353) (lf 16174686353)) (lf 1761367) (lf 140204578889919) (lf 7822203199355556839452)) (node (node (lf 8120639513) (lf 135249863294996) (lf 8120639513) (lf 8120639513)) (lf 1826911) (lf 3326259) (lf 8855256902879259574312))))))
set_option maxRecDepth 524288 in
private def p19505 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x165c43f84e30b16148434f85a90bd2166c43d82cb091221b4245883100b2110c21d829505160adc17f8141058e031c48780ff09fe034440142cb80b2240215bc16902d6200c00d8704819301642ca859b10f6165c43f82a510da122445982c7121901662ca859910fa166c2cb843f08761284064805907520eb41d8887510d61d24152837306ea016c27c40598192166c2cb84a115f216542cc887d10fe10fc21d8355009e016427084e309ca21d4431837300b6017414d82a50e921e3c43580bb07d608d415b85a50b96029215bc5950b3621ec18e861d056d016657c84870b2a166443e859b10f6165c43f858b08860a5c14a80590f1e0fac11a82cb0abe09c40fe81ff0d5a200c3a485a50cfa132c18e832110d61c1400e804c80b30d54027859b15f2121c2ca859910fa21ec2c585c30a421a6434d86a10b4a169c2d586ad0cfe171402c87490176020c00688b10e0a186e0b58321099501662cb859510fe162c02c805710ea218c1f282310abd170e0ff81f90e92015c43143558192165421d829705160d545be8af9090e16542cc887d0b3621ec2cb887f0b1610fc14b829107d608d42af82cb0d5a09c40fe81ff0b4a200c3a4867d0122132c00e831d10d50d562ca859910fa165c43f843f08761384271837710e90b2e11a83eb0a42157c34c829d8d5e1ab2064c0c9018e23aa064c2cb053a013c2ca859b10f6032440181690b3221f40fe8af9090e162c21f82970522186c29084250762132c3a4867f0122169c00685e701fd0b2e14e804f0192166c2cb84a30252128457c85950b3221f443f843f08760a4414584e109c6139443a886306fa0704152819508e208544748907090a2c7214ec5950b3221f4064880303fa0cd42cb8af910fe162c21f829705220d5443a829d0c360b2c29084e510c6170c45688b10e0a00443a4805b012122c62218297052a0132456c8ad11620d8c59b45c38b2a166c43d81690b3221f40fe8af9090e162c00680ff0bce17a42d385a90cfe170c2658429063a0c84041886b0e0a00643a442cb8b16165c2ca887f0b3221f457c83350192200c0fe8355053a21d42cd887b02d212842438443087e10941d684cb10d619fc15285a70bce03fc00682ca8c3716542cd887b02d2166443e81fd15f2121c2c58443052e0a5434d869f0b4e16a433f85e9099603fc190800d009a1c121aac4e307520f94290835516ce1a6214ec0c90b36165c25082df094604a457c85950b3221f443f8875053a23241b28363121e23d427285a18b420a8a14ec59510ea166443e82df0b2e21fc2cd844908e20ab4152829d032e139427c891716e2246c23d88f8853b0a7447b8b7111f611ec30cc447168a196a14ec29d0b43186c2ee80ce8193166c2cb84a105be128c094859901de2d7427b84f9068e0d840cb80d111a603242ed85a10c320a8c4794b7b8c9618625aec59516ba16542cc887d0b2e2dec43f4b5d96ba218a5bdc4e512092d762cd859716ba128a57cc5950b3621ec2cc887d08b221ac2cb8b7b09422be415285970b2a21fc2cc887d10ea138c4824af98b2a166c43d859910fa1164435845715f1171e2d685c696fb02ac3c74b7b8b2a166c43d859910fa11644358457088610fc164859b0b2e12842ca887b0b3221f422c886b054a13da47cc8f916f30a7c30bc4470c2e2dde351865a91d7165c2cd8295051604f425148d591d622ec09788d496eb08ac0ca4b718b2e16541ef85488be3048c2f8859f0cbe2dc25b9c1a3019d2dc6242844696df04a4422441d8b36165c25044018b2a107422243a38b220e8c200842a96db10ac2bb86b90c991cc601d80390e612dae0b6813e96d30eec1bb44df8b360cb426f4b018b36137a39fc3ed07de0aaa399c733006e1cfa306c60d04f121162238b0102451f5626284b8864b0c9418547cb8faa00ec01c87ca8fab1f5401b88448c17182c13c47ef8b5a196212bc80304ae1fba5b3c6af0c8119562d586550855182e30586b98d761ae25b2c6af0c012d8e1e08530831f089c0eb818e96c3089c5afc1d703292d760ba823d01a204f2046c0c301192d6e0d98b59820603625abc6790be52c6658c812496ab18a431b457b8b1a10242bd4b538b1a15ea308c593099209e434086830c212d462c7859309251a9e34986a68c8b10ac32286bb0c992d3e33d86318d7618c22f6c5ed0cdb1a8c33648618b3a19b4248485f8376036a425c65d088d17de2cd85970b2a218442f84891095168e2d185f6969b121416e8b19024d18a634986289697067c0674b49869a2cfa2eec5a30bb92d1e23f8b0a968b16742eb80ce96870d3419d863585462c3c31a4b418c9618ea59ecb3d088d2cfe223833b167b198431cc6790c712cee0e78b21888e2c840c54b399636128259bc59b0b32110c21f82cb08e12cd60e7818a966719842234b31819e17e4597c6a30bad2cae5958b2d9642111a595c19f03112ca635185ae964f11dc58a4b2595fe18a2591c44703122c863308b1f8cf217ea58ecb0302492c6e16f8b14960f2c1c16e4b1196220a7a58cc5f5162f192c3164b1585b62c1e583862896270b6c1518b118c4a2c3e3518616961b17c40924b0b888e2c040934b098d2617c2583c59f160b197c2234b03888e2c062f88aff8d26197a2efc6a50bbd2bf623f812695f70c740b4845d09912be6221843f0591) (ReplayFast.packedGroup 6 0x16ee2cb85950a96027c2a440198032166c2cb8893095a20cc24588948b73110c219830b0b36165414a8283098211440aa45b78172014c0fd80828b5f164c0b4845d099516b60bb804a8b57105c2c442cf88320e52044c08900c50b36166843d059d16a619383ef088913262c984c88b4f0cbc02545a582c6131a060c4f507ea15aa055c0c10155167e0bb813e8b3b0a640d4813c8abb08d42ae458b883e09ac22585888a4310b421882fa852310ac14880ae89cb127c15544e3833e068c4f741fd86ca0d0a03fc42b03fa01fa02cc44308760a54145813f05f60162254c68508b7195c2dd445986e20aa20d3c3eb046a069a21fc6b50cae173220ec5ad0ba901662cd8597003212a402c8595052a0a2c45d813f083a1b8c01786f6883b00ac016877a814b02e405243a984f2020430783558d3a170217fc5c10d3a16da169c5ad0c090ade0b184ca8523056c32641fd8b821a7432841f98b5216e20d3c55f0d6a16ac2e680a4834b19ec0adc6bb0b9d054e312859d0b5e00d20a0c6a50d21047608280d881a3021403c40598b36165c2ca80591156123441e40598b361654244848f1075014616382a68033006420e85950b2e22742cd8899052a0a2c0a088350916235200dc447042a197c2cf8b0c8033031c2cc85951136165c44e859b1132110c21f843b052e0a2c00c845708b2116c440880d00361c4c02c80bd023a0344432823102a602ac3ce82d103f2003400e87510762014404181a716ca16fa0a9c5990b2a226c0fc8597113a08c42cd889908b6203422c8881009e069c30085a50b7e054c006801d0ea20ec4041415388ae0ada08ec0590b2a166444d859b1132006422c888108b6203400d8713083a165c44e843b052e0a2c41a848b1176244c014879d10be02aa02cc5950b32226c2cd889900321164440845b101a006c389841d0b2e227421d8297051613942718865112e034441a811d0f3a0174055401b88860a5c14a801b0099006620e85990b2a226c2cb889d0b36226421d829705160164432801902a603440d288350f3a122c055891300ba138c44b4153883a0a54145813f01ad0066169844d0b2a016443280c70b32226c2cd843b052e0a2c27081bb01561e740d2880d08e211240fe85950b2e2274145843b052e02ac3ce823507d602e421f829100321c4c0a9800d002202443a841538b36165444c832102d2165c44e858b052a0a0c07f85e50bce16942d386ad0b6e183c33f855f008a09e4264815302b617da00cc59b0b2a22640b485991136162c2218297052a0134006801901fe1d442f483b10b521a7c29041a58b2a016443282d3083a165c44e859b1132110c14b829501a2044c41a804d023a1c4a02cc5990b2e065c27c85950b2e22742cc889b03f208c4272819705a6031c2c58059034a18042d286990a420eb4440846d01b1016616985990b2a226c2cb889d09ca060c1488283089a112c472891903d2073c02c42d38516107414a85950b3622642cb889d121a122c09f8834857b185c15142a58cb6111a119c447164a0b620b2c5a90d010476245802911750326341862080b3166c2cc85970b2a162c21f843b10fe21ec43e80c910d60c741d68459023a08cc1528749017607fc02c883102ca122c265867f0b4e170430f82d301060af414d804f06f90bd62d685ea85a716541528749019221ac006801311621c12152c2d300b3016415242d3846604742ca859b10f6166443e80c910d6116402c859710fe10fc14b8291051620c4245890d12261394431805b038e0244165c11301ad08ce2ca859b10f6166443e80c910d6116418e859710fe162c27082cb106205942458233099619f42d286ad0abe0fac1f1878f012a21da165c2cb0b32165c2cd80c909f211c402c829505160d52165c5950b3621ec2cc887d019221ac22c859710fe0164486848b10620a9614a828b027d04762ca859910fa165c43f887509c6187448240c98b2a047443680c9001a110c14b8295009a0b2c382411d81920034221843f023a0bd41528b3705a50bd62ca859b10f6166443e811d1006116c0fe80c9001a01642cb887f0b16110c21f843b052e0a4443a84e307520f9429086990b4a1904458870500221d24048804f06ae0a6c17a411d8192003402c85950b32165c221843f08760a5c14a829105160bfc2e189130b96115c169811d054a21d427f81bb0b8a232a30ec5990b2e13da2e5c05905fe11b448645c380b216542cc887d0b2e21fc221843b09c621d415282f485ff0164221843b05ea16542cb887f0b860324006859910fa162c21f843b052e0a44145829b054a21d427183a907ca0bfc22b85210d3216943208357009e1716048874900a62df217fc0c9001a0ade221843f05a1032602c85950b3221f42cd887b0b2e21fc221843f052a0a44064845708b6200c15b88b305a604742458489106221b406882a510c613fc27288b4856f16542cd887b0b3221f4064845b1006006c38282b710da0b2e2ca859b10f6165c43f848900b20a5414588bb005a04fc41842b780b2110c21d82fa819301642ca859b10f6165c43f844308760b2c244886d0b860adc06482fe8b8716542cd887b0b2e21fc245883100b2166443e8295051607f40fc880310c60d560688140856f16542cc887d10ea165c43f84e3056e13dc45a42b78b2a166443e88750752)) (q (ReplayFast.packedGroup 6 0xc1416e40fb898a03ec117812d0266032617380c8845f05342ba84b681f71314092812309261254125814707d208bc064c2e104f210ac28f80c908be118407d82b88fdf294c34189368fbb0b6425884948f3b04c45828b090246295c18689a08e0b04c4382463f8c7e1a5a3c7c005126917ae2f5850a8ef70b5419e475185c608ca2c3c5870ab60a7433e471388921c4a0ccc3c903311d2604280248e67067c0c347138956121c38981448e630ab41a382a88e271c4c5828b09054a2cbc2238b170c2a195c2e7896a8e33212c2238141168218ca389c447160a2c5c58486150cae260a382c19907920b6a37bc131019d1b8e1718ab08d031a045584691888e11445828b09162e16cc3484199824a125c10a81988d770b7c1a382aa8d23261c4e0813505d21a4409146b582521ad407780d68d6b0b7c24682a7055a118a357c2df05560a9c1a382ad09111ab628e84ee8d5318fc22342218442064a350c2230d4119fe0da8b5887fb2ab41fe844716f62c5c33f46a58342061a351c14310891a86114829887fb0ba44c141b7836e036a122c3fd048a02aa34fc4ef0d3b183c2fc469b832e034a349c4510d251a0e09886828d271a4c5194699832e062234ac347032e13ea349cb051612111c58b85b30262048c098898713820ba4348c03300760b622fbc5f701d91a2e0d886408d130b8c1a782a28d0703e4065468185c619fe151833705b519e65aa85888ceb0494339c0cf0cdf085431846698b6617d2333c2150ccb07740ca466396220b62330c1dd16e905160a28a548c87212c0a08508828b294c32181448cbf0d3419c465d810a018232dc1af0c8119662a9854c8caf04d41748647024a1624329c553042a19461e4854e8c870a943078643148a19040cb81af035a29644ef851d06a213ba321cb33163e2c1458486430c9f0624092864d832e04a406d4643842a2c1430a844716822c5c32183c90a9e154c323896e8c970b8c1514647826a0ba424b464385b60cec16f82e3068e0aac52344898a3a13ac244845e828b051451146418456064a31fcb41067118d631a83388c770ba416c4145828a2952319c22b16ea17de0e485f6828b05140988b051612049410a8a450326065c30c4631832e064a0a2c14514a918b6263859d82ca10aa0a2c14502622c141528b09165e04940c280ce828b04c40a288448b2b08f42ce458b8b2a162a0d3c0b9034d188e39887328b6f0eac2db45a58b2616922aec58f0ab90ade2c982b68aef16342bb45798b1a15e2265c5930995020e05d8082810302ec040455b8b1e156a2afc58f0abd15662c78558898f164c26346098cae188a2e9c6570ba517fe30485fe8b7b18242de45b58c1216d22d9c64b0b65188634186328c3f1a7432146038d3a180a30ec6af0c8d181e35786068c3719e434546158d2619ba2d8c6930b61184e35286688c1f1a8c34446058d46199a223c663088d10ae329842a8bf7194421545e78c9e10aa2d7c64d085502b605b80ac808b02f402240af816e02ba2d5c31d0b5d165e2ca85aa8183165c06045998b322d8a2d6c0c50b59169e06285a68b37164c30d404d818a0132024c0c50091011e06280468097031402540b5817e02d226ec59b09b9136e2cd84da89b3166c26c44d78b36135a2c4c48505b5161e2c98afa8123030c048408f8186023a2b7c5970add14ce2cc85328adb16542c445318b3214c2297c5990a5d14b62cc852c8a571664295456b8b2a161a2b4c5970ad90f2e2cb856a8747165c2b443158d3a179a0ccc5530a9d05162238b210cc2085c10c86790bf6061c0cc819f033a111c32f86930cde198c325863b0cba1a943488215026217dc18a83c9079615442b88507134205141d1427984f210ac3f786128c030dc415543a38b220f2446d82790a9e184c2a98615092e196417083a2862b111c331864b0c7618b416e803d062917de285833d0ae20f242a845eb81be032a2f4c2790c2a184a2f2c18b024e175e5ab85fa8bab00244cd43578ae2154218ac2db067a0b741ab831507060c24318863e86af0b6c19e833b05ce0b8c1c083568b9f03cc09880ca8b9b111c57f86748623294c2628a54861b05440a78a3c82bb0c44218830c82af055c13f815c8b970b8c59345c388f60a2a2dfc443019516ee3ee80370e3116e628e85088a6f19e434a44af8cf21aa2221c44716ee175a21dc6930ce910ce0978124852f2cf419e429589062c2a145c57309750a0e3528672813f19942234059890a08ca00cc295118a0a0c2dc81590032239c2cd8597088610ec45c84331216053c04f84a305f624242fb813500b1027e47380190b72242c23f88c5029e2dba02cc82f095a20b200cc8c511ce166c2cb8595052a0a0c21985b902b216ec02c809f094616fc14585cb029e006442988510a6e213a145c595095e20e204fc8e7090a166c2cb8295051604fc25082df0b7e08ca02cc8c5052a0a5c221804b0b760a0c2dc81590866239c2cd8597012a027c2e684a300b216fc25785cb0032170c0a788428b87047c29c8850895f110c21d82fb0b3620cc41b882d095e170a2dfc8c50b7216fa2e6c3c911ce12142cd8597052a0a2c59c813e8867110c21985b9061d172e45e81351221171608280d68b8722f417489108b830b4415345bf860e240a00cc8bf0b36165c221843b09460bec48a82e90031) (ReplayFast.packedGroup 6 0x14042a2812901ae036c07784df032e13042cc8a5314b2147425f848b08c1151624380cb160a18a458483010c2a11442808125042a1fbc529819914b20d842cc84fd0a8a0d0a0ccc2a50c1e212c3098b050c2a2c243578199164d16661b081b505520d0c2cc854509ed17c611e816d053105162f8814515a117c62f880ef107a05143488b0510962c242ef812701ce08540e481cf032a2a5a2f8c0cb01ae04a42f84043808607d2419c5510a960fc4419483d828a20ee2288a508be31a442f8483986122d3c26441458d2205145828b09024604d44c348318792162227ac4f50a9d1a6e0e780e689db0d34278448f82520b8c247848d155a2acc28e846109da03bc34d482f839e061a25fc51d09d9051625f81448c9b19340c344bf801212fa26fc4df02fa0a9c1948b00828b11240a2479d869a27923bdc1ab0441175e06c80d7032e04a40c385d702450516243845102891c1600289448d231a4422687050f3a295a382c4490d211a4e04280628c8b19141e846918d221a4a13cc3e304f11a4e5828b090c52185432b89808d231a4c24386910f3a0512349c48708a205140a484bf960a2c2431486150cae256a180c301097e0b6416e82df07920aac2a88549042a08ec1fa81250ade04a427a80da8c17182c2bc464b8412046a317c1af0321137e26f817d02f2035a308c001126d044608881b501b117de19585ac83eb04d40194147905e18ba065c1f5160a10ec3148b090196051c0918831029b0b6424684b8828f07d40a7899b019707d40658b050c5204c430a8b0902461f74171814f1369032e06581f5160a18a409886151612048c3ee82e905be050c09282151096184c25584870a02051c22685f707920b7425889830926154c1538837055a053407645f786860d142a7855106ba0d842b784190ef5051e0a7814b1341032e0fa8b0502622c24091814b028e14045288131160a2c240918143024a08541528b2f0c2a12ac065844d01de2b3407684c50d2620da0fac1f50c2228ca2e7c3470c9508c65bd82a283eb07d422686110262173c29a8231156204c45828b09024a0854152860f165e212c30986150c521c1416f82ab054e0d8415685f716e6033c0cb819d03262a9a2fbc36106c617dc50348378a9e152c1338596906b15442a4823b0add20ce120856e901b081c297461188a207d22e7c1f5028e161e2288ad08b0304942bac5d703110b861e482df0b110a4e2a984ea83eb2c1458486290c2a195c0fa896a85130b6c125c3c906860d1c15141f58a6a04c40fa823185c62c1422382a50c5218545bd8b2f05b6125c24a829f0546033c06583e1046213a42c341f58886051c144829303ea2c1458486290c2a092c2248ab0849704c42ba844904960b7c382424b80a20aac1b1836112622dcc4a941f5828e0a2414984570262160446b8b0510962c243148615028204940918705042a092c17083df068a15442a7837f0ae2154c282850b092607d40e48163032a184410b8a428b0304c42248581160a18a41a183c90b12122616f82aa852704c45828b0902461124531814913a50a26244828902622c1458481230292049410a82a5165e212c0a086150c521c1432b82df0526173c4db47ef901a152a149cb710aea1fbc15382ab07760d8c1b0883305820f640618293018a0a3c08a801e9067249c5b989228fdf15442b8834506fe142c389c1c9039e06544bd45eb86fe039428542898512295a2c0c36306c21c4a1ecc3d507b21112144c489148e2c1430a8b090c521c1416f8131024a08541528b2f00320a9c1558683067e0ed424385510a9e16041a1835d06c215bc14485ea8d070f7c1a245eb888a0b043f74489828e0a9459784891576173c5244489828e0a9459785eb0912173c566448982622c1458481230286049410a82a50c1e2cbc42586130c2a18a453088e111c61a0c38282df054e0aac15682c1058a0d1c2448a6506da11142c085510a961054406c5530982130c249480386c213f23c7c54f0ade1dee13d856c8e27299c5b989e28bd70a9459785ea8dc719b4152468394c21a0c49c467987ea153a2fbc34706c6122450245eb828e298c2e78af4860b19e419e42e78b6600d20a3c147160a2c2431486150cae25aa0fbcb55067505360778462828f0c142f58131088e2c5c58286151612048c3ee8125028e05345a882b9054a2cbc06580cf01de07dc11682e7088e2d040988b051612048c09282150286212c0a085f685cf0b8417382e9070222dc13c46938aa6124a231c4c508c51a0616382a88bd71a4c182c5eb060a1c4c4198a328bd71dec18282e314550c1618281311096111c58282a502822c5c5848615165e048c09282150dc60b6c24b83c90aa615342b885eb060a111c58b8b0502622c24091814b16f61dec38986808dc704c41828b051612048c0a5877b0e261b8a3bdc713060a200c406878f0ef620ca3c7c78f1067111c58b82d910630c1c4cd4659898a212c2238b0505062c5c5848615096e0b6c09384910ae20f2410a86588f1f2344467838307020a6c16f8831145e01443c7483190962c1430982831612185407d482f8b46048a416c5530ae215323bdc14b160a2c2409184471682212c141848d0ef612e2406ca33100704c45828b090246052c3cec149138115d607880ca87d3053c09143058e261e7451142b9879a))) (q (q (ReplayFast.packedGroup 6 0xcea45ec473054904ce239813291772cc40c448b98aaa166245bc589090a2c622e4c0a5015a056c2e4455b846a156a335c2b30a3a0a843358464916b06b406c48b3803e009419785ac9163080406c439d82d60c8426442ff85fe01121ccc39d085e0e62456c03704aa02ba05ac41f016918460048610913b04ec09c81c48a2f099c20c85170ad9030612080c08cd72dec33544ff90a61374198802289cb139427f489b8b4a082c06c45a5803e169c2d243f1874615bc21683f10ada154244cca9d060e2a5244bc4170a8e15aa44ac3c1077a0aa2440c41305320ed41d982a89087104c421487d8656013243dc4630ab521de1e7833a87f70fec055487587ee02aa436c0db0412035a435c33b0e261ab2432c10f01b10a7e159829e90c70ecc1cd4853865a1372427c2411005211608282fd81ae08f406c42f985fa10e417c4109821203b2421c3b50b2920f618382dc8cef14dc33b441b87de0bda11cc203047101ce1328073083602d211cc17504720712321c0bf0186190a1fcc2410932030415543cb8946129412083f9079505ce0b984dc9007129c25187ef8652137226bc32d09ad0ff624183fc8fbb0edc298460d87220d020f7c24903de18323eac47902451cae1e2821301211a860bf804c8be30f140474019803217c21ecc01907b116a600c86a08b2b00642d444458032165214cc0190889071600c82988387071414281c2852b086c14a472785461a365bd868c8e272d0434646e384362c8a357c351167d0966208825916d918d61a686348d531d8c034872a8d471d7c0358726819311dc0644699870a1aa232cc0ef08c9195e3e2881100721bba2e6c5cd0fa9190e0ee80748a0b2cbc06643118622141214bc385052d18ce0a78b0a8bf7184c42545eb83a2190a2dfc19f030d169608280248a0b15cc28245998dc6125a2b1c60f0549155e0d180cc828f12140a382d88a3f17342e1450782521a8a248c47f0245123e1a686a8891b0b941194463853a179a215c61705410ff610d8b20875b141c188c5371665061e5968186860711f411942b98436120c59d42b582c6169433d86850d0e1ae42f486550aae15e2158c84b0c26119213cc14b108909c60b286c0845f04bc2df4207840e14c20e5c0bd085617ec0fc8355008a09c40414049809601240bd8024829b06b40c94141848604fa099c4c50dc6125207dc307029e03ea096c3df0685047e28e8460819317ac06440fb960a2c24314843b0299034e002800b1265032607380c9160a158c4dd40c98b32032407382a50c1e212c0a08613088e2d0406580fb023e034c32c8a9907fa18ca08fc0fb01ce0a94307884b0c262c142b186290196034c16c84b3023e07245ba89ae823f039c4258141160a158c065850b0a0e0ff428e869881a70b8c549865b091d032606980e7160a18a415c8b33163e212c30985630b32032c07d8129025a04cc06b80db01de04140cb81870312072c08f80c90cb226f2064c2e3091a23c455688ef1282118c15a80c881f7039c58285630c2a18a458481230fba0b8c4da40d381a6166407d80e7160a052c5848123026a04a442586130ac6195c06540fb888e2dec0658a45148e19040d6868913bd034e0738b33163e212c2ef8b051612166406580fb029620bc091869b032e04a407780d281f7039c58286290572212c309843b0c2a121c35780ef075a0c0c5298a4711b6237c18880fb08c611841718491045e04b409982b10a3e09e42c443ad960a18a415c83ac8d5f2c142b186150c522c2406580d70252048c3ee82e3133d03ee58286290572212c3098447168210ec30a8b0902462d443ee82e305aa235c525833d070203ea1d6c84b0c262c1421d86150c522c243a882d911ae236452584c508c611841d680fa8d3326bc32d89c28d23035c06c8129032e16022ccc5990bd7039c0658b050ac618543148b090bd604a409a80d7020e044c4aa8005123917ae091814b0fba113417489548b3316640738b050ac6212c30980cb0bd604a409a865781ae03bc4af8957098a118432d851d12c10ce61c283388b33039c2f580cb160a158c09a859912bd17ae0738b050c2a18a458481230fba158c174895a8b332ccc58f884b0c2604a435a80db0cb2065c08f81888ac710ec3148b09060e053c0a6c14d024515161a383c90685039e0738b05161218a430a8657130d137e01d804488df11bc27d448b826a2c72180cb05161218a430a8656829320dc13381490add066634c80da829310b42b6414585560d1c27840e7889205140658b0510962c2431486150bbe048c09386570252085418080d701de1c4c0734145828a0c040a48b050c52111c5bd819905130b8c144419983322c143148b090c2a195c4ac4301960a18a458486150cae11444b741998196121c280819906022c144258b090c52184c091812702521ad410a80db0b120f242a8854f0b320d0c120835d0add0c060cc8b03024604d44c141998286032c2438b0510962c2431486150c26050432b83010916066409480d709be13042b889830d6a16241e485eb068906660a1848701962c143148b090602185432b8501024a08543f78545130606642b185991311158e06d8175027e26242b188028a8b032c5828b090c52185432b850101b216644c181991311122e24380cb160a18a45848301054a183c425861308a2) (ReplayFast.packedGroup 6 0x1662015c77900561bd2061c1c9042a065205fc0bf1186190c46e40bf91da22bc14080c3017e01d406280e8850310d40c1828f017e0a04061807700ea0e440f440e981d2007a21ac441086a02fc061807500ee14641ca4bbf85d204d445c4bbd860e053c28f428b860e053c14548af915e00044614bbb890a048a5dcc0071185237600488dc87d311fc1f4468d802e1b421b4c36906de0a62150c2a10d1a1ab25dbc211176b05d408d4bb387e60dda5d8c1030352036244ac8950a612ebe0748190975706bc27d4a4d82162eac01346c585ca2c4a2b7c25f0d890ee61dc808e87ab0efc03d43a3874615bc1ea83f5068523de1cd88f68c3b14c43ee83bd06811326105819087730ee41df834088470efc52643d3820e0362026c17b009909d61d983f5053109c62f3861d07a509b6214827504da108c25684c904e215e21e8c56109f10cde19b83d0975b042c06b4ba3835e2e8a0a0c17502812eae0bb80d6975306341a2834300ba01ce03980a0974f08fc05549078402241a2f6c5ed0245299604288b2949b016c04740d5835e03524f0c39103c201f2313c6270b870a0c2e1479d8f3a2924526835113b91e76532879d13c129961a9834f14c91b16132819485a70b4c3624ba583ba03b25d1c23903252e8627e84f7078208342984b9f87da0ecc20982989087210c1544b9d85ca0b6a196c32d09412e6e03c807704ca07a2421c2ab10860d0a57cc34d15f12e660dd80d88b3b02f42ce462d8b2618b212cc58d04b1226e146889a87530c641d442b58b1e0ad2144c47705112e5e242847915852e562b0854897270b944c64b91800a250a5c7c11301b12e3624181269717114454e48d988fe23625c4c45115052e1e242847f15892e162b084a2836b06d44324b83889a29fa5c0c44d15812dfe2288a3296fb1214527490f832e243a5bbca59089a2b6a5b8cb7114b52dce2b084a693af275c23e89d08a47148c27b48d5963e12bc0c488d50a852dc62268adc96df002451e4b6d96da2b2c2428a8896db120c2408a7a96cf2d9c576847f15112d9e241847b15052d962b084a096c71584464854b10062d7613f859696b3120404f4b4589f221945a24b5786a61ab2352c5f90d4909ae135856c8a6f11ec29b4b5382521292598c561166223225a8c56109f92d161de8530951f041c06b4a8b95e62a2c2408a8e95e7120c2428af288cb065c23284fa967b12041e78b4887970f2c06d4699869e1a6259cc66d092514de59985370a15299e58b8a66883b2d4c057841d0d892cde1a6869896631524596c2610ad92c9e0dc80da964b04a42e248d58aa62352591c8b7163304a442f4b118a3613e2586c00913252aee55d8968960300244d74a35834228d22fcc5f90c1e1ab257fc0091385164600489b883ff16440ff495781e6255a57ec237038117360a885cc8bdb17b424a4afb88fa027a57cc35313d52bd60a78afc95770b9415146518ca22c52553c47d060e2c1a533c47d088d298619a80c88c7f0e1431f85b894972d0434b4a438a3a0e142f54a2f8392065c0c34a2b829e049a503c2df026513661a8833a89af136426b817f02fa008a4acc959013d13c62a984f0888711e42214a05869a23aa4f6c1350249279609a89a8891711e424549d385de0af24d5c34f135522ee09788ba8b8f171c35b49b781fa0bd4343495592aa00ca4d5c34d13d926a623c812492b317744abc19d01992556020802288cb146c232444388861bde0ce86f692a703cc2ab49398016268249ac003124901560d08054924f11dc04f4917922e007a48ec3530579246e48d8ae108fe2a0248dc47308f22a0a48cc34d069e27f21f8c3f1106d245e046808f0786008a48ac2df0579244e34684ee9223185c15048e991d2274424189a891c3120c152437d87660df223ac55508ea2382487c0ef019924360f08b74921711fc04f49098b2e152a483c25b038924160e881868cd703e433549039206272c23f89a8920711f424289aa920310b4217837c91f710e421e837c91f3271428e89bc840b081404748f786820d141f6837c8d3b1a74278468988ee185c34448f583ba0642479c48505b923c6002892491df0e241a0437b87920d121bcc37b086e0de20fbc1f705b523ae23b82e3057923a624084851359239e1e78481167d1c4e38984ee91cb002c4cc48b181e626f22d2c1050b49173623985cc862311ec188459d8b2616720ffc0bb03fd18b605e862c84b302dc12c40e7890a039a3a8c4770ea1226e082889a83df08b40f740fb88ee03ea065c4770195191e23b86468753058c1d4455b840622c20d3c58f034d131e19084c682330fac2ad411782320a3408b47d5826a1f52471c48505b115761f5855c8487090c1fd40b584d602d2350c3310d4117c610985f0912f098444b42a185660a821d8c3f50ad10ea625884c883ff0ec40ff83a88abf0fac2af43e387c615622cec3210b3a166a470c2a50c1e13c246cc12f0c3109e623f82788a3f11ec28f44c782d6131a316c16b064218b2285c5730a15235e10d8483163923560cb84fc896f0a0c25b48d3879e2c5245cc4751171051e183814f028d136e26d84491601087e10f819291a3082c02d8091877e0242467c4490ad9232e0bb804c86db0d9c1b68298919315842a743f9894a0fe425348c5868e019211cc25b01b608e406c48bf869e)) (q (ReplayFast.packedGroup 6 0x1f9c3f083130b261034056c3a708c500de2b084f70a1a2d44030823d0ac213dc1068139045606f4027817702ea05b40af85250a02128424384e10a6a2e5423383d707ba025c14c84150b2a0c4c288841d073e02b401b826f070e094c25486bd0d820a7431083a90f9a1f7c374803b096625aa01bc39f016e102c03785e710d22004437884110f21c0c43f84b3006e11741ce40ad873e02b41c380b70816179c43788410e9621fa1c3c7cf0ebd02b6056826f04a612a4204839f0d7e187c1c343a987ca1562137c7ed034e1da2056c39f016e102c12885e7015a0ea40ad83e70b9209bc2d7441d8d46102c364806f04a202b42e885d30c061b0c254881f083a2162364c787034e21ca351c761034e1f8a2f3c58f07ca179a26ec437087a0bda196c17909b90b2616483270659179e2f3829d0ab11a7621683ef1661188e03781a489a309a400c43af83e2037c1d744cd8ac205e42d481c50a9e152c2c185850afe0f5c266843d09a214c2266c8cb09b9119e2b0854b013a2e521e0c3ef08260a62164c3c1059110d65ca88c90b0a210a1e2c6230d9e1b2401f86ca80db10d4351806f00da1c921d4c7a50f721d9c3c2878d04a60ea2109cb5d09b901862b084a309ee119c030854f0a96143434e40618ac213dc251846716e60ca403083c5042614344308b9480c31f4c1148b51046e158427b84a308ce08340e284cd00c2225c5ca47d384562dcc5a8856109ee128c11b8467041a06f446284cd0b511f4618b84628f9f1f443e787d31357101c18b858f08c52316194851909b9225e2868531085e2cc2430c3ef0fef0f7414c47b18afa0f745ca473987ce0f943d84061812e018234ec5610946225c25e8b628bdf1a740c4405b858e1a045c7811300b6009a27ac3df025a190411584f48b8711ec515814f0b8617ba099c2e90265108e23988bd098a2182197c20b0845013639c804d065e0a9a24ec113058e1272279c561054e2dcc27984a08a7b14f425d44db810a0082169cb29161e00d415180a31189074e281825303e601b426d82d303a5136e28184da8f5b1e1c3d385030f591d2e12a83a889bf058400884de84af101c204881684270f141098530849f095c129824f0fed1a363a5868d0e111d2e00a80110e9515ee4f389ab1519136e129857a82ff0cc40bf84da872f10c421e839686c30d841a14bb78376217c5cc8bb709f52eae317820717552f1e1ae82988ac7158c3564bc583be2dd21c5c38b07260a625e1c08500e914ce1ed85329103120444044e9835a13a25e0c2a7065601225dcc1b103212ebe0d68ba9832608e40c84b4f835a23d24dbc4830dc5244e10d8580907b0cac2524607821a035a1e1c1ed02020712116c27f03ae046a0f5c1eb04f6070210ec47d107907be116818503de181c10e43bf87860efc477c43d086e213e15482f68d530714321884f01b517e611b86a8882b10541918298899306842fc882e840b0ee41df8205099105be1ad88ee82ab05bc0aa827d02350ac628e82b0907304bc5dd44918296124216cc30708fa0b9416c418d831a20da397c0d9004a108c154466385ca198a305c085004a007c19782c8837f244c15140a7810a018403180a7012606fc10080748b570acc4a244ef8ac613ba2a1c36502590a265878b17051112a6204872e883b07c406f81d280ff02ec1f3805300fd10462c6822d0a7a182a1d7c5ab002a11744db43a9882200fc259841c834b0ea401f825503490e7618c883886130c6425883a9169e0c22187c2270aa2099c0ca40af84a2103c0574081802607cc1d7808085ff1054187427786ba0aaa139c39d0952150a05fc0bf0c5d072e0e5827304ee020e17f8082974708440e24b9f86ca0d022afc2350abd195620683170ca9118e05c83eb08c61572161c2c30551278655b821b14e1232e29482988ffb121415e47bd816e0c6c01c840f05211ce619588ca8e6f0f14109852e8e5f140c2bb40698e5e01a439c806f0e6d01a6034806b0ff91cbe3e2872f00da1ef24b5c40706111726205806f0b91150e19089e0826f25ac2a18a81026e25ca4b5ca3112d604d45134b5394fe2a042628a828a8704c409789848a670e341a241178a66045c08d817510bd13a65d780d8895f2c7c31c84af03120cec2748542960f0d6414c4647826a191c29d8124834b06940574af985662a4a53bca0f142a0acc499443f86d20aa2052c43f0149279e57c8a7506a2279a4d5c9ab14ed27860b58044850f0a1c14681c0811b082c046490786c61de2476c3df16ea2ea432041e783ce0e4403e809b068923764f0839103c202741a24627825e033a16ec47b060e189c16e44b7898a12dc42548cd810a01da461c419073522be15f82a6913b0d843bc4881879e2c1a429c009134d1de63bc8340908708dc0e240bf817e2e8a3bcc0bf10850da605f836884eb02fc13a46f5817e2e7a354c0bf120d0db605f836c8c8702fc44e4239817e08e231dc0bf1101006605f801887b302fc1ec45a9817e16a22cac0bf0b29111605f8444880302fc2004299817e0a620e2c0bf038907de1a681f689e705e442941e183c2065224ec0d701b20a9c154849d08e2112c1de84f3041a14ba28cc17d01ad11062618b52817f2ee405f44358d521e22147c2e50b1108c61728230817f02fc466428188ee18ea074c7f5102a00fc3e440c58262) (q (ReplayFast.packedGroup 6 0x3a20e5c74510e2014c3c5416b8ac213dc01b85290a4611240f981cb1729054642a80530e8103c6164855f0eb502e62c98151017a02e4342867d053a157c0bb815b075e069c02983e70caa1d72057c0af01e21e6437087b50f0a05ac3c641f388322cb204bc03708921584291809703e6093e5ca8419166107ce04b856109ee00dc29485230397104c0968394834f0eac1d3874e82b7222c45288730e4205ac42b4151899619ec342867d0d72116c14e815b075205440bb415b8dba1a3402241518f721e34129840d095a15e2078c559075210843d5879f0efe06943b040af8d561acc0ad8165015e02f60b484ca815f1e8c3c587650dbe00e405740978ac213dc5a8820d00c2128401b8523003217dc226844903d2115c24384e10a6a02f4078831308622cc42a3809702a2069c3d683a90d6605942d4815f09961edc3c585030f5d069e2b084a100c217dc05e848709c2069a0a8c561094213dc01b85290a4601c403480610892113416f8129090e13840e581a702a1072e5348a5f134a051c5204151938a2b245758151060e1df2078c561094203c401b852300e2072a078c561094213dc01b85290a4601c40348b51041a018414c844d089211a4235806705be04a421a813905ee1a0422c89df03e603c44ed41f3925e24c44958147124505b61f183a90abe1ea2074c0b90b1e118c0b683a1111102f607484870ac2128427b80370a52148c038806916a20184235806708d20834226844903d200640bb8457062610c459882550a8e0204453885d10f21fac455806f0a061d2a040c169015a132c3428609010212c401d80bd04e6268c0dd80f1133905de443886f10a21c6c0b588a081d3158427b80370a4611a42508071109d02f6258803b132d02b638186ff01be12c452b408190ae216c424839f002a0aea03fc54f082e152a038c4490d3901a6191841508022e52033c56109ee00dc294852308ae12845a88061047a083424384e10a6a01a4224844d08d207a405b854b172a006404b83c108260c4c195839b00ce02b4038825f038a057c04080bd103a20ac40588010eea1cf42c683a703e62054206807e817b0ea42af877081031ac4359835502ca132c404873b0de202043ff40b7825a0b3a056c0ad084202dc33e829d0ab2205420787c8816f02dc20786ed0b36204a05bc7c7056e1eea056c0ad0ede20143768813101e20541f583a70b3902b605b80ad104e1fd40d287c8816f1f0c3f981a5103502b605683a90bce1aac1d3815b0f7e1fc445686ea80d300dc2b084f708d215845a884f7041a00dc291844d089207a422b84a100c2121c270853504aa096c189832b00d2134405680b710221f1440388191046103c14840b7816e101c20587c0816f02dc0b68815104e1fd40748308816f1fec3e187f3101e188c40d40ad816e02f4372406984b60c4c0348037089209542b08b5109ee0834291844d03d2115c030848709c214d42a58019012e093c136825704a205dc2c782590a061dac3fc80ad0ff5096612c881e84db204441288071032208c410826d081a0a461d385e684b700dc22480690ac21284291869d039713dc29487f682ef20ac281880080d300dc22482550ac21284291869d16a213dc106844d03d201845988431086a05dc17b868108b21cac03481ca84ab00dc2c5846683d3063441b825b03d1072e01b844d0ac2128403084f716a20834243853500f609542a58b9507de025c00c899909c2195c5048257078a03a40e583a50b1e0c4c23183e48033097400c41cb89c2072c22c82f684ab2d442b084f7041a0184268807b006e1134250823d090e138429a8a09052204f40dd824304a90a462b080370a46128413f88cf085a10c442742559332072e1e28657074a27641f282b500a605443f9406b8f4601ac45040838176101c2f387b510ba0f9c029803b039501ae2db85c70ab900fe1f38053007e1c344468891110a211c3ec858f04aa01ac3de403f8b26020c37c87070dce0c6412a803f0e1602ec203806b0521020e0b481fb00221f2c190808288131b6c3cb87910f2a1e643c98321080e05b21d7c74f00a6222a15ac3e5075e1bac4058807101220141f582b4875f10241d7831f0b1e157c23186b302ca131c41084071025102637786ed13561bca1f2c76f0eda1b643b887730eea101c18b80bd0bcd0ebe40e8823102a209c1f382b4873b014c38e87150e421c2420387d0870f1b7c029871e8593157402988a4856b101c316426f8da61b1c36786cd13561b5a01bc56109ee2d4410680370a622e8447784a0806f15845a88061047a13dc1068037038a15fc114854a82d705ac1d7425184de20643fd87c300de0942137c2590aee1af4361829d0ba60ea441188010f9203a440a806f015d0966412882b102e20a43bb839f0b1e0c642314251903e1f0c3f9874b101d00de2b084f70a4a128401b82f305e21ec414c40378ac213dc01b850d0a9505b61cf85e6806f09bc01b806102ea05b409c856109ee149428084a116a208f4106848709c214d428685110a1e2e5416483d7012e105411582f7037a0c4c02782511146223c4548739074e0962128c0b7034e1dcc3ca87a10f121e9c3d787810f6607c41d3840f04a212c415a426f806e158427b85250942121c29a850d0a1e2e5416483d7013a025c20a82f70fca1f6c3b187e90fae) (ReplayFast.packedGroup 6 0x8040f4428b880a1042061c3070516030c2e1428b890a142c33b828a880f03842ea43eb88fa0faa200c005123d0ffe58282a516122cbc18e43f9890a08ba08ac2ad02290fce25c82df08810fbe09782e50b410fae2278a8287cf0fcc1ba43e58016259a1f1c00512410f66242827687ab001449643c385ca2d0a1dec94f089e252a070c853001203844dc43b7813e0edc0c340e192b604bc242809f045e168c0708bba876f177407180cc85c323241708b72802b158400a43b587be13d43208b75045623b42a78201038e159c0b543b18ef20d640fd43af8022270a1d6c00b14210eae41981928753299c16c43a5869e0d34501432d88620cb21d1c13509210e86000893a873f073c4e2439d8ac2071a1cbc00512750e560028940871700244784387801226ea1abc00911c90d5600489b48683237454343378016282a198c3cf02d90cae1b88010864304a4503431f869e0a4218ec12f0ce90c6e0a18ba48633050c18ac8f5121e2e92189c36500210c2606e8454817b12ec1e480bc85ef14bc406820d03210bd61a8856285930c1c4404297879e0a5a162c481013e168c4258283029e2bd455383070a79072e172812f1606049433781ca82db2cfc1a3816c8577177457d4025858e009215bc38b01a105b658d82aa822b04540b642b581061aec473416d82da2f0a14ec21b1675012602484da85230b9415e428985ca247213bc2e5162a151415e423b917a0a24223420386a2068435241a7868e00420bdc1bb10be0dc427240d59762190c06a4145813e0a9421585dd0c0a0d1c23280cc803b06ec22c801d02f5021e45c855505be0512012c749004a021c0d3417b86e2018a08ac4db0e9205ec1018114803304142e2801901d902b610d8b8c80df06bc31780bb00de0774056823b032506ce0d9886484e70c1c3a8426f88ee2cca116c2c5045909b60a78b4684d7050c5a34269895e2cca12ecb5510ed096e1a684ee84b308ec1d8425787760ed41a04255885a10bc1bb40b9834202e2129c3f3160d09461a2834107b62c1a124c0db10da2bf2123c3b3178d090e5768ae10aaa2ba211bc4c5130507ce2a781f30a9108d641a81f30f1d08b6160829884430bc41104079839201e4295422185820a9a104c2f304ed081e17888ae83f70a641ec838f068907e60ca8237032107c630381c483df040408181c483d70b8c24b41d394360d3450941b18362064a0e5c0cf0b42176c1a38b1710620d0a03cc737076e01e20dec3b307a9069e1548bb3054d00be0ba8ba2805b00bc36e802d0f3500be014802f0e210696002893c82cb24640b28ad2822f15cc08b4177869a1c4c32f4171869a18fa02ec05d10e905be32f8a4b0b7105b604284db004a05ec08a82090126017a00fc025003e05c42d3416b87460904110416982de182a0b3c3850c6905961a989f482c300044a2415f860e053c5a640af826a02ba0adc51d07590546110819103aa071209ec553162104ce23c809e8233002c50a411788e612da07fc007141503f62418485157103c60058a0e81d304d409940df8006250205ec21506ad02ee27c84fd077a081a05cc21b0aaa17ba05bc0f9019902be23c85ec815b080c1e140a5840207aa04ec3510991025e108811681071204469408195f224fa038c3f901b500e611a803880df09f4116406d837608e2035c41f04d501a648585a307d1019e1cb86f480c30cc441e4053826a09e200bc017153e138c51440458096008201fc24903dd00e608c83eb014900de5048a5b070a294200bc017033a067c4fe4017946a276a008cb5100c200442b084f7041a08f4266401584d209742a540118ac213dc01b85230a5200442a580b70ac22d4427b820d006e148c226844903d212840388529002201fc14c854f0626152c2cb827f048e018411e806909a217dc2c5846908d6019c22b84870a6a005407e81bb027900562708095002a02ec0fd8039008a05dc0ad81a700a600fc04080170e46020c45340458b1e08d42ae86b30d6e05942f480bd02c2059c37e403980da02ba00ac3c5008a00e40b380150d660ea42af8728808b05dc39a875b0e8e1d5c3a1806f081e069201cc26f0da60e7c36840118ac22d4427b820d006e148c226844903d211a4250852900e201a4030846b00ce115c11e848709c214d400c85f7012e013c121816b0022162c1308547119e07141ff815f00fa17c401380b900720f140228165002a02f436a40458d6619240b6875902b61d5c1f08336802b07e40b28045017a00543a64039817202ec04e80ad007205dc0b686b302ca02f4035889e807324dc01c80bd0396037c07840398d0a19f422d829d008a137c0b680390f9902b61c380bd0cfa0a740b680ad02ed02e62148427084a03a4137839d013a02e436e40e9863e0c8418d8884802305ac5a8856109ee08340308097009e128401b85290a4601c403485f7089a11240f4846908d6019c22b84e1172a03f400883130fed02e6214805308120c7418b806a813b1a3400b8053081100460278243041a006411e84870a6a03a40b480bd01721a1c33e82f5053a02741e281fb16ea06f406380ff0d1a005c00883a90e1d03a6074816702c20e1c36540fd80461caa074c1cb01d203c60a8878281d307c406f80e90f5e1e8c3db872d0966074a074c0f10d620c5407e868d00a61d543ad8753080e))))) (q (q (q (ReplayFast.packedGroup 6 0x80c01080070cc208ec020896883cf008453d8a830592001c0f38a88854728641518a1e863311fc18c890a86630774135c26b03290c6658585dd063109ae10a826c8407080c22884531382008413589c7134e0cb6209895a84d726ec4e28021134e11fc48585dd096226643328315042a09aa101c45104050a8e1648a108407080c1518ab715622aa41648aaa8547080c1518ad515a22afc1628a7c85472d9c151832d06622b12196c2c914f610844bf42a395122bb4210898c84071144101423b9422199c11d42038042080c5c380070cc20ffc4b4424f81f6285a101c00703cf1984505418d8aaa108a0bec345068607cc1a384f082bf06344eb847b1395033e2288202815b0b4c31240a989060d82010c021095d010e4f6866900850086010897b08a229ac097817d135d029e1e7848302d901e625b8998804301e401089c7134e0c0c4ad402180f2057c5b681e70042029c054840b12e610a4538829506c61222053cb6d019e029c054c0a91711029e0ce80ad014e2e0c5538b2b166614ec229861b097e2a1a067c9e906062592053c0ad12e62a14214889d14e1008603c815f014e079c06780211401033e03c8a89033a263409780cf0bb22c241f4846483cf2b2c1f98a7a8043263423281e700420cb20f3c907156d029e000807902be02f4151893b014e2ef4003894f03ce24ca0afc24f02be29f4205858682bf093c1be83f304360f3c0af80a9860602a21f9c21b08a208ea1bec24f14f60b245c4424f80f2093c5444361843610ba056c14f01590cb60038a1e864f11344fb430389062c0c243424f931a108423240bd80022542053c451129501e622880a700f226bc54a8485153a22640a78b05154e2d1c21d80bc82fb01a454e40af85de02ba053c451014e266c03c8a2d081e28ca053c079014e093c0be89bb13720f7c096854306c20d1c4c989b5033a0fbc4ad417d937211342428303137e114400883471382242c59f85a30792232410a8b47024a2c840a18129039203b45b9817d17090c0e06582fb88a62712127c45100f2029c4e089c3033e23644ad423b84da2b12117c45306f9080e229840c83eb0c1c01840af829e02ba0e1c451170d03fe1728aae814f01e40538451038625fc07f8986838711440978b8708a6111c04f85b3162e168c1f48ac5045e07d45704173889a260a053c079014e25fc05480ff829e01a41f98136814f04bc2288b87084218640cf8ae880f329ac513844d014e269c4f48a7b01fe01e42298a7108a22a0c553823b0792093c540407988a629f44f480ff14e20674003868914162a0403c8451150611f419640ff800224ec226819d01fe08842288a8308fa0a544ac8619030e0b7c0778129039212940b980ec81ff06745408477026e186203cca8713d229c453e834f14fe070c54283790a3a080c03c8866819b11444e040a988a2261a053c303134e029c542832b06e211641558327000e000417d8a0b127602a432e40a7874203fc2268a7f033e138404280a7068e12e42ee85ff019a1ccc07781c9003f007c07644b98d1e114c3568a8686070c0c4b943a9928600044dc4303934e0e8453889a701fe29ec4d3802117110a8e000894280830ea450c40318002252a010c08505ca11f418382d90cc618941568b29161e00841518041068e0c0c01844b7800e24d222dc45b146512ce30b829e89630e1438c431b91ea08540cb809f0bba0334077831a882b11e420a44af88b62dfa256c0110ac201fc1b6422f960a2c242b08433045e20e410a80ef028612a641b80ec892f04c45a541d383a6283a196c011068e158459f82bd07920b7c5988b73065a1282246c44d1599121e10d843288d3000c490446792760a7c53f441389060ffa145c28b082629b2232c45115d902b60ce821b0aea02b220ac13108290dde21c843d06ed118e32184a485bb053c16e439d84820e7211dc47d047511762ea8a2288b728b4513899b081f053c07d83f314610fd60048a2284df18e4137438d869a274a1bec40d081d093e1a28343049e07cc1fa837c851b0d0c431834483f30e341284109913a23d40ee81f9120e071c13e828d02b20422220c39106890c6e18d8b0a886b23842aa8b38885f04bc2c0442d869a0a42214c3070919105e1a88416807300e401a4411829610420ccc129163e0662159c1bb0565109e1748082884b0b9404143f3860e11f4582806900b210ec1f94421825e01a220ec21b16390b761e782dc882f06842b143fd8d3e0622181c0a30cb90a561838302815f131405740e5852a03941fe4415960a027c58485dd0ce626a20e5c4850395104e2428483154910460e785d701de1a6c2f085e316122c7c3268490881f1a0c1ef812d06fa15940f9414180ba0502206c68307be093a060c0c10941102e23d821b0c6505565b5815501ad01ce0398194881303645da80da82fb05f43f742b380ca050606c814101b50756242847d09022a420c6c48113ad05460ea81d702a20714120818c82d70f7c341822b16ea145c2a8414582d60ed207cc0f9056605121bdc2e50ff90a060cf856283eb0a0417487d5007607d2145c485090229ba126c5fd0bea086c327416b8cb60f7c115816b0a9d030e061814f06fe0dec16e406f820e01ba11fc24d051505465b08150803b00745cc4067867e019a02ec23f00b91016240864683d3) (ReplayFast.packedGroup 6 0xf3c5cc885f02ea04a40dd80dd0316239c1a38063041e046c04283e5015b2e7417280ac834b073410180fd03762e3c42f8129046208e40d284250801069607e81bb171e007442f8129039a080c11881a50473121420e4231812e03f40dd8b8f00120014494420381fa06ec0e9cb8f072d073653d80fd10be04a40e6800911ae26c20e6c097001227420dec21b090606ce599809f163e168c3274199812e2a2208cc2e5023103f65d78199153e066407e8a97152a25ec04b828b0859066607e8097037a07340cc80e515ed066604b8ac703660b940e9821b079e0c6445b81990c55074e04b8aee839b03f40de81cd012e039456a41cd812e0d342c88485085a239c4c641bd950a29f404b834d14f606f44738978837b0d3404b800911d20a420d9c0e5132103f600e8a93003a2acc0c5801d1556007404b80fd0336086c101801d1551066e00e8097156d062e00e8a7082fb2dec58b8170827b256c4e989be812f2ebc09e8097003a0d542c884850012111c5bd8b1712b605c6172824b051d04f606e8097027a11242278171003a29ac53d8a7114fe2a1c54281cf0a3a04b4341834706fe14244b982310d2d05c61b28b9f037613ec5db80890fb904f64298097027a002406e845500161a0c1c88998827b025c225813d170e0f7c57f80091666186c0be819701b604a413c89c0827b0d945cc81bb08d613ea08cc2d30549025e5d78097160102c6058807c81e311cc45e84c50c0a19b409e40d183761a4c5db4097870e037418d819b012e0adc00e80d102e203c408c83ad090a2ccc0058b1f143a286c59a81cf036505c653f8a71150e2a1450581cf02e1034606e831b0336025c15b885301a20b540c58485001227144e181cf167606ce10a83608317060c06e8ac7159200140e7894302de06cc042837f1735034600e8ab5039e2aa42428187000a065c02f8940812f0e1c0de819b06360374068885f173206ec2b08011025204ec27c834706d600bc04b857f172a152c1e482150472097c19d8bc30c6e18f458485ff089e12440c581cd143103460de801d01a203c41d6848500160a940e98b0f157503460de819b063600741a082d50b22121400489c3069a123c488837f01a2249219bc643175a071216ac009137906f60cd81bd10be2e640dd8561027204ec27c8527005e15fc2d4854a837b0cdc00e831b14fe066c0de83eb14f506f65388a7d150a0d34247891106fe24ec068c1bd145e034202fc1b3010a036c02f80630c860fdc1b983b3016201da0f2c64301ad06f606d81b3010a190c02f8063016207941fb81bd06e50ade5cc81bb0ac2004427c836b168a025a0cdc2b703360c6c1b182d483d707ac2e5865313510d8e5cc80ef10be04a40dd8363001209e422789c086c729fc540884b160a184c30a813d089e2d4a09ec493027a11821b0c2a50c1e0d3428e8b4902b613ac1e4882c868300741aa432d800a250c4a48a6112890c6e224859110a612142258009138a27040e7814b0bae044c1c5419b803a164457f8009137626fc50289b4803b241c203801d175e2c0200ec01d02c7214c028c4850b2100761c580510636037400e884b013e0d5c00485df0c2617fc19889bb137227144d389c3137a230459a80ef02da073c208882f02b6047c34d819b02c608fa16ac009137626e44e289a714c226fa15bcb97150211dc53d4051870e0144225844f001600244cc838b03660cc415b810b03ca1aa2028c44f1236014404f80090b46256c4df83a3138101462c8844f123601440b68a7f134e2a0414a8a8305aa1732028c051072d0b262428300804b0094164401d865a0072198ca6501ad014e4e489cb00a6257200ec371003a2eda196c37108b22e640dd846e83e3190c0f8431b80a20e2a0afc20702bd02a60cf80a8856f075411082b6852b29ec5418295134d0c661e78588862b086c4f242c982260b1c39742c3962e2d042c486bb10ed0aee10d848a804b044c012405b845a10fa028c051059617dc02d404388f2010a037c10500dd07ae23b81ea85471694020429791360102135c04114490086063802084d3163c43d41098212266a11dc35111cd080e1e7826883cf08ac1d541d585e60dbc1554137826e09e20e5c2210959057e1b482c30531042602083f4816f0f3c357404188a2116c010c15f004202dc020832d138d02de4d3804188a200840208109000e080c05b81e708a6072c4c5410982be079c010804103aa001c0848a191506077418d819482130c1c13581dd032a085408483150286147c14b41098bb217745848b5915ea2a2205bc1e7008200840af8007016e080c08482c514322374575410995e2237450f40b782be008405b8aed1506104c4c340b7800e057c0f38021008208ec135844d0212077447a8195032e085414b80c314fe24ec15d80b6852f09b4544426b943e030c505423b94e2030c55b42038682282a0f3c00700422b1450881dd04d629ea0afc021076a010602089bb008200840038a130cca114410a8a7d04da2b42020c15f008200844cc866508a208544d383191381057e22984510082271401082030082079c0af88e9052e271a0afc15f139d079e2288453008227140208903096200820afc9d1070a272c0af86990a6e123c4ca81c917722732020c451040600840f38041000e0a8c1988ac515da10944c3404183ce)) (q (ReplayFast.packedGroup 6 0x86c00dc4850365002e00d800b1601011617480fe8037029c32d80a70036011409e818b066e014c1ab4045872e011403180f1000a0e545c8892112320dea022c01b01ba0114028849d08aa006c02880b7014d01461cb804500360374028849d08aa029c05b801a80a302ec00d8045014e1dec028830903e2014c09f40bb889212ac06e80bb00c601442048197000a0f545c88947129a0ef424282f48177011400d80dd017603c424e84548177029c00d80f1016f04f43bd8337044e160c18781950a96098c39f822107ba0c2c11684c109320a9a028c1a90ab60642022c0a700360e2c09e877b01a60cda00dc051008a006c0d781d2808b01440538449029201145c781ab01c501161cb801b80a2029c022801b035e112c5c780b6803701440538449123602ec5c782cb035604a40b8835700a6006c0aa417180a202ec22482cb0252246c1ab801b03c102ee0a480ba82ab0fc40ca414988960142069c22701a502ee05d80a680a3029c32d805081c72dd4115814903cd014605380510c8102ee02280b7800a02ea029c22702a9014642980b71236038c1c581a90356065c053806300a205c4004805282e3029c031817112ca27ec4fb80e913f105c60b8898b15d62b940748adc80a32dd448681db038a042c0288bac816f02dc429417194c22b5c17a8ae2816f029c22780e3032e16440318009161a121405b8301137d02ee196894e805b06bc0c9862f017609642b48437175500ae12286a1005a00aa047c43d011d05560ec8194829714745774127854e2da415540b792c20d4409340a7816e29ec05f80a7008a02dc03181550af6052c0b88009135905c624083cf10ee18dc3148b9d169225da0aac0b7008a052c5458a8d12ea018c022828913d5052e05b80a714f202fc0228a7500c615ec4738a72816f02fc05b80a70b22018c0a5815513fa2cf45004155890a0d3c4738b930579052e03189f115660d444738ab6827b06a443240f1808a1c12072c5ab159902de0228abf00c601140538af313ea01145698045155624741728980814f02fc0538a7b01ca029c0318b6d13d22a2405b8a8481cb029c0228a7c814f164407180a70349038e022838681a7076c0ca407384aa1484155407190ea0fec155404580c6062c0228067845604b41ef868310ea01ca022c0bf00ce2db403880d300c601141cb40d3817e018c069804583162ea40d4833704fe089404b819503b20ee407283db11ee10f412b804481a70e54004844716f62c5c4dc817107c501c642980bf16da019c03180e300e200244e1835301a5038e55b8aa9155e25f45df8ab281a705d45004071801204f44da4067975206a40c580630ef221d41ae80d300ce034c5b68ba90316018c3bc887511a207fc0388ba903521de41ae818b046101c603880e281a72db40aa80d3001a038a069c77906b202fc0aa82f71752062c031887501ba234407880d3175206a43bc835d0316052a078c0f108a90556031877911ba08140e580d280cf088412882190472019a038cba903521de41ae80970c8601c417881f904a503c63bc835906ba2ea40c581cd01e20a6413f84cf0ad605542608323064a0a9a11cc225066d08c60f88207044a019c12841ff975206a43bc835d04320944178807103fe190a10ccba903521de41ac835d067e0e3c0398299044a0bc432180708297052c12882bf054e0ca4238810d038a07fe2b781d900f5052e5d481a90ef20d641ae818b067e0e3c0398299044a0afc0a581c4839b10c429085c08397062c5d481a9012e07143bc835d149a0b040fc822c80cf019c039419b85d20a945828b150cda2c24202418b8356087a0a5c4d5021a11c209fc00d01a504ae4c185631315049e4af856312c503c609f818a812f076c04b40e58686240414640e39752065c3bc8347017e2bfc004809d91f213ba04bc2250329003624e800c8017002c42940518b3e245a005c0510015015611081390b5212b2006c11305960b1c17e859f0045002e00580631619002e0e6800b01ca002400683df113a26644e184410342025a006c38b039a039407182150432085c0cd800b001200344dc89bb013a271422789c1089626f407489bf044212b44e1809f04f206841a884ef0b7a04ac0ff8054813b26ec06489bf093a08844de84ad013a270a071c009046227040a581270bca17cc0718b1f0312065c0d080db01b22e3c43289c30252042c4de80f10b52072c4df4231889e2cec4e241cd86aa066c0e680510012080e58284470c522dec0b889b8839b00240e68485137107360318009070e164418f899281cb03940d2c009138d066e004895a8333120c126418b8c96035a0bac9f913e62efc4b2411b8aa201ac050411985ca03f61a7825d0631026e26e83e680c72ebc0318b00812f0e7c0c3406386ae025c0318b6d0716214c04d8009012e271c14e89c4813711041c8809b119902b60ae833280c703f405f8063001226cc07e809700c62a2c42f8129023210740564119812e018c54581cd01fa217c09481bb003a25d408c8a74815b025c0318a8b039a03f442f81290376007455e8119131d018e0e6806301fa217c094811b079e05d411c897b090a217c09481bb015905d608d80fd039a018c42f8129003a08e4549411b81fa0734031809703362634242885f025206ec08c4063839a03f40d281990902) (q (ReplayFast.packedGroup 6 0x271400a8079133204740cb8904802b1144020804d1382078c00a810b00fd00560f184511382005403fc9c706220dfc058407b889a114c22889c500f626bc06689bb002a0d444e388e7137101ee0248b330c3626f40d084170ac62d5c4dd8347136a042c15589c705be1b8c14a405f809217ec08f404d96b6190c07b80d6804f01245bc40238092212a00ac01b001f114c4dd8041004e26d40078221020a04742e28015052e16b409c834700be008c15582f3093e01fc116400f808226ec01389b5138a2494226807b032e036c06c8177134e04a402680ef0206063c44a89af07a201244de89c30a3a290c1588b1d1332003c0c281e30e0101ee02489bb138a010422689bd00f626bc5d789930cb60bd44e1407b8092009c4da844d030e01244de8041138a07240e88999013203bc081813d112a270c0bd803f002213cc0aa80a701220d9c17883c104be01ea04cc0490392010406b80ed0a0e269a013c29b035200542268098802b0104226811d002a065c04e4015808215840138105023a0a5c13f801500be12a20d4c347069a0eba0d2c0a7004d068e597819980920a92042c0851782136a0c8c049088d056e066844d03310336024819102b626840058109019a007444e89c3054a2cbc2ab8b0c8323056c4d0800b116204220adc453008203345d481970ef20d1c0d1809d9386012404e40cd809202dc4d081a31386042c4da89c7137a06440e481df138a056c2b980cc8323068c4e18041176206440ca8019032e06b4492899306a60a8417d41a3821600b40ccc0b7134100b6016804081ab042c4e389af00df269c02889b8805b18bc0d7821f089a077c0eb802d00de03520c9c2970381023e5d88105023a17140d6808e82d7012430c4149809208540c98195032e072425f853902b5042e05b810b00822682085c0b71342052408285c5023a042c459832f0259052603c810b88a601d44d38049136a080c4ad4099809224944da8911137901d63bc835d076210c444e890708a21a0c1ef816b00ea036c124886d174e02840e0806b0482153203ac1f3046a091409c810b023616a404c814900e905fe02481970ac60d1c3bc40d19762113406881e482ef036406d813b03dd05d61a380110f3905c64298a3c8203040406b41638002271a0aac4f305e212b20a4c20b041e036209fc2210ef2094c15341158016293a087c10f11f60d0a087c343068a240413a40f588a22952024c1630091023e48b88b3011e16b2068c1010c8607bc2b388028093012407a80d08217156c0f1864281ef07bc32181b681eb11f42428b8881a301240e18a7a81970414198405f8bf20062024cb7d147900fe33f864301ae036c0dc81ee803702dc02484510036017c2278a5b14aa293c51e80cb14ba109c4b7401b8036017c02480d108a2113c52d8a230892294c46d88df0a6a12ac4b78a4f022a088451e8485025e0fe40b68619163a03dc07a8215007e08fc256815b14b1034602f801b08a2297402ac2b5149d01260248451149d012600d805f089e112422880d1022a05241108a5314b6055451e816f14ba01540b880ef0216043c2d484ad14b2105c15889df027e0ab4042804882e30b7c06c80d7032e04a424f8581042a194202aca5b054e0ab402a8a59082e0ac44ef80ef066204fa02ac1b500aa2dca0b7c199079e0b0a0aac451090a28f20a4c451089e296c52a8477147a25bc064819b14b904fe2238b4114b6282401b81d10bd6290c19c81870a361a5452c411588a203c2068c451089e017c22480d114a6296c5228baf13be196c52c8351147a12142b181970c8103465228baf017e29744ef823b14b1024e32c80d880bf114405b8a50803702dc02f883b0036113c2248451148e034408a83c916fa024a08ac45114ba113c52d8a4709c204544ef8a4f090a2c145848615027e295407f8561172a0d1c25e8915094104fe0658b1903d504562288a47149e0d3c22884850d120af452a82df172a12f45b240d188a2113c224848301260f3c527409394a62ccc31c8b3f117e0cf41a389df06fe00dc0688a2301f224dc46680930cb9017e2288a3c803702dc41d8451089202dc09f844f148e294c52d8a590a3a0d3402f8a5d147a04545118baf148a293c242801b054a2cfc10a860f07920a4c2a7411594b2296c5298a4f069a1474242825b0502065c3208a4480bf114405b8a4714b2113c52d844914a604fc08a8a23147a291c52c834d0a3a120c470844704b624443078b41032e24dc27583390aaa282402f8a54822b0d34228844f14b6112452980c70cd624dc4d08a3d000e120c5048115085504fe228813f0016277c228813f00162964228813f001629442288449089e04fc0a4800b0f3a237c46d8a5314b625bc28e815507020e0c0b78a450342105c1fe886b037e14fc17682eb05ca09c20b7c00b14a6296c28e8ba9032e06fc1728a4e82ab14740b781770392065c0d08191148905260058a46827f101c227844908a21e745288a23148e294c52d8a5913be068c28e886b0ac606fc16b8a4e827b158c39882b08227038c4d040ff94b2004452e40f18c222682071c0071411034e4b483c3143502ee2fa85db063902de005840680c7065c03140a7972a09844644027836a190c5938336804b044c5c782c7004a0834105847102fe009a031c34708e9014e1e783c280a3) (ReplayFast.packedGroup 6 0x241c09683df0d060d1c0148a59148a05c44ef81a103c6154420c8513048e296c1038031839a294a014c0250d060f7c483889d0026114422981f30ace091408d8249045204e40bb81c503de056410080ec804b00a4012803103aa088402d4031801e002c0784025801e002c4d086110016003c01880b3004a00a41958a59066223340778393010a0ab452981cb14b500c6005800f02250096005800f0052268419580250c2100a60078031005200442b0801b06da12b41ee8223045215242be8455022207c2014c00f0016004c0148a50806310e410382f1024e006c279400f88a2003a011ca9f1542073454c400f88a6113401a827b04fa09fc114889502aa003c0ae804900c2011c0118185050618a40188307043a0f242a8857100d6048c0a785bb150a29fc28e8a8680c311340aa84530026047415182210382015c045804b841e046a024ca7b08a6113401a822902aa003c562809f0b460fa409480db01ae065c0778ac9158e04f4560403f813e168c56283e914f500d62268453002600fc0268177032e0a1c3548285020608044368071025200d410a80ed028601240c7809f163e168c0c48bbb14d501260c7809f163e168c0c480d914d900d6025811b093e2422009c035002611445b080d1008100d605b8061045605340208641032e00d45108a3b12da068c313403580920184476822b029a01043458a59149e00d43208b75032e0b944b880770aa6019c27640778a9e152c04684a104ce05e422240678c36063a024c06111da08ac0a680410d1629645278641032e01240208a21147625b4313812f0bb617642d98b17161200cc47188390076267a01ac06111da08ac0a680410d1619040cb82df016e293c52c8049144228ec4b68627025e019c2ed83c90b6615441878035014601da024c041149e19040cb822b00ce0f242a8854f061e01dc2a980a3012e09ac4b88097147e04bc1738048812f0d3439384ec80cf01040b58625165e019c04b862712e207244b64097808209ac0e48a2080cf28fc0e48a3a80c3019c3208b75040208ac0308099073a152c133808d047a11140bc81c716ca026c008408d894e128c194841a80c31dec32d800b00ce19045ba8201032e018404b8bc5038a190c527809914b205d41e485190c86002c23184a305be154c0b581b901562922030c0670cb60de43bd864116ea080411580a1013a11442268b6102a220dc29683370c8607bc1cc8565048a0234166811b078e0f7414c80eb09a601840c0409d8cb6002c033809c81571894315860f0c72136427689dc8143019c32d800b0cc2027604c8a4f14b226841e4801b154e278c0da8a628133019c11585510a9e0c3c2b28567015601de11580a1083e02d400d81e10ad9019e11584f507be043c2a740138026241c1da877b00cd004e3208b75040208ac00d809d0aca05b4009845502be0f742a8830f023601ac20c81ed00ae01da009c64116ea0804115801b013a15842b381e902da15940e3804b00e20bc424f811b02ae0bfc10780d70c760efc4d0845501320094236810d03e224dc43e81d904ca00dc1e287170026220a0f4c00b003a071a0b6c01b02da002c070845a82db08ac5ba85150aa20f24527816d14a102760f485150a95012e09382ab07da19e2014c9df0052291c527823112dd00a652c89df148a0cd4014844f14b6082c529802501e100a64ef8a5906a2295c51e896f14b2277c52281a1134205740ab80010132027449b884d107e088402e82870efa012c03480290df5078e10a82490252078a0bfc23f113a2a7c0058a45089a047454c845302fe2a8211fc00b148a24fc0018a0d00eb114c03a423b816e293a11cc9df033a291211ac0b7148908ce05b80f084630d3c0ef4227869a077a10fc34d035d08660ce821914b2085410d8a5d01fe23241a383c9067618dc584862905c223cc0948bbb007a268210cc8bb12dd083e39f87f6841b0b9401340bb81f62682024c0490175082e0248416827b012409e420580922c72101c049122504ae024812a83ff0124259419b8092066a0fcc0490719031602480c483ef012448841eb8092241207cc04901f1079e024843283cb012421a41e3809216020efc0490521077602486c482db01240b641db80920eda0ebc04913a5074e024827683a3012412d41cd8092158a0e5c0490561072602481f68387012446a41bf80922d220dcc049162506de0248a42836b012435741b3809216620d7c0490579061e02481868357012459541a980922cfa0cac0490465063e0248b32830b0124582417b809212520b5c04905b5049602485408247012425d4121809212d208fc049024903de024812281b301240904093868e0aa4156819709ce024a06ac19f0c4d033602485be8163067c0b5409f8092027a012c49d0049018e5d480630ef102761868a568133293c1838a568123001c49c40199762077447a8019032901fe0248b3680f326ec03f89c7012201bc4df89b904de01e2048c041175e264a03cc07913860d445e28661138a0ce44cc4079808206bc47a811d00f101fe4dd806f008202fc4e189bf1752065c0d6847506a2264a037c041002a270c03780bf135d01be03f8451001e01bc4e3407f8082056c06a406f80de010203dc0490d210056020807b132611344de8453138a147400a84e9135d0056024804108a6)))) (q (q (ReplayFast.packedGroup 6 0x545118a3d000a004c52e841312dd005652d8a530026297451e8005031e186c05f8a590056052401240058026007c11a8005001629740de8a3c800b007c11a8015004228f45138a71007600142258a86800b001c0e78029019a00144f48a85012a24ea01dc00714fe03cc01d8197033e067454289e906ca03e430684fb1276022430e4021803e0054047801f046a004c028818f004202dc52e821b136e06ac11c8a5903fa0d940424051803e117400f8235000e18341a384410792004c02881dd06062b2a028c01f007f02dc4b74021944628e415c8a36803f010400a801f12e629c40e98a7a803f005400f8a93152a074c4bd401f8026005400f810500f6086c4f08acb07b2263200fc06f002600fa00bc10500f5005644e8015018e007c11a8021003a005c0ed8021913a004c52c8a5d147a02a44b7401f804200560468041011a0054009801f00de0e8401fc00112a201444a14015811a2a545c5889d153e004c5518a6b058a005200fc08d007e001c00f8a28807f023444e803f095d02360098235011a293c52e8a2300a228f2046c235113a004c005801d1472289c00b89b6806300c452d403f823a211404b8192800f00d401f809f000e02640c1897d08d2007e44e8453120e007c3bc408180a2263203cc07900a22b9a03cc05101f62bb2003c007011a00fc03c809d124101e601f898712fe0a6c01a844d02ba256c183840b131a004c04084d700f1027e0208034807f00d4020809f006a001c04c845307b22b24001803f03d5027e01a809f08a2116c050809908a62ad40f58197023a037a050c0350132060c44e89070ef2028425b801f820a0474052832f003d02862298034800f026400389a6813f008401a409d8006026604c8a1081370d1c0e64099816e28240208a0b00a2287c22880131432093c4cc402b81ae0f2c077802a812f1134082890702d102561b281fd012a1972048c3c903490186228800b113a291c005845100c20452047c0b7148d023622880348053073c014408b82b626ba042c3c9038502064c28237130d01e617c8893008a2614171897c80ef15cc092407192de0bbc52a40198032023a036c15b00f10176009814480af06c45dc806d008101360a9816a808f089c52c403f832e04744a1403b8a0a0662017c19f03b500ae261805e805306740c3402582520812011c77901e22684299835d068e241c4ef822d027e2954071889d14b223742208a3d148a0f7c05c8a5c8027008c22680128047008c009c0b7002600a45224023804a010401180cf011a00ea011c0130082114c06e8025005e00fc08e819700562a5c0118a9f069a2a4a01fc0dd008d00be2298041005e00fc02b4047804a004c026403f80820094341845107be01dc096835f007e07cc1c480cb03f6127c24d82cd008e02b202bc0130082171406e8025009b00ac54c897b15262a54040820c807f0e641ef8077025a2d6c026835b0b520e6c2c28550805f04e4080402b804a00a4017803f00ee00ac03889f3158e06842268453012100ae01f804100ee00bc2e28057004a0b7c5b984a7094a2aa44bf8abf06f20e940154057807e00940178085155100fe020802f004a01341148057007e036c229808b012e04b4228805d0235025e026822900ae2a3c22980db032e0094048caa9158e2b045648abf0a3a074201fc02f007d022e1ef808a807f00fc037408b87922aa456381bf157d00fe0948451007d015e5ad804d002215840dd836b089a022a017c02f0082015c046c0110ac21134038804d16b606ec1b58229011713e42a5857f0a6101c6020844d0ac200440678139004a026c5b2867f0c8616a4053854b07ae15fc2c18213087a0dd202bc041004a01c42288057019601bc0c88b17000224844a582d91281015e020845300e201341148057025a0f7c341835b1186154202bc44d005e01042298071009a114411480250116041408e88b300de015c08d83c9000e284c0698a0e8117022c0018945129a251c0db894e811729dc4b4820d141d01c62268077004a114c0388ab3155a27c4555820b156901c60b281af05ca26244b281a1025500be0208071005e0b942e28451032a07d40374085804a01dc020803b0b8a113403ec1af004e24640724077804a11441174071804a01042e2894100d70004037403b80222dcc42f809a805f00944be802f05be05cc02085c503fe2482017cb73131200bc02089810b8a0d344908037889a07dc4c1402f825a11340208347130617140fb8920805325bc0388a510052288c0128a47005e29641a681df149d00ce01980f700762682017ca4f002215840128a4714a20b9411889df173206ec42f836b147a13e409c813b042200bc2d480a70a960f242bf82cf0b0601ac133830500fa00da038c02500cf291c5278061947a0f644b74029804a291c009806114a204b45278347147a00a40cf823906262962030ca4f147a0094523853500c203fc1a381df12dd01860128a47033e0d34014c3ef12dd0096012804100e20184033807714ae28f4014819f11b225ba014c061004a01040388a4f00ee00a45288a3d14b2086419589de80ef004c012804100e22912030c06100e30094070845b00cf00a400d4061804a016e0208a228093006c22a4029804a01041048029076200d604880b7141100a61108232804b004c0058025113a) (ReplayFast.packedGroup 6 0x23fc47e898115560ba40eb85cb0ea2009c0cd83e108060c5c1d38644802b00c4004801512fa1a24171896503222dec10f89890b9e0aca00ac031001200e400a8001136a0ba400581f903fe2dda00ac011001600f40fc8a5903360054577403980620ba400881350012138401c803d0d12249c0cd8025036500f6008800b148e250400b801513c100e60188011001200e421382c9156d00e627088eb007200ee1a382b280730ba400881350d1223ac2e58027118e0d241a5819b040a06cc1e682af042e09a2018c00500122afc4bf8aa903f2075c5638347069e0acc4f94009801200be01583a8802b0014008800b08a203242298b7101d22baa004c009005e0014008895b01f6261c22780c9131500260028031002200240188011002a0aec5654015802204d401882e9003a005401c8451023a065c10189c7028e2bb200ec0050022002c00e8a50802b0014174801100762b5400a89ba807700440b7816280730014008894502de2542018c01100162a54522897b026a0ba44d78147171500be1648010805301bc4df4011800a25cc53d8a7d002229c40058a3d056a2a240098a8105d2114414a4011802200bc14d8028805f00140088a8114f60b8c0058a3d14fa1a240c889e916f62e64082810708cd00460028a7b14fa0044542834d0026239c5444011800a29ec53e802f068e0d3c00889e9151206ec42f8065079e04a44b980a305ca0132017c00514fa29ec0178a7f03ee239c0d4893b01222a22017c00b089a28f2016c00100d900ae05b800514f6293c020810501ae006c0948ac500d226e2014c00514fa29c44b98a8103f22a12012c5b50071008e00284570091008605f8046803b05bc52e400f800a01040078950802b086c021400992fe26040b7898c800f02fc0204005816e001c0048005002a28f452a8443082a08d2003c015134200745228001126e001c4ef8095002a0074522800514aa002451e81310162296200ec015147a001452a84150013007400a81090016277c0108a47000a29540048a5906a623ac527400982120184004402182120084011800b1752065c3bc8347004a00540058112804b005444e8a5911ba00c2011c0150212002c01189a080430424005801513420084011c00d0c21008600a81090016227452c8a45003a277c0118a530342009452d401d8212241c0058067002b1144004c009089a05c401d8015000a01c452a40158016001409b4009800a00ac44e8015016e002400e8a5514b2018c02e8a5c803b0054229802b00121de41a38ba9032e227401080050056227400a84530306022c0048779068e2ea40cb8029003a07340168ae4803b0074002802b113a2ba403d8ae2805b007409a802b113a00540048ba9032e1de41a38453005206643078087039a01745784029800a2b5c56d847500ba2b7a00fc11f042a0eaa004c015003a00b400a801d000a2b845188985030a242c58485dd00110076002802b113a2d4c5408a8314fe2a1400f8a3d0016007445e8a2713d22cbc4a9401f913a2a140028a8108a62a1c28e88bd00be1814077845f055a00a40204015800a00ac44e801514d62d4c5408a8314fe2a140cc8b2f0c0a007c51e845300822a1c28e805f08be03bc156802981ae0c84153401f80160074513895713d10056002802b113a005454d8ae3003e2954005802f1461007e0028015153600ac0038041158626fc0148078802b0014015889d002a2a7456c8ae900a20374229803d00822bac5768243033214744db86050c1e007a028ca570332002c00e8b2f14661bdc4fd4015802a014400580718176293a028c02b113a005411a845b00a2038452c405183322cbc24b4015805622740288a9915b6001c229818515ba1a9c00a802915bd01462628051000e00a444e84530332181402080710252035c06d80ef032e11844db814b15e101c60c28b0907d2081410d89c680a3131444e8a9f008205fc55188e10aaa079430286b5084500b620a845a805701c4028802b000a022c03b8453005a2ab45578ab1156a053c08b805d156d00b6038807708a60144015808b000a00b44c18987130a262c0a7811700e900b6038807700a200140428ae1026a0bbc02e8aed005a22e4574408580e201dc015808b00a2001403d8ad700ba00142298ae515ce00b4571819904da183c0a4407b826a01a203bc02b011601440028a9b152625ec54e80af153101d602e898c80e3014405b8005011e294c52b8a55098a25bc038813502f619c40be823a80a300ac0458b6f14e229fc5418005150200ac535897305de0174544802d031a2a12015c02b016e00f4085800500a22a04538827314f501460c28b09021600140288aaf15860f644c24051829e03ec3ea897e807b00145418ae114ae114c57580e7158900ae0158a8315da270410d803b0082000400b894a807702dc52b402b800a061421d802b15122d4c53f89a716de269c0028a8108a62a1c2b98117007a0482015c02b000a06142058b09137e0c544ad402b800a2b9c4e380fb159500a603a8040804b026c3bc401f812613aa00ac555043601da004c6270cde079a002c005002a060c004808a802b005400f8040804304ac4c4401f800a007c1128b5e803f00140c58bb10c8607bc06b4015802a001446e8034802b001400a844914ae296c51e801314ba08ec06189a0802b)) (q (ReplayFast.packedGroup 5 0x35431386310469001e29a8001016e016c0208003147a04bc270800713be0cac3008a5505be04cc01280c4800f000405b8041000e004c52a4007800e000402080b7147a110c02d40078002010405b8a3d046a105402d40038002010401f40018002000c4bd897f002202040078003800a0004005896f000625f400a898d13020ad44bf4003800a0004005896f08a6262c4c0800312ca2d3c02b896900fe2622001c005001600044b78019124226041a78036800300140048001001a000c55f8a9705ca00644a281ff0919000e0068009000e005c015894300062a5200bc00d00020b9400b8019003a087c00d401d801a005c00082e5000e007c0ff801c803f007c006801708a600041728007004227f450089ff02ce19844ec4021802e0004172800d035a07fc10f83d315b5007e00680170032000417280070022014c18c8625161e006c14f801d13fa2b6c08388b4803b015c193401b817e253200bc00105ca002400780831545001e00080090022005c17280fd000e003c5514007802e013c0068007089a0014006801900020b9403e401780020d3c006802b128607dc5c0400d800a0004004800b149e294401082348003002c00080f1000a002c0008009046a291c5288a4f001a005c15a8a5d121a00d200bc00b0046294a000c00500120044017801700022a5c2288453153a2a844d7801305ba2a8a00bc02f002e00640168940802f11340368015003202f40028017017e006404182df054e0aac1dd82d1175e0dda00bc00500da00640b04015800a02fc2298bb100222ebc5b0877b003607bc0e280d7025204e4039856d030a2c2400f4003800627cc5a78a108013060c00a801d002e00ac0044017802a00740c1800100220024226810508a204742e28017025204e410d84ff00522784576806f028e0b7c06082aa803b060c000800b149e291c009801c802b002c013802914ba002c0138a4f002a089c52c82e5002204641e7821b1646277a014c183001d009e0c18009005604142e282e50252009c0c282ad0b62255200ac005001629440c180010022002422885c515a204a410280690436004c4ea400f80260002004c00900d60002004c005000200444a1893f128a00244a0816f001d00264a1800505ca251410f894d010606bc0d38950800300140048a9b159e26140058a551586004400a82df008a0a9c155816f077605045738029006200044a480170582114c10a804a8063002c00480f4802b00240058a55005200542288ae0802b002c52a8ac3002200040a38b251291002600280090062005454b897b15261a240fc81d713de00ec54f40158062002400a80050022) (q (ReplayFast.packedGroup 1 0xb9402c81850b622c240194005800a02dc0008041000e297402a8a50800f000405b8041000e296400080b700b601040018a3d025e06641028b2f042a) (ReplayFast.packedGroup 0 0x10082000c05b805b147a04bc0028a47005e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19505 : (runProg 6 (evenMask 217) (s19505,get4 s19505 0) p19505).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  intro h3 h9 h35 h50 h51 h57 h66 h73 h77 h99 h115
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u69 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81) u97 97)
  have u70 := (R u77 (R u69 (R u65 Z225 65) 69) 77)
  have u71 := (R u77 (R u69 (R u65 Z231 65) 69) 77)
  have u85 := (R u77 (R u69 (R u65 Z237 65) 69) 77)
  have u101 := (R u77 (R u69 (R u65 Z238 65) 69) 77)
  have good : Claims4 f s19505 := ⟨⟨⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z5361,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨(R u96 Z1440 96),(R (R Z7264 u35 35) u99 99),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u48 Z2402 48),Z3564⟩,⟨⟨Z590,Z5760,Z590,Z590⟩,⟨(R u96 Z1646 96),(R (R (R Z7655 u35 35) u85 85) u99 99),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u49 Z2698 49),Z3829⟩,⟨⟨Z1016,(R (R Z6584 u35 35) u99 99),Z1016,Z1016⟩,Z1977,Z2999,Z4846⟩,⟨⟨Z1250,(R (R (R Z7002 u35 35) u70 70) u99 99),Z1250,Z1250⟩,Z2192,Z3251,Z5109⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5404,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1499,Z7491,Z1499,Z1499⟩,(R u48 Z2456 48),Z3656⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z5833,(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z7703 u35 35) u99 99),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,(R (R Z2781 u114 114) u117 117),Z3863⟩,⟨⟨(R Z1064 u17 17),(R (R (R Z6722 u35 35) u70 70) u99 99),(R Z1064 u17 17),(R Z1064 u17 17)⟩,(R u48 Z2050 48),Z3078,Z4887⟩,⟨⟨Z1317,(R (R (R Z7098 u35 35) u71 71) u99 99),Z1317,Z1317⟩,(R u48 Z2247 48),Z3326,Z5166⟩⟩,⟨⟨⟨Z353,Z5530,Z353,Z353⟩,⟨(R u96 Z1558 96),(R Z7576 u85 85),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2483 112),Z3708⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R (R Z6133 u35 35) u71 71) u99 99),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1857,(R (R (R Z7770 u35 35) u99 99) u101 101),Z1857,Z1857⟩,(R Z2837 u117 117),Z3884⟩,⟨⟨(R Z1147 u70 70),(R (R Z6839 u35 35) u99 99),(R Z1147 u70 70),(R Z1147 u70 70)⟩,(R (R (R Z2133 u73 73) u97 97) u121 121),(R Z3127 u57 57),Z4975⟩,⟨⟨Z1356,(R (R (R Z7141 u35 35) u71 71) u99 99),Z1356,Z1356⟩,(R u112 Z2285 112),Z3434,Z5200⟩⟩,⟨⟨⟨(R (R Z507 u66 66) u73 73),Z5586,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u96 Z1602 96),Z7612,(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R (R Z2650 u50 50) u51 51),Z3771⟩,⟨⟨(R u3 Z942 3),Z6422,(R u3 Z942 3),(R u3 Z942 3)⟩,⟨Z1927,(R (R Z7787 u35 35) u99 99),Z1927,Z1927⟩,Z2946,Z4766⟩,⟨⟨(R u32 Z1206 32),(R (R Z6898 u70 70) u71 71),(R u32 Z1206 32),(R u32 Z1206 32)⟩,Z2170,Z3189,Z5066⟩,⟨⟨Z1402,Z7220,Z1402,Z1402⟩,(R u48 Z2349 48),Z3501,Z5292⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z5378,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u96 Z1450 96),(R (R Z7323 u35 35) u99 99),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2407 48),Z3613⟩,⟨⟨Z605,Z5770,Z605,Z605⟩,⟨(R u96 Z1650 96),(R (R (R Z7659 u35 35) u85 85) u99 99),(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z2748,Z3842⟩,⟨⟨Z1023,(R Z6612 u101 101),Z1023,Z1023⟩,(R Z2002 u35 35),(R (R Z3023 u51 51) u57 57),Z4861⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z7006 u35 35) u70 70) u99 99),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,Z2219,Z3262,Z5132⟩⟩,⟨⟨⟨Z261,Z5414,Z261,Z261⟩,⟨(R u77 Z1508 77),(R (R Z7513 u35 35) u99 99),(R u77 Z1508 77),(R u77 Z1508 77)⟩,(R u48 Z2469 48),Z3665⟩,⟨⟨(R u77 Z704 77),Z5862,(R u77 Z704 77),(R u77 Z704 77)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z7733 u35 35) u99 99) u101 101),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,(R Z2786 u114 114),Z3870⟩,⟨⟨Z1095,(R Z6747 u71 71),Z1095,Z1095⟩,(R u112 Z2070 112),Z3092,Z4914⟩,⟨⟨Z1335,(R (R (R Z7110 u71 71) u85 85) u101 101),Z1335,Z1335⟩,(R u48 Z2254 48),Z3335,Z5173⟩⟩,⟨⟨⟨(R (R Z401 u70 70) u71 71),Z5549,(R (R Z401 u70 70) u71 71),(R (R Z401 u70 70) u71 71)⟩,⟨(R u32 Z1573 32),Z7590,(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u115 (R u113 Z2602 113) 115),Z3738⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z6212,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R Z1865 u99 99),(R (R (R Z7774 u35 35) u99 99) u101 101),(R Z1865 u99 99),(R Z1865 u99 99)⟩,Z2865,Z4734⟩,⟨⟨Z1160,(R (R Z6851 u35 35) u99 99),Z1160,Z1160⟩,Z2138,(R (R Z3152 u117 117) u121 121),Z5001⟩,⟨⟨Z1360,(R (R Z7147 u71 71) u101 101),Z1360,Z1360⟩,Z2295,Z3451,Z5206⟩⟩,⟨⟨⟨Z518,Z5670,Z518,Z518⟩,⟨(R u96 Z1607 96),Z7628,(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u115 Z2662 115),Z3794⟩,⟨⟨(R u115 Z971 115),(R Z6472 u85 85),(R u115 Z971 115),(R u115 Z971 115)⟩,⟨Z1934,(R (R Z7791 u35 35) u99 99),Z1934,Z1934⟩,Z2965,Z4782⟩,⟨⟨(R u32 Z1219 32),(R (R (R Z6923 u35 35) u70 70) u99 99),(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2177,Z3206,Z5072⟩,⟨⟨Z1408,(R (R (R Z7229 u35 35) u85 85) u99 99),Z1408,Z1408⟩,(R u48 Z2362 48),Z3512,Z5302⟩⟩⟩,⟨⟨⟨⟨Z158,Z5391,Z158,Z158⟩,⟨(R u96 Z1457 96),(R (R (R Z7362 u35 35) u99 99) u101 101),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2411 48),Z3617⟩,⟨⟨Z617,Z5784,Z617,Z617⟩,⟨(R u96 Z1654 96),(R Z7684 u85 85),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R Z2755 u50 50),Z3852⟩,⟨⟨Z1030,Z6676,Z1030,Z1030⟩,(R (R (R Z2029 u71 71) u99 99) u101 101),(R u115 Z3034 115),Z4869⟩,⟨⟨(R (R (R Z1304 u73 73) u81 81) u121 121),(R Z7035 u70 70),(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,Z2231,(R u48 (R u32 Z3283 32) 48),Z5149⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z5453,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u32 Z1532 32),(R (R Z7534 u35 35) u99 99),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2474 112),Z3680⟩,⟨⟨(R u77 Z762 77),Z6008,(R u77 Z762 77),(R u77 Z762 77)⟩,⟨Z1832,(R (R Z7737 u35 35) u99 99),Z1832,Z1832⟩,Z2797,Z3876⟩,⟨⟨Z1102,Z6760,Z1102,Z1102⟩,(R u112 Z2076 112),Z3103,Z4923⟩,⟨⟨Z1343,(R (R Z7120 u71 71) u101 101),Z1343,Z1343⟩,(R u48 Z2261 48),Z3375,Z5181⟩⟩,⟨⟨⟨Z471,Z5564,Z471,Z471⟩,⟨(R u32 Z1578 32),(R (R Z7598 u35 35) u99 99),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u115 (R u113 Z2614 113) 115),Z3760⟩,⟨⟨Z920,(R (R Z6367 u35 35) u99 99),Z920,Z920⟩,⟨(R Z1869 u99 99),(R (R Z7778 u35 35) u99 99),(R Z1869 u99 99),(R Z1869 u99 99)⟩,Z2878,Z4744⟩,⟨⟨Z1167,(R (R Z6855 u35 35) u99 99),Z1167,Z1167⟩,Z2146,(R (R Z3157 u117 117) u121 121),Z5028⟩,⟨⟨Z1376,(R (R Z7151 u71 71) u101 101),Z1376,Z1376⟩,(R Z2318 u13 13),Z3463,Z5250⟩⟩,⟨⟨⟨Z545,Z5689,Z545,Z545⟩,⟨(R u32 Z1636 32),(R (R (R Z7643 u35 35) u85 85) u99 99),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R Z2680 u114 114),Z3816⟩,⟨⟨Z992,(R (R Z6535 u35 35) u99 99),Z992,Z992⟩,⟨Z1962,(R (R Z7796 u35 35) u99 99),Z1962,Z1962⟩,(R (R Z2971 u50 50) u57 57),Z4795⟩,⟨⟨(R u96 Z1235 96),(R Z6964 u70 70),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2182,Z3211,Z5081⟩,⟨⟨(R u32 Z1418 32),(R (R Z7248 u35 35) u99 99),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u112 Z2377 112),Z3521,Z5330⟩⟩⟩,⟨⟨⟨⟨Z185,Z5397,Z185,Z185⟩,⟨Z1477,(R (R Z7366 u35 35) u99 99),Z1477,Z1477⟩,(R u112 Z2433 112),Z3639⟩,⟨⟨(R u77 (R u69 Z658 69) 77),Z5813,(R u77 (R u69 Z658 69) 77),(R u77 (R u69 Z658 69) 77)⟩,⟨(R u96 Z1658 96),(R (R Z7699 u35 35) u99 99),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2774,Z3859⟩,⟨⟨Z1039,Z6704,Z1039,Z1039⟩,(R u48 Z2038 48),(R u115 Z3045 115),Z4880⟩,⟨⟨Z1309,(R (R (R Z7059 u35 35) u71 71) u99 99),Z1309,Z1309⟩,(R Z2239 u99 99),(R u112 (R u96 Z3309 96) 112),Z5155⟩⟩,⟨⟨⟨Z309,Z5487,Z309,Z309⟩,⟨(R u96 Z1547 96),(R (R Z7538 u35 35) u99 99),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2478 112),Z3703⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z6072 u70 70) u101 101),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1840 u35 35),(R Z7747 u101 101),(R Z1840 u35 35),(R Z1840 u35 35)⟩,(R Z2810 u51 51),Z3880⟩,⟨⟨Z1134,Z6811,Z1134,Z1134⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3109,Z4946⟩,⟨⟨Z1351,(R (R (R (R Z7137 u35 35) u71 71) u99 99) u101 101),Z1351,Z1351⟩,(R u112 Z2275 112),Z3395,Z5192⟩⟩,⟨⟨⟨Z498,Z5571,Z498,Z498⟩,⟨(R u32 Z1582 32),(R (R Z7602 u35 35) u99 99),(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2645,Z3764⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z6411,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R Z7783 u35 35) u99 99),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,Z2888,Z4752⟩,⟨⟨(R (R Z1198 u71 71) u85 85),(R (R Z6891 u70 70) u71 71),(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,Z2164,Z3179,Z5049⟩,⟨⟨Z1398,(R (R Z7179 u35 35) u99 99),Z1398,Z1398⟩,Z2333,Z3491,Z5273⟩⟩,⟨⟨⟨(R (R Z562 u67 67) u73 73),Z5703,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1642 32),(R Z7651 u85 85),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u49 Z2688 49),Z3823⟩,⟨⟨Z1005,Z6560,Z1005,Z1005⟩,(R (R Z1973 u70 70) u101 101),(R (R Z2994 u114 114) u121 121),Z4816⟩,⟨⟨(R u96 Z1242 96),(R (R Z6981 u70 70) u85 85),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2186,Z3235,Z5095⟩,⟨⟨(R u32 Z1426 32),(R (R Z7260 u35 35) u99 99),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2388 112),Z3553,Z5353⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z5362,(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,⟨(R u96 Z1444 96),(R Z7269 u101 101),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2403 48),Z3575⟩,⟨⟨Z591,Z5762,Z591,Z591⟩,⟨(R u96 Z1647 96),(R (R (R Z7656 u35 35) u85 85) u99 99),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u49 Z2699 49),Z3830⟩,⟨⟨Z1017,(R (R Z6588 u35 35) u99 99),Z1017,Z1017⟩,Z1980,Z3018,Z4847⟩,⟨⟨Z1254,(R (R (R Z7003 u35 35) u70 70) u99 99),Z1254,Z1254⟩,Z2201,Z3252,Z5111⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5406,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u77 Z1502 77),(R (R Z7492 u35 35) u99 99),(R u77 Z1502 77),(R u77 Z1502 77)⟩,(R u48 Z2460 48),Z3658⟩,⟨⟨Z671,Z5841,Z671,Z671⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z7704 u35 35) u99 99),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,(R (R Z2782 u114 114) u117 117),Z3866⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R Z6731 u71 71),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,(R u112 Z2058 112),Z3080,Z4899⟩,⟨⟨Z1327,(R Z7103 u71 71),Z1327,Z1327⟩,(R u48 Z2248 48),Z3328,Z5168⟩⟩,⟨⟨⟨Z354,Z5534,Z354,Z354⟩,⟨(R u96 Z1559 96),Z7578,(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2484 112),Z3719⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R (R Z6134 u35 35) u71 71) u99 99),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1858,(R (R (R Z7771 u35 35) u99 99) u101 101),Z1858,Z1858⟩,Z2840,Z3885⟩,⟨⟨Z1148,(R (R (R Z6848 u35 35) u99 99) u101 101),Z1148,Z1148⟩,(R (R (R Z2134 u73 73) u97 97) u121 121),(R Z3130 u57 57),Z4977⟩,⟨⟨Z1357,(R (R (R Z7142 u35 35) u71 71) u99 99),Z1357,Z1357⟩,(R u112 Z2286 112),Z3436,Z5201⟩⟩,⟨⟨⟨(R (R Z509 u66 66) u73 73),Z5597,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u96 Z1603 96),Z7614,(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R (R Z2651 u50 50) u51 51),Z3773⟩,⟨⟨(R u3 Z944 3),Z6424,(R u3 Z944 3),(R u3 Z944 3)⟩,⟨Z1930,(R (R Z7788 u35 35) u99 99),Z1930,Z1930⟩,Z2958,Z4767⟩,⟨⟨(R u32 Z1210 32),(R (R Z6899 u70 70) u71 71),(R u32 Z1210 32),(R u32 Z1210 32)⟩,Z2171,Z3191,Z5067⟩,⟨⟨Z1403,Z7223,Z1403,Z1403⟩,(R u48 Z2351 48),Z3503,Z5296⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z5380,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨(R u96 Z1451 96),(R (R (R Z7334 u35 35) u85 85) u99 99),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2408 48),Z3614⟩,⟨⟨Z606,Z5772,Z606,Z606⟩,⟨(R u96 Z1651 96),(R (R Z7660 u85 85) u101 101),(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z2749,Z3847⟩,⟨⟨Z1027,(R Z6616 u101 101),Z1027,Z1027⟩,(R (R (R Z2025 u71 71) u99 99) u101 101),(R (R Z3025 u51 51) u57 57),Z4862⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z7007 u35 35) u70 70) u99 99),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,Z2225,Z3264,Z5134⟩⟩,⟨⟨⟨Z262,Z5417,Z262,Z262⟩,⟨(R u77 Z1511 77),(R (R Z7522 u35 35) u99 99),(R u77 Z1511 77),(R u77 Z1511 77)⟩,(R u48 Z2471 48),Z3666⟩,⟨⟨(R Z723 u70 70),Z5871,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R Z7734 u35 35) u99 99),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,Z2787,Z3873⟩,⟨⟨Z1098,(R Z6752 u85 85),Z1098,Z1098⟩,(R u112 Z2071 112),Z3099,Z4915⟩,⟨⟨Z1338,(R (R Z7114 u71 71) u85 85),Z1338,Z1338⟩,(R u48 Z2255 48),Z3337,Z5174⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u71 71),Z5558,(R (R Z403 u70 70) u71 71),(R (R Z403 u70 70) u71 71)⟩,⟨(R u32 Z1574 32),Z7591,(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u115 (R u113 Z2603 113) 115),Z3756⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z6216,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R Z1866 u99 99),(R (R (R Z7775 u35 35) u99 99) u101 101),(R Z1866 u99 99),(R Z1866 u99 99)⟩,Z2866,Z4737⟩,⟨⟨Z1161,(R (R Z6852 u35 35) u99 99),Z1161,Z1161⟩,Z2141,(R (R Z3153 u117 117) u121 121),Z5014⟩,⟨⟨Z1373,(R (R Z7148 u71 71) u101 101),Z1373,Z1373⟩,Z2300,Z3452,Z5225⟩⟩,⟨⟨⟨Z519,Z5671,Z519,Z519⟩,⟨(R u96 Z1608 96),(R (R (R Z7634 u35 35) u85 85) u99 99),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u115 Z2663 115),Z3799⟩,⟨⟨(R u115 Z980 115),(R Z6476 u85 85),(R u115 Z980 115),(R u115 Z980 115)⟩,⟨Z1937,(R (R Z7792 u35 35) u99 99),Z1937,Z1937⟩,(R (R Z2967 u50 50) u57 57),Z4789⟩,⟨⟨(R u32 Z1221 32),(R (R (R Z6950 u35 35) u70 70) u99 99),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2178,Z3207,Z5076⟩,⟨⟨Z1409,(R Z7231 u85 85),Z1409,Z1409⟩,(R u48 Z2364 48),Z3515,Z5308⟩⟩⟩,⟨⟨⟨⟨Z159,Z5393,Z159,Z159⟩,⟨(R u96 Z1458 96),(R (R Z7363 u35 35) u99 99),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2428 112),Z3619⟩,⟨⟨(R u77 (R u69 Z646 69) 77),Z5792,(R u77 (R u69 Z646 69) 77),(R u77 (R u69 Z646 69) 77)⟩,⟨(R u96 Z1655 96),(R (R Z7688 u35 35) u99 99),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R Z2756 u50 50),Z3854⟩,⟨⟨Z1031,Z6680,Z1031,Z1031⟩,Z2030,(R u115 Z3042 115),Z4875⟩,⟨⟨(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z7044 u35 35) u71 71) u99 99),(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,Z2234,(R u48 (R u32 Z3284 32) 48),Z5150⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5473,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1534 32),(R (R Z7535 u35 35) u99 99),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2475 112),Z3684⟩,⟨⟨(R u77 Z763 77),Z6012,(R u77 Z763 77),(R u77 Z763 77)⟩,⟨Z1834,(R (R Z7738 u35 35) u99 99),Z1834,Z1834⟩,Z2807,Z3877⟩,⟨⟨Z1104,(R (R Z6770 u35 35) u99 99),Z1104,Z1104⟩,Z2079,Z3104,Z4929⟩,⟨⟨Z1347,(R Z7121 u71 71),Z1347,Z1347⟩,(R u112 Z2269 112),Z3378,Z5182⟩⟩,⟨⟨⟨Z472,Z5565,Z472,Z472⟩,⟨(R u32 Z1579 32),(R (R Z7599 u35 35) u99 99),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u115 (R u113 Z2616 113) 115),Z3761⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R (R Z6368 u35 35) u99 99),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1870,(R (R Z7779 u35 35) u99 99),Z1870,Z1870⟩,Z2882,Z4745⟩,⟨⟨Z1168,Z6878,Z1168,Z1168⟩,Z2156,Z3158,Z5032⟩,⟨⟨Z1385,(R Z7154 u71 71),Z1385,Z1385⟩,(R Z2319 u13 13),Z3465,Z5256⟩⟩,⟨⟨⟨Z557,Z5691,Z557,Z557⟩,⟨(R u32 Z1638 32),(R (R Z7644 u85 85) u101 101),(R u32 Z1638 32),(R u32 Z1638 32)⟩,(R u49 Z2682 49),Z3820⟩,⟨⟨Z993,(R (R Z6536 u35 35) u99 99),Z993,Z993⟩,⟨Z1967,(R Z7802 u101 101),Z1967,Z1967⟩,Z2988,Z4797⟩,⟨⟨(R u96 Z1236 96),(R (R (R (R Z6973 u35 35) u70 70) u85 85) u99 99),(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2183,Z3222,Z5082⟩,⟨⟨(R u32 Z1419 32),(R (R (R Z7257 u35 35) u99 99) u101 101),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 Z2385 112),Z3522,Z5333⟩⟩⟩,⟨⟨⟨⟨Z186,Z5399,Z186,Z186⟩,⟨Z1484,(R (R Z7367 u35 35) u99 99),Z1484,Z1484⟩,(R u112 Z2434 112),Z3641⟩,⟨⟨(R u77 (R u69 Z659 69) 77),Z5815,(R u77 (R u69 Z659 69) 77),(R u77 (R u69 Z659 69) 77)⟩,⟨Z1712,(R (R Z7700 u35 35) u99 99),Z1712,Z1712⟩,Z2775,Z3860⟩,⟨⟨Z1040,Z6708,Z1040,Z1040⟩,(R u48 Z2039 48),Z3052,Z4881⟩,⟨⟨Z1311,(R (R (R Z7086 u35 35) u71 71) u99 99),Z1311,Z1311⟩,(R Z2240 u99 99),(R u112 (R u96 Z3310 96) 112),Z5158⟩⟩,⟨⟨⟨Z310,Z5505,Z310,Z310⟩,⟨(R u96 Z1549 96),(R Z7568 u85 85),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2479 112),Z3704⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6084 u70 70),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1843 u35 35),Z7748,(R Z1843 u35 35),(R Z1843 u35 35)⟩,(R Z2813 u51 51),Z3881⟩,⟨⟨Z1139,(R (R (R Z6820 u35 35) u85 85) u99 99),Z1139,Z1139⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3115,Z4948⟩,⟨⟨Z1353,(R (R (R Z7138 u35 35) u71 71) u99 99),Z1353,Z1353⟩,(R u112 Z2279 112),Z3397,Z5194⟩⟩,⟨⟨⟨Z501,Z5575,Z501,Z501⟩,⟨(R u96 Z1599 96),(R (R Z7603 u35 35) u99 99),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2646,Z3765⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R (R Z6413 u35 35) u99 99),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R Z7784 u35 35) u99 99),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,Z2890,Z4758⟩,⟨⟨(R Z1199 u71 71),(R (R (R (R Z6892 u35 35) u70 70) u71 71) u99 99),(R Z1199 u71 71),(R Z1199 u71 71)⟩,Z2166,Z3181,Z5052⟩,⟨⟨Z1399,(R (R Z7206 u35 35) u99 99),Z1399,Z1399⟩,(R u77 Z2334 77),Z3495,Z5286⟩⟩,⟨⟨⟨(R Z563 u67 67),Z5704,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1643 96),(R (R (R (R Z7652 u35 35) u85 85) u99 99) u101 101),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u49 Z2692 49),Z3826⟩,⟨⟨Z1009,Z6568,Z1009,Z1009⟩,(R (R Z1974 u70 70) u101 101),(R (R Z2996 u114 114) u121 121),Z4818⟩,⟨⟨(R u96 Z1244 96),(R (R (R Z6983 u35 35) u70 70) u99 99),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2187,Z3236,Z5101⟩,⟨⟨(R u32 Z1430 32),(R (R Z7261 u35 35) u99 99),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2389 112),Z3559,Z5356⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z5374,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨(R u96 Z1445 96),Z7279,(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u48 Z2404 48),Z3579⟩,⟨⟨Z593,Z5764,Z593,Z593⟩,⟨(R u96 Z1648 96),(R (R (R Z7657 u35 35) u85 85) u99 99),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u49 Z2700 49),Z3831⟩,⟨⟨Z1018,(R (R Z6592 u35 35) u99 99),Z1018,Z1018⟩,Z1991,(R (R Z3020 u51 51) u57 57),Z4848⟩,⟨⟨Z1255,(R (R (R Z7004 u35 35) u70 70) u99 99),Z1255,Z1255⟩,Z2205,Z3253,Z5113⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5407,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u77 Z1504 77),Z7494,(R u77 Z1504 77),(R u77 Z1504 77)⟩,(R u48 Z2465 48),Z3661⟩,⟨⟨(R Z694 u13 13),Z5848,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨Z1749,(R Z7711 u101 101),Z1749,Z1749⟩,(R (R Z2783 u114 114) u117 117),Z3868⟩,⟨⟨(R (R Z1067 u5 5) u17 17),(R (R (R Z6739 u35 35) u71 71) u99 99),(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,(R u112 Z2061 112),Z3081,Z4904⟩,⟨⟨Z1329,(R Z7105 u71 71),Z1329,Z1329⟩,(R u48 Z2249 48),Z3331,Z5170⟩⟩,⟨⟨⟨Z378,Z5543,Z378,Z378⟩,⟨(R u96 Z1561 96),(R (R Z7579 u35 35) u99 99),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u112 Z2487 112),Z3733⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R (R Z6136 u35 35) u71 71) u99 99),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1859,(R (R (R Z7772 u35 35) u99 99) u101 101),Z1859,Z1859⟩,Z2841,Z3886⟩,⟨⟨Z1151,(R (R Z6849 u35 35) u99 99),Z1151,Z1151⟩,(R (R (R Z2135 u73 73) u97 97) u121 121),Z3134,Z4998⟩,⟨⟨Z1358,(R (R (R Z7143 u35 35) u71 71) u99 99),Z1358,Z1358⟩,(R u112 Z2287 112),Z3437,Z5202⟩⟩,⟨⟨⟨(R (R Z510 u66 66) u73 73),Z5624,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u96 Z1604 96),Z7615,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R (R Z2652 u50 50) u51 51),Z3774⟩,⟨⟨(R u3 Z953 3),Z6440,(R u3 Z953 3),(R u3 Z953 3)⟩,⟨Z1931,(R (R Z7789 u35 35) u99 99),Z1931,Z1931⟩,Z2959,Z4768⟩,⟨⟨(R u32 Z1216 32),(R (R (R Z6908 u35 35) u70 70) u99 99),(R u32 Z1216 32),(R u32 Z1216 32)⟩,Z2172,Z3192,Z5069⟩,⟨⟨Z1405,Z7224,Z1405,Z1405⟩,(R u48 Z2360 48),Z3509,Z5299⟩⟩⟩,⟨⟨⟨⟨Z141,Z5389,Z141,Z141⟩,⟨(R u96 Z1452 96),(R (R Z7344 u35 35) u99 99),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2409 48),Z3615⟩,⟨⟨Z612,Z5775,Z612,Z612⟩,⟨(R u96 Z1652 96),(R Z7670 u85 85),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2750,Z3848⟩,⟨⟨Z1028,Z6656,Z1028,Z1028⟩,(R (R (R Z2026 u71 71) u99 99) u101 101),(R u115 Z3030 115),Z4864⟩,⟨⟨Z1281,(R (R (R Z7008 u35 35) u70 70) u99 99),Z1281,Z1281⟩,Z2227,(R u48 (R u32 Z3274 32) 48),Z5136⟩⟩,⟨⟨⟨Z263,Z5423,Z263,Z263⟩,⟨(R u32 Z1520 32),(R (R (R Z7531 u35 35) u99 99) u101 101),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u112 Z2472 112),Z3668⟩,⟨⟨(R Z747 u13 13),Z5964,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨Z1818,(R (R Z7735 u35 35) u99 99),Z1818,Z1818⟩,Z2795,Z3874⟩,⟨⟨Z1099,(R (R Z6755 u35 35) u99 99),Z1099,Z1099⟩,(R u112 Z2073 112),Z3100,Z4917⟩,⟨⟨Z1341,(R (R Z7117 u71 71) u85 85),Z1341,Z1341⟩,(R u48 Z2259 48),Z3339,Z5177⟩⟩,⟨⟨⟨(R Z405 u70 70),Z5559,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u32 Z1576 32),Z7594,(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u115 (R u113 Z2605 113) 115),Z3758⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R (R Z6258 u35 35) u99 99),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R Z1867 u99 99),(R (R Z7776 u35 35) u99 99),(R Z1867 u99 99),(R Z1867 u99 99)⟩,Z2870,Z4741⟩,⟨⟨Z1163,(R (R Z6853 u35 35) u99 99),Z1163,Z1163⟩,Z2144,(R Z3155 u117 117),Z5017⟩,⟨⟨Z1374,(R (R Z7149 u71 71) u101 101),Z1374,Z1374⟩,Z2306,Z3456,Z5233⟩⟩,⟨⟨⟨Z522,Z5679,Z522,Z522⟩,⟨(R u32 Z1630 32),(R (R Z7635 u85 85) u101 101),(R u32 Z1630 32),(R u32 Z1630 32)⟩,(R u115 Z2664 115),Z3810⟩,⟨⟨(R (R Z983 u67 67) u81 81),(R (R Z6498 u35 35) u99 99),(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1942,(R (R Z7793 u35 35) u99 99),Z1942,Z1942⟩,(R (R Z2968 u50 50) u57 57),Z4791⟩,⟨⟨(R u96 Z1229 96),(R Z6961 u70 70),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2179,Z3208,Z5078⟩,⟨⟨Z1411,(R Z7235 u85 85),Z1411,Z1411⟩,(R u112 Z2375 112),Z3517,Z5312⟩⟩⟩,⟨⟨⟨⟨Z160,Z5395,Z160,Z160⟩,⟨Z1466,(R (R Z7364 u35 35) u99 99),Z1466,Z1466⟩,(R u112 Z2429 112),Z3620⟩,⟨⟨(R u77 (R u69 Z653 69) 77),Z5794,(R u77 (R u69 Z653 69) 77),(R u77 (R u69 Z653 69) 77)⟩,⟨(R u96 Z1656 96),(R (R (R Z7697 u35 35) u99 99) u101 101),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R Z2757 u50 50),Z3855⟩,⟨⟨Z1037,Z6688,Z1037,Z1037⟩,(R u48 Z2032 48),(R u115 Z3043 115),Z4876⟩,⟨⟨(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R Z7045 u71 71) u101 101),(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,(R Z2236 u99 99),(R u112 (R u96 Z3300 96) 112),Z5151⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5480,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1535 32),(R (R Z7536 u35 35) u99 99),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2476 112),Z3697⟩,⟨⟨(R Z775 u71 71),Z6020,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨Z1838,(R (R Z7739 u35 35) u99 99),Z1838,Z1838⟩,(R Z2808 u51 51),Z3878⟩,⟨⟨Z1105,(R (R Z6797 u35 35) u99 99),Z1105,Z1105⟩,Z2083,Z3105,Z4935⟩,⟨⟨Z1348,(R (R (R Z7128 u35 35) u71 71) u99 99),Z1348,Z1348⟩,(R u112 Z2273 112),Z3380,Z5188⟩⟩,⟨⟨⟨(R (R Z483 u2 2) u9 9),Z5568,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1580 32),(R (R Z7600 u35 35) u99 99),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u115 (R Z2626 u99 99) 115),Z3762⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z6384,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1873,(R (R Z7781 u35 35) u99 99),Z1873,Z1873⟩,Z2885,Z4747⟩,⟨⟨(R (R Z1195 u71 71) u85 85),(R (R Z6888 u70 70) u71 71),(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,Z2159,Z3163,Z5043⟩,⟨⟨Z1388,(R Z7157 u71 71),Z1388,Z1388⟩,Z2327,Z3467,Z5269⟩⟩,⟨⟨⟨(R (R Z559 u67 67) u73 73),Z5692,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1639 32),(R Z7645 u85 85),(R u32 Z1639 32),(R u32 Z1639 32)⟩,(R u49 Z2686 49),Z3821⟩,⟨⟨Z1002,Z6548,Z1002,Z1002⟩,⟨(R Z1971 u101 101),Z7819,(R Z1971 u101 101),(R Z1971 u101 101)⟩,Z2991,Z4806⟩,⟨⟨(R u96 Z1238 96),(R (R Z6975 u70 70) u85 85),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2184,Z3229,Z5086⟩,⟨⟨(R u32 Z1420 32),(R (R Z7258 u35 35) u99 99),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2386 112),Z3524,Z5338⟩⟩⟩,⟨⟨⟨⟨Z187,Z5401,Z187,Z187⟩,⟨(R Z1489 u13 13),(R (R Z7368 u35 35) u99 99),(R Z1489 u13 13),(R Z1489 u13 13)⟩,(R u112 Z2435 112),Z3653⟩,⟨⟨(R u77 Z660 77),Z5816,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z7701 u35 35) u99 99),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,Z2776,Z3861⟩,⟨⟨Z1041,(R (R Z6713 u70 70) u71 71),Z1041,Z1041⟩,(R u48 Z2047 48),Z3054,Z4883⟩,⟨⟨Z1315,(R Z7091 u71 71),Z1315,Z1315⟩,(R Z2241 u99 99),Z3318,Z5164⟩⟩,⟨⟨⟨(R u3 Z319 3),Z5508,(R u3 Z319 3),(R u3 Z319 3)⟩,⟨(R u96 Z1556 96),(R (R (R Z7569 u35 35) u85 85) u99 99),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2481 112),Z3706⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6088 u70 70),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1844,Z7753,Z1844,Z1844⟩,(R u115 Z2818 115),Z3882⟩,⟨⟨(R (R Z1142 u70 70) u85 85),Z6829,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3121,Z4950⟩,⟨⟨Z1354,(R (R (R Z7139 u35 35) u71 71) u99 99),Z1354,Z1354⟩,(R u112 Z2280 112),Z3420,Z5196⟩⟩,⟨⟨⟨Z504,Z5582,Z504,Z504⟩,⟨(R u96 Z1600 96),(R (R Z7604 u35 35) u99 99),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2647,Z3767⟩,⟨⟨Z936,(R (R Z6414 u35 35) u99 99),Z936,Z936⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R Z7785 u35 35) u99 99),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,Z2891,Z4761⟩,⟨⟨(R (R Z1200 u71 71) u85 85),(R (R (R Z6893 u70 70) u71 71) u101 101),(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,Z2167,Z3182,Z5056⟩,⟨⟨Z1400,Z7217,Z1400,Z1400⟩,(R u77 Z2337 77),Z3496,Z5289⟩⟩,⟨⟨⟨(R (R Z564 u67 67) u73 73),Z5706,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1644 96),(R (R (R Z7653 u35 35) u85 85) u99 99),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u49 Z2693 49),Z3827⟩,⟨⟨Z1014,(R (R Z6573 u35 35) u99 99),Z1014,Z1014⟩,(R (R Z1975 u70 70) u101 101),(R (R Z2997 u114 114) u121 121),Z4822⟩,⟨⟨(R u96 Z1245 96),(R (R (R Z6992 u35 35) u70 70) u99 99),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2188,Z3249,Z5107⟩,⟨⟨(R u32 Z1431 32),(R (R Z7262 u35 35) u99 99),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2390 112),Z3560,Z5357⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z5376,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨(R u96 Z1446 96),Z7287,(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2406 48),Z3591⟩,⟨⟨Z600,Z5766,Z600,Z600⟩,⟨(R u96 Z1649 96),(R (R (R Z7658 u35 35) u85 85) u99 99),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2734,Z3832⟩,⟨⟨Z1019,(R Z6608 u101 101),Z1019,Z1019⟩,Z1993,(R (R Z3021 u51 51) u57 57),Z4860⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z7005 u35 35) u70 70) u99 99),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,(R Z2214 u35 35),Z3260,Z5131⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5413,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1505,(R (R (R Z7503 u35 35) u85 85) u99 99),Z1505,Z1505⟩,(R u48 Z2468 48),Z3663⟩,⟨⟨(R u77 Z703 77),Z5858,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z7727,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,(R (R Z2785 u114 114) u117 117),Z3869⟩,⟨⟨(R (R Z1068 u5 5) u17 17),(R Z6745 u71 71),(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,(R u112 Z2067 112),Z3082,Z4909⟩,⟨⟨Z1333,(R (R (R (R Z7109 u35 35) u71 71) u85 85) u99 99),Z1333,Z1333⟩,(R u48 Z2253 48),Z3333,Z5172⟩⟩,⟨⟨⟨(R (R Z400 u70 70) u71 71),Z5547,(R (R Z400 u70 70) u71 71),(R (R Z400 u70 70) u71 71)⟩,⟨Z1572,(R (R Z7588 u35 35) u99 99),Z1572,Z1572⟩,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z3735⟩,⟨⟨Z883,(R (R Z6197 u35 35) u99 99),Z883,Z883⟩,⟨Z1860,(R (R (R Z7773 u35 35) u99 99) u101 101),Z1860,Z1860⟩,Z2864,Z4733⟩,⟨⟨Z1152,(R (R Z6850 u35 35) u99 99),Z1152,Z1152⟩,Z2136,Z3147,Z5000⟩,⟨⟨Z1359,(R (R (R Z7144 u35 35) u71 71) u99 99),Z1359,Z1359⟩,Z2292,Z3439,Z5204⟩⟩,⟨⟨⟨Z512,Z5635,Z512,Z512⟩,⟨(R u96 Z1605 96),Z7627,(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u115 Z2659 115),Z3793⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R (R (R Z6460 u35 35) u85 85) u99 99),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1932,(R (R Z7790 u35 35) u99 99),Z1932,Z1932⟩,Z2962,Z4774⟩,⟨⟨(R u32 Z1218 32),(R (R Z6920 u70 70) u85 85),(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2176,Z3193,Z5071⟩,⟨⟨Z1406,(R Z7228 u85 85),Z1406,Z1406⟩,(R u48 Z2361 48),Z3510,Z5301⟩⟩⟩,⟨⟨⟨⟨(R u3 Z148 3),Z5390,(R u3 Z148 3),(R u3 Z148 3)⟩,⟨(R u96 Z1456 96),(R (R Z7353 u35 35) u99 99),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u48 Z2410 48),Z3616⟩,⟨⟨Z614,Z5777,Z614,Z614⟩,⟨(R u96 Z1653 96),(R Z7672 u85 85),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2754,Z3849⟩,⟨⟨Z1029,Z6664,Z1029,Z1029⟩,(R (R Z2027 u71 71) u101 101),(R u115 Z3033 115),Z4866⟩,⟨⟨(R (R Z1302 u81 81) u121 121),(R Z7021 u70 70),(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,Z2228,(R u48 (R u32 Z3280 32) 48),Z5137⟩⟩,⟨⟨⟨Z267,Z5427,Z267,Z267⟩,⟨(R u32 Z1523 32),(R (R Z7533 u35 35) u99 99),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2473 112),Z3670⟩,⟨⟨Z749,(R (R Z5994 u35 35) u99 99),Z749,Z749⟩,⟨Z1831,(R (R Z7736 u35 35) u99 99),Z1831,Z1831⟩,Z2796,Z3875⟩,⟨⟨Z1101,(R Z6756 u101 101),Z1101,Z1101⟩,(R u112 Z2074 112),Z3101,Z4921⟩,⟨⟨Z1342,(R (R (R Z7119 u35 35) u71 71) u99 99),Z1342,Z1342⟩,(R u48 Z2260 48),Z3372,Z5179⟩⟩,⟨⟨⟨Z459,Z5561,Z459,Z459⟩,⟨(R u32 Z1577 32),(R (R (R Z7597 u35 35) u99 99) u101 101),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u115 (R u113 Z2612 113) 115),Z3759⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R Z6365 u35 35) u99 99),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R Z1868 u99 99),(R (R Z7777 u35 35) u99 99),(R Z1868 u99 99),(R Z1868 u99 99)⟩,Z2876,Z4743⟩,⟨⟨Z1164,(R (R Z6854 u35 35) u99 99),Z1164,Z1164⟩,Z2145,(R (R Z3156 u117 117) u121 121),Z5019⟩,⟨⟨Z1375,(R (R Z7150 u71 71) u101 101),Z1375,Z1375⟩,Z2312,Z3460,Z5248⟩⟩,⟨⟨⟨Z531,Z5685,Z531,Z531⟩,⟨(R u32 Z1635 32),(R Z7642 u85 85),(R u32 Z1635 32),(R u32 Z1635 32)⟩,Z2674,Z3813⟩,⟨⟨Z989,(R (R Z6533 u35 35) u99 99),Z989,Z989⟩,⟨Z1943,(R (R Z7795 u35 35) u99 99),Z1943,Z1943⟩,(R (R Z2970 u50 50) u57 57),Z4793⟩,⟨⟨(R u96 Z1232 96),(R (R (R Z6962 u35 35) u70 70) u99 99),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2180,Z3210,Z5080⟩,⟨⟨(R u32 Z1414 32),(R (R Z7239 u35 35) u99 99),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u112 Z2376 112),Z3519,Z5328⟩⟩⟩,⟨⟨⟨⟨Z161,Z5396,Z161,Z161⟩,⟨Z1471,(R (R Z7365 u35 35) u99 99),Z1471,Z1471⟩,(R u112 Z2430 112),Z3632⟩,⟨⟨(R u77 Z654 77),Z5801,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u96 Z1657 96),(R (R Z7698 u35 35) u99 99),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R Z2759 u50 50),Z3856⟩,⟨⟨Z1038,Z6692,Z1038,Z1038⟩,(R u48 Z2035 48),Z3044,Z4877⟩,⟨⟨Z1307,(R Z7049 u71 71),Z1307,Z1307⟩,(R Z2237 u99 99),(R u112 (R u96 Z3306 96) 112),Z5153⟩⟩,⟨⟨⟨Z308,Z5484,Z308,Z308⟩,⟨(R u96 Z1546 96),(R (R Z7537 u35 35) u99 99),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2477 112),Z3701⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R (R Z6065 u35 35) u70 70) u99 99),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1839 u35 35),(R (R Z7740 u35 35) u99 99),(R Z1839 u35 35),(R Z1839 u35 35)⟩,(R Z2809 u51 51),Z3879⟩,⟨⟨Z1114,(R (R Z6809 u35 35) u99 99),Z1114,Z1114⟩,Z2084,Z3108,Z4940⟩,⟨⟨Z1350,(R Z7131 u71 71),Z1350,Z1350⟩,(R u112 Z2274 112),Z3394,Z5189⟩⟩,⟨⟨⟨Z497,Z5570,Z497,Z497⟩,⟨(R u32 Z1581 32),(R (R Z7601 u35 35) u99 99),(R u32 Z1581 32),(R u32 Z1581 32)⟩,Z2628,Z3763⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z6409,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1879,(R (R Z7782 u35 35) u99 99),Z1879,Z1879⟩,Z2887,Z4749⟩,⟨⟨(R (R Z1197 u71 71) u85 85),(R (R Z6890 u70 70) u71 71),(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,Z2162,Z3168,Z5045⟩,⟨⟨Z1397,(R Z7169 u71 71),Z1397,Z1397⟩,(R u77 Z2331 77),Z3488,Z5271⟩⟩,⟨⟨⟨(R (R Z560 u67 67) u73 73),Z5701,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1640 32),(R Z7649 u85 85),(R u32 Z1640 32),(R u32 Z1640 32)⟩,(R u49 Z2687 49),Z3822⟩,⟨⟨Z1004,Z6556,Z1004,Z1004⟩,⟨(R (R Z1972 u70 70) u101 101),Z7831,(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,(R (R Z2993 u114 114) u121 121),Z4812⟩,⟨⟨(R u96 Z1241 96),(R (R Z6979 u70 70) u85 85),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2185,Z3234,Z5087⟩,⟨⟨(R u32 Z1424 32),(R (R Z7259 u35 35) u99 99),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u112 Z2387 112),Z3525,Z5339⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5402,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u77 Z1498 77),(R (R Z7369 u35 35) u99 99),(R u77 Z1498 77),(R u77 Z1498 77)⟩,(R u112 Z2437 112),Z3654⟩,⟨⟨(R u77 (R u69 Z664 69) 77),Z5819,(R u77 (R u69 Z664 69) 77),(R u77 (R u69 Z664 69) 77)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z7702 u35 35) u99 99),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,Z2780,Z3862⟩,⟨⟨Z1044,(R Z6720 u70 70),Z1044,Z1044⟩,(R u48 Z2048 48),Z3061,Z4885⟩,⟨⟨Z1316,(R Z7097 u71 71),Z1316,Z1316⟩,(R u48 Z2243 48),Z3322,Z5165⟩⟩,⟨⟨⟨Z320,Z5513,Z320,Z320⟩,⟨(R u96 Z1557 96),(R Z7571 u85 85),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2482 112),Z3707⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6100 u70 70),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1856,(R (R (R Z7769 u35 35) u99 99) u101 101),Z1856,Z1856⟩,(R u115 Z2830 115),Z3883⟩,⟨⟨(R (R Z1145 u70 70) u85 85),(R (R Z6830 u35 35) u99 99),(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,Z2110,Z3125,Z4971⟩,⟨⟨Z1355,(R (R (R Z7140 u35 35) u71 71) u99 99),Z1355,Z1355⟩,(R u112 Z2281 112),Z3433,Z5198⟩⟩,⟨⟨⟨(R (R Z506 u66 66) u73 73),Z5583,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u96 Z1601 96),(R Z7610 u101 101),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R (R Z2649 u50 50) u51 51),Z3769⟩,⟨⟨Z941,(R (R Z6415 u35 35) u99 99),Z941,Z941⟩,⟨Z1924,(R (R Z7786 u35 35) u99 99),Z1924,Z1924⟩,Z2892,Z4764⟩,⟨⟨Z1201,(R (R Z6895 u70 70) u71 71),Z1201,Z1201⟩,Z2169,Z3184,Z5061⟩,⟨⟨Z1401,(R (R Z7218 u35 35) u99 99),Z1401,Z1401⟩,(R u77 Z2340 77),Z3500,Z5290⟩⟩,⟨⟨⟨Z588,Z5707,Z588,Z588⟩,⟨(R u96 Z1645 96),(R (R (R Z7654 u35 35) u85 85) u99 99),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u49 Z2694 49),Z3828⟩,⟨⟨Z1015,(R (R Z6575 u35 35) u99 99),Z1015,Z1015⟩,(R Z1976 u70 70),(R Z2998 u114 114),Z4824⟩,⟨⟨(R u96 Z1247 96),(R (R (R (R Z7001 u35 35) u70 70) u99 99) u101 101),(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2189,Z3250,Z5108⟩,⟨⟨(R u32 Z1432 32),(R (R Z7263 u35 35) u99 99),(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2401,Z3561,Z5359⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19505 ok19505)
