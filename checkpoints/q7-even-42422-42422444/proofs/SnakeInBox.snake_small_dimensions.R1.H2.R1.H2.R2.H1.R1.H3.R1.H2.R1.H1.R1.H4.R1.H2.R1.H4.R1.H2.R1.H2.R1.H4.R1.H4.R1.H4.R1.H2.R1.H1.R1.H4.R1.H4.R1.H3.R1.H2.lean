import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s14201 : Store4 := (node (node (node (node (node (node (lf 1597573) (lf 111056177938468) (lf 1597573) (lf 1597573)) (lf 1679437) (lf 14093889002892771967038) (lf 141297579606042)) (node (lf 7674638256168252850316) (lf 12544200349672429617172) (lf 3195205) (lf 7231871349203642138632)) (node (lf 163830319906859) (lf 2105567) (lf 9371864807339775852568) (lf 891790796242714638)) (node (lf 16845725851) (lf 132507057823949) (lf 9371873826633658515502) (lf 108857154650132))) (node (node (node (lf 84122371432581) (lf 9224254833649393369126) (lf 84122371432581) (lf 84122371432581)) (lf 130306960629957) (lf 3350935) (lf 1157554858015686698)) (node (lf 155037179559963) (lf 8120901705) (lf 3424599) (lf 9224263824355973709832)) (node (lf 96768634470540) (lf 15638241477) (lf 9297915704756752678942) (lf 7453232281387094294542)) (node (lf 2105521) (lf 9372026984762366017710) (lf 1117012562409111606) (lf 7231871359099246788634))) (node (node (node (lf 42333143965709) (lf 7453376411968333201450) (lf 42333143965709) (lf 42333143965709)) (lf 131405666967755) (lf 3326229) (lf 1157555961956515948)) (node (lf 10671579279) (lf 138003676356811) (lf 3457393) (lf 693631310845132812)) (node (lf 8781442908838841073806) (lf 62129453998121) (lf 981877083783741480) (lf 8560172033800502018062)) (node (lf 47834058006599) (lf 9445818464106941382832) (lf 9298140911126400680014) (lf 8707745992987516633114))) (node (node (node (lf 113811198828687) (lf 909835981883523142) (lf 113811198828687) (lf 113811198828687)) (lf 7583965263) (lf 3309861) (lf 765686706262409224)) (node (lf 1368103) (lf 1826911) (lf 3383707) (lf 8781397853597086302220)) (node (lf 16174686353) (lf 15906726091) (lf 9372026945722454507560) (lf 84664811470868)) (node (lf 128106595147913) (lf 2040041) (lf 1157518572118163468) (lf 891803990382395428)))) (node (node (node (node (lf 13221601413) (lf 7231889380094826070054) (lf 13221601413) (lf 13221601413)) (lf 59928551661581) (lf 9445881521099197104318) (lf 141300532297764)) (node (lf 151738242007061) (lf 1761367) (lf 3342661) (lf 9224119709167897591816)) (node (lf 15772000427) (lf 2105561) (lf 9371702679952213475356) (lf 7231817309306648477710)) (node (lf 1564735) (lf 9298240007368016167084) (lf 9371909855430677545006) (lf 1126008766681628692))) (node (node (node (lf 110511187370117) (lf 9224263840848648126502) (lf 110511187370117) (lf 110511187370117)) (lf 8707800064226900869260) (lf 3514795) (lf 141300532396102)) (node (lf 119857371906203) (lf 16711885015) (lf 3408225) (lf 5682236762817187397644)) (node (lf 1433647) (lf 16040927463) (lf 9298122870339612098590) (lf 8781397854696597929998)) (node (lf 1630403) (lf 9372022478413690945710) (lf 1144052852273938486) (lf 8560036932408750424090))) (node (node (node (lf 86321394720901) (lf 8781541985277836836906) (lf 86321394720901) (lf 86321394720901)) (lf 131405532717255) (lf 3277083) (lf 7305541231908302716936)) (node (lf 8191210140627843104910) (lf 1126020867820175514) (lf 3408249) (lf 693631313932140556)) (node (lf 7583703087) (lf 132506789404873) (lf 1144006672784998440) (lf 891790797048430606)) (node (lf 1035941177416278210) (lf 2040021) (lf 9372081013107238862932) (lf 8560181047596826542106))) (node (node (node (lf 927837191354318991) (lf 9224281872839343685702) (lf 927837191354318991) (lf 927837191354318991)) (lf 14027448525) (lf 3244331) (lf 6272586614173472079880)) (node (lf 15436464295) (lf 14967070935) (lf 3539327) (lf 765688907970199564)) (node (lf 3825655849) (lf 16040943787) (lf 1144008871808253996) (lf 108856349065236)) (node (lf 7969930299079227113608) (lf 69827377979483) (lf 1157509776159227918) (lf 1062940778772611108)))) (node (node (node (node (lf 319503) (lf 8560054953404329705510) (lf 319503) (lf 319503)) (lf 121509793849541) (lf 1056881) (lf 1157518573862993958)) (node (lf 1753246) (lf 14967038151) (lf 3293515) (lf 8560054936911655288840)) (node (lf 59926403964965) (lf 1925349) (lf 1134992876326273052) (lf 8781343811501069385742)) (node (lf 1564847) (lf 1957999) (lf 1117002666804314166) (lf 891797393312612378))) (node (node (node (lf 110512261177481) (lf 1062940778772971558) (lf 110512261177481) (lf 110512261177481)) (lf 61028331806795) (lf 3293453) (lf 1157562556476244038)) (node (lf 87971467575436) (lf 14564270233) (lf 3211625) (lf 7231763265011608305676)) (node (lf 61026049777679) (lf 1958119) (lf 9372080983420424912926) (lf 765690007481827342)) (node (lf 178126521434181) (lf 111225898279994892218925104) (lf 9372062992111659581512) (lf 7231889373497756303386))) (node (node (node (lf 112711552966797) (lf 7453376426261984362564) (lf 112711552966797) (lf 112711552966797)) (lf 131406606491847) (lf 3490077) (lf 6272532570977943535624)) (node (lf 270353) (lf 8389369933) (lf 3187075) (lf 76971317166092)) (node (lf 7583703057) (lf 136905372803241) (lf 7822347321140702724136) (lf 9224263827654508593166)) (node (lf 57729259987013) (lf 16711999703) (lf 9372063014101892137072) (lf 909811792627712026))) (node (node (node (lf 82209907429036952849072140) (lf 1126008766681727046) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 14027432137) (lf 3359031) (lf 693629114908885000)) (node (lf 57727112224777) (lf 17114587351) (lf 981901280086278228) (lf 891789697536802828)) (node (lf 1564843) (lf 1941613) (lf 954858784151748654) (lf 891803990382395412)) (node (lf 8560262142083443753096) (lf 17114816731) (lf 141296774299662) (lf 93463991631908)))) (node (node (node (node (lf 22541666230281) (lf 7305793449980110340134) (lf 22541666230281) (lf 22541666230281)) (lf 121509793849485) (lf 2105585) (lf 1157555957258895398)) (node (lf 118757994471560) (lf 5973401685) (lf 3227987) (lf 891787498513547272)) (node (lf 97318390292621) (lf 1925315) (lf 9371900838335818137628) (lf 1062927584633061390)) (node (lf 466993) (lf 140203907735787) (lf 1135020364117164086) (lf 1062934181702828058))) (node (node (node (lf 900812294115631236) (lf 9224443984833743274022) (lf 900812294115631236) (lf 900812294115631236)) (lf 61028197556239) (lf 3522833) (lf 141303216980050)) (node (lf 1302559) (lf 50033349713947) (lf 3342701) (lf 8707502790911056789516)) (node (lf 105015105904783) (lf 15503777959) (lf 8855220874082240544808) (lf 9224137726864941989902)) (node (lf 8412634141899923931268) (lf 132507191877809) (lf 9372081008709192351820) (lf 8707628899397204787226))) (node (node (node (lf 918828892453707908) (lf 8781541999571487998020) (lf 918828892453707908) (lf 918828892453707908)) (lf 8781650092566125297806) (lf 3522847) (lf 639585919380340744)) (node (lf 1319057) (lf 14832853149) (lf 3416479) (lf 7453232280287582666764)) (node (lf 11879686313) (lf 9150666052579047833768) (lf 9371900844932887904296) (lf 1071934784022396942)) (node (lf 128106595147973) (lf 17047535830) (lf 1157516372826439688) (lf 1071941381092163610))) (node (node (node (lf 97316511015049) (lf 9224434995226674561094) (lf 97316511015049) (lf 97316511015049)) (lf 6107603027) (lf 3408193) (lf 747672307484622856)) (node (lf 127555161366694) (lf 106390194915959185433296928) (lf 9371864802941729341456) (lf 9224263826554996965388)) (node (lf 16845889691) (lf 68726792233005) (lf 8043708253324154880046) (lf 891806189405683732)) (node (lf 181425459019851) (lf 114852675792889672121417788) (lf 17247649812) (lf 108857154650148))))) (node (node (node (node (node (lf 1589380) (lf 1126010965704917028) (lf 1589380) (lf 1589380)) (lf 59928551710789) (lf 17114816751) (lf 1157555956453589018)) (node (lf 7674638256168252833928) (lf 14564368581) (lf 3227973) (lf 7453232278088559411208)) (node (lf 19998801963) (lf 1810641) (lf 9372026936926361485336) (lf 693632410356760590)) (node (lf 137451705548954) (lf 132507057823917) (lf 9298113871936450363438) (lf 1044943972181000212))) (node (node (node (lf 92918464454789) (lf 7453376409769309945894) (lf 92918464454789) (lf 92918464454789)) (lf 130305886822541) (lf 3416479) (lf 1157555957527330858)) (node (lf 10671595675) (lf 8120901657) (lf 3473751) (lf 909801897023062024)) (node (lf 129754184655018) (lf 1941733) (lf 954849988058726430) (lf 747675608972312590)) (node (lf 2105505) (lf 8855513644349823500462) (lf 1117024657037197366) (lf 7305658335394219212826))) (node (node (node (lf 42334217805837) (lf 891806190211219498) (lf 42334217805837) (lf 42334217805837)) (lf 114912858300559) (lf 3408153) (lf 1157562559160598638)) (node (lf 14966579355) (lf 138003407790235) (lf 3482023) (lf 6125012663782550487052)) (node (lf 8781505959783715651726) (lf 66527500509225) (lf 1080956277062287400) (lf 8707745986390446866446)) (node (lf 5302198343) (lf 9445818463007429755056) (lf 9371927887421373104206) (lf 8781532969282489057306))) (node (node (node (lf 95668115996815) (lf 8560199086184591867974) (lf 95668115996815) (lf 95668115996815)) (lf 7583965261) (lf 3326245) (lf 891787497707831304)) (node (lf 30239724216359) (lf 6376054863) (lf 3408255) (lf 9224119711366920847372)) (node (lf 8855234388183685070992) (lf 15906726059) (lf 9372062974519473537064) (lf 909811792090447892)) (node (lf 128107132035269) (lf 2040025) (lf 141296640081932) (lf 909818389160312868)))) (node (node (node (node (lf 122889) (lf 7305676356389798494246) (lf 122889) (lf 122889)) (lf 114912724082885) (lf 2105473) (lf 141303082745892)) (node (lf 14429708441) (lf 1540282755513507910) (lf 3162443) (lf 7305676339897124077576)) (node (lf 128654538801323) (lf 2105553) (lf 8855211860285916020764) (lf 7305604285601620901902)) (node (lf 4228309023) (lf 9298240007368015970476) (lf 9150666020136072118318) (lf 747682203089272858))) (node (node (node (lf 110512261111941) (lf 909818389697478694) (lf 110512261111941) (lf 110512261111941)) (lf 8707854107422429315212) (lf 3547567) (lf 1157552660871446598)) (node (lf 15944730714125) (lf 14564384921) (lf 3440993) (lf 639588115316588556)) (node (lf 25841409253391) (lf 1908967) (lf 9371909846634584522782) (lf 9224119712466432475150)) (node (lf 1663171) (lf 1974385) (lf 9371864833728054919240) (lf 8707610884998695272474))) (node (node (node (lf 95117487743109) (lf 9224263843047671382058) (lf 95117487743109) (lf 95117487743109)) (lf 113813078204559) (lf 3293467) (lf 639585915219591176)) (node (lf 270367) (lf 1126021967331803290) (lf 3424633) (lf 8707556834106585333772)) (node (lf 7583703085) (lf 136904835899593) (lf 8855337967672552390696) (lf 8560181040999756775438)) (node (lf 1035945575462789314) (lf 138555109966036) (lf 9372026971011221946454) (lf 8707755000186771390490))) (node (node (node (lf 113261375897743) (lf 1044943972181098566) (lf 113261375897743) (lf 113261375897743)) (lf 14027448521) (lf 3260715) (lf 7231817306008113594376)) (node (lf 1384489) (lf 14967070927) (lf 139651063988278) (lf 7305793435686459179020)) (node (lf 8120639543) (lf 16846250187) (lf 9371864818334892130348) (lf 130849265975316)) (node (lf 8560226109437932765320) (lf 8523833435) (lf 1157518572252381198) (lf 1071947978161569828)))) (node (node (node (node (lf 581647) (lf 8707628905994274553894) (lf 581647) (lf 581647)) (lf 130305886871749) (lf 2105599) (lf 1157533967026012198)) (node (lf 1253401) (lf 14967038151) (lf 3342667) (lf 7305793433487435923464)) (node (lf 59926403964941) (lf 1876163) (lf 1144000075715231772) (lf 747675606019506190)) (node (lf 1564831) (lf 69826572574799) (lf 1144024264971190326) (lf 909811792090529818))) (node (node (node (lf 110512261243017) (lf 1125991174495682598) (lf 110512261243017) (lf 110512261243017)) (lf 44535523106831) (lf 3326221) (lf 141300800831562)) (node (lf 120957017759898) (lf 16711884953) (lf 3178861) (lf 7305550241306580729868)) (node (lf 97318524510351) (lf 16040911047) (lf 7600842277067709333544) (lf 8560054940210190172174)) (node (lf 178126521466949) (lf 132507192107241) (lf 9371873843126332932172) (lf 7305676349792728727578))) (node (node (node (lf 774704907479523460) (lf 891820483862380612) (lf 774704907479523460) (lf 774704907479523460)) (lf 131405532684431) (lf 3359007) (lf 7231763262812585050120)) (node (lf 1319071) (lf 8389369885) (lf 3219847) (lf 6272640659568023879692)) (node (lf 11879702701) (lf 9150666052579048063176) (lf 8043708250025619996712) (lf 909805195557945358)) (node (lf 57729259970569) (lf 17047683302) (lf 9372081028500401651824) (lf 8560199061995336056858))) (node (node (node (lf 82209907429036952849072136) (lf 8707908146763358076998) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 16174948557) (lf 3424567) (lf 8707556831907562078216)) (node (lf 89464347826477860678582280) (lf 17114587343) (lf 1144046259834699888) (lf 8560181039900245147660)) (node (lf 1564827) (lf 68727060930637) (lf 8855337970971087274030) (lf 91264968343572)) (node (lf 1663051) (lf 1144052860663447770) (lf 1157554856136638478) (lf 891820483057057828)))) (node (node (node (node (lf 40133852274697) (lf 882796791933206566) (lf 40133852274697) (lf 40133852274697)) (lf 130305886871693) (lf 3187075) (lf 1157562554328760358)) (node (lf 1269787) (lf 5973401673) (lf 3293523) (lf 8560181037701221892104)) (node (lf 130304007577771) (lf 128658297356482) (lf 9372026939125384740892) (lf 6272640660667535507470)) (node (lf 96718788214909369626001440) (lf 132507192058063) (lf 1144027563506122806) (lf 1071941381091786778))) (node (node (node (lf 900812294652559497) (lf 7305793452179133595690) (lf 900812294652559497) (lf 900812294652559497)) (lf 61028197523471) (lf 3178773) (lf 1157554862176436328)) (node (lf 52228882915343) (lf 67626072694811) (lf 3285391) (lf 8781289767206029213708)) (node (lf 131403384971407) (lf 1908841) (lf 9297942731852075089960) (lf 7305793436785970806798)) (node (lf 8412670170696942895236) (lf 132507057856689) (lf 9298122896727891165262) (lf 7305793443383040573466))) (node (node (node (lf 1171471) (lf 9224263857341322543172) (lf 1171471) (lf 1171471)) (lf 8781650092566125265038) (lf 3178789) (lf 8559928836122088685576)) (node (lf 160531650773029) (lf 14832804045) (lf 3473789) (lf 747674509460684812)) (node (lf 11879686289) (lf 9150666052578913616040) (lf 9371909852132142661672) (lf 8707908115977032499214)) (node (lf 110514274869385) (lf 1693423836756377656) (lf 1157552656710696968) (lf 8707908122574102265882))) (node (node (node (lf 114908697059465) (lf 9224444002425929318470) (lf 114908697059465) (lf 114908697059465)) (lf 1522266157846528083) (lf 3440961) (lf 891787497707962376)) (node (lf 127554691580040) (lf 1827037) (lf 9372026932528314974224) (lf 1062926485121810444)) (node (lf 1400987) (lf 1639378441600868428) (lf 8855364992568851546158) (lf 891820483057057812)) (node (lf 1053955576194228418) (lf 14020102025498287898684) (lf 141302814277652) (lf 1062958370958917668))))) (node (node (node (node (node (lf 9463472261) (lf 129749620506660) (lf 9463472261) (lf 9463472261)) (lf 42336231399437) (lf 17114816735) (lf 141298384551972)) (node (lf 46731190542357) (lf 14832804037) (lf 3260741) (lf 747672310437429256)) (node (lf 19998818347) (lf 2105565) (lf 9297870667660967264284) (lf 6125012664882062114830)) (node (lf 8389107757) (lf 132507057627309) (lf 9371900848231422787630) (lf 1062958370958917652))) (node (node (node (lf 110510650499205) (lf 891803991187963942) (lf 110510650499205) (lf 110510650499205)) (lf 130306960629901) (lf 3449251) (lf 1157555959272161348)) (node (lf 14698127515) (lf 14564384981) (lf 3318163) (lf 1062924286098554888)) (node (lf 129753983303820) (lf 15906676933) (lf 1144001175226859550) (lf 8560036925811680657422)) (node (lf 140750240481440) (lf 9372026984762365821102) (lf 1144046255204073526) (lf 7453232287984164061210))) (node (node (node (lf 1207006484530069517) (lf 8560181056392919564330) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 131405666967751) (lf 3424537) (lf 5239505895649074839560)) (node (lf 12819095695) (lf 999920078253801626) (lf 3506545) (lf 6272586616372495335436)) (node (lf 8781505959783715618958) (lf 1621361844068098120) (lf 1116985074618122280) (lf 8781532962685419290638)) (node (lf 5839069255) (lf 1007699) (lf 9372081009808703979598) (lf 7453376403172240179226))) (node (node (node (lf 113260302041231) (lf 8707773038774536716358) (lf 113260302041231) (lf 113260302041231)) (lf 7583965257) (lf 3424553) (lf 693629111821877256)) (node (lf 3154452519) (lf 6375989279) (lf 3441023) (lf 7305676342096147333132)) (node (lf 1396149973103861798) (lf 16846282987) (lf 9372080988917983051816) (lf 1044919782924828692)) (node (lf 128106595131529) (lf 2056315) (lf 1157552656979132428) (lf 91264968343588)))) (node (node (node (node (lf 319497) (lf 7453250308979743342630) (lf 319497) (lf 319497)) (lf 130306155323595) (lf 1056895) (lf 141303216980004)) (node (lf 1294488) (lf 14564384967) (lf 3244363) (lf 7453250292487068925960)) (node (lf 1417261) (lf 9445732885817342951584) (lf 7822203199355556839452) (lf 693632413443768334)) (node (lf 8523341879) (lf 9298226494919463764140) (lf 9372080992216517935150) (lf 765696601867190298))) (node (node (node (lf 92919001391241) (lf 9224281855247157641254) (lf 92919001391241) (lf 92919001391241)) (lf 8707854109071898083468) (lf 3178765) (lf 1157554859894734918)) (node (lf 85837127663781805736280076) (lf 14564368585) (lf 3490145) (lf 6124958620587021942796)) (node (lf 61026049810471) (lf 15638257863) (lf 9298239963929923944478) (lf 7231889366900686536718)) (node (lf 1613893) (lf 62129856946281) (lf 8855419050058031251528) (lf 8781397861293667696666))) (node (node (node (lf 95118293082253) (lf 8707773023381373927466) (lf 95118293082253) (lf 95118293082253)) (lf 122609439694991) (lf 3326235) (lf 5682236760618164142088)) (node (lf 270365) (lf 8389369941) (lf 3449251) (lf 747674506507878412)) (node (lf 3288670225) (lf 128108474212521) (lf 9371846801737359360040) (lf 8707754993589701623822)) (node (lf 1035945575865442498) (lf 17114800359) (lf 9372081014206750490710) (lf 8781541976481743814682))) (node (node (node (lf 1187857) (lf 1062958370959016006) (lf 1187857) (lf 1187857)) (lf 16174948559) (lf 3309867) (lf 7305604282303086018568)) (node (lf 22542605918217) (lf 14967070879) (lf 1144026468625399884) (lf 882782498282045452)) (node (lf 8120639529) (lf 16846250155) (lf 9372026947921477763116) (lf 765703198936973332)) (node (lf 8560262138234951729288) (lf 16980599003) (lf 1157533965415399438) (lf 1125991174495322148)))) (node (node (node (node (lf 581671) (lf 8781415882289246978086) (lf 581671) (lf 581671)) (lf 112713566560397) (lf 2105597) (lf 141298384912422)) (node (lf 10330573028833030774792) (lf 1827031) (lf 3457359) (lf 882780299258789896)) (node (lf 59926672416781) (lf 1925351) (lf 9371864809538799108124) (lf 891790796242845710)) (node (lf 2089151) (lf 69826572574767) (lf 1144026463994478646) (lf 84667898560538))) (node (node (node (lf 756688309946753156) (lf 9224416963235979001894) (lf 756688309946753156) (lf 756688309946753156)) (lf 61028197556295) (lf 3440913) (lf 1157552661139882058)) (node (lf 990879889489084556) (lf 1794139) (lf 3244397) (lf 639588118403596300)) (node (lf 131403519221931) (lf 1892551) (lf 7822203205952626606120) (lf 8707628892800135020558)) (node (lf 117111747322053) (lf 132507192107185) (lf 9372026965513663807564) (lf 765696604551594010))) (node (node (node (lf 918820095555379332) (lf 8560181070686570725444) (lf 918820095555379332) (lf 918820095555379332)) (lf 8781650092566125297862) (lf 3408159) (lf 7305550239107557474312)) (node (lf 1319069) (lf 14832853205) (lf 3375485) (lf 7231871351402665394188)) (node (lf 11879702697) (lf 9150666052579048063144) (lf 9298086847040151207976) (lf 1044913185855520782)) (node (lf 114912455614661) (lf 17047683286) (lf 141296371245064) (lf 1044919782925287450))) (node (node (node (lf 82209907429036952849055752) (lf 8781695123058330501190) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 16174948553) (lf 3522871) (lf 8781343808202534502408)) (node (lf 128104984289417) (lf 14966972575) (lf 1143993478645465104) (lf 8707754992490189996044)) (node (lf 2056383) (lf 68727060930605) (lf 9150485876150976970798) (lf 1062940778772611092)) (node (lf 181424653697099) (lf 2072701) (lf 1157555955648282638) (lf 107757643005988)))) (node (node (node (node (lf 40134926016521) (lf 8707745999584586399782) (lf 40134926016521) (lf 40134926016521)) (lf 130306155323589) (lf 3252619) (lf 1157533967294447658)) (node (lf 155033153011739) (lf 8120901719) (lf 3391829) (lf 8707754990291166740488)) (node (lf 130303739125901) (lf 15906709733) (lf 9372080982320913285148) (lf 7231871352502177021966)) (node (lf 1564849) (lf 140203773485263) (lf 1144030862041055286) (lf 1125984577425539098))) (node (node (node (lf 1155085) (lf 7453367404769078444074) (lf 1155085) (lf 1155085)) (lf 100949364644900102929432590) (lf 3277077) (lf 1157555961688080488)) (node (lf 10551816850933027127310) (lf 67626072629275) (lf 3408241) (lf 747674506507747340)) (node (lf 7010555477762724118670) (lf 66528037642313) (lf 9371729708147047514152) (lf 7453367389375915655182)) (node (lf 8412670172895966150788) (lf 9445818464107210014928) (lf 9371909873022863589454) (lf 7453367395972985421850))) (node (node (node (lf 43433863553039) (lf 1062957271447388228) (lf 43433863553039) (lf 43433863553039)) (lf 8781650092016033906830) (lf 3227941) (lf 8707502788712033533960)) (node (lf 19596116005) (lf 14832803997) (lf 3506557) (lf 8560036924712169029644)) (node (lf 16174686381) (lf 16040960235) (lf 8855419032465845207080) (lf 8781695092272004923406)) (node (lf 114912455614601) (lf 13872528070709319761976) (lf 1157554855733985288) (lf 765703198936973348))) (node (node (lf 97316510998665) (lf 1744981) (lf 3547567) (lf 74772293910536)) (node (lf 127555161366664) (lf 1827033) (lf 1143997876691976216) (lf 693632409685622798)) (node (lf 2056363) (lf 1639371844329504812) (lf 9150512897748741242926) (lf 909834881834975252)) (node (lf 1053962173263995074) (lf 16980599021) (lf 1157516374034399258) (lf 1071965570347876388))))) (node (node (node (node (node (lf 13221568645) (lf 137447141425188) (lf 13221568645) (lf 13221568645)) (lf 59928551710733) (lf 17114816703) (lf 141298653020196)) (node (lf 151738241974293) (lf 120960776315076) (lf 3293509) (lf 8707610875103090622472)) (node (lf 11745468587) (lf 1777873) (lf 9371657643955939688476) (lf 6272586617472006963214)) (node (lf 8389107741) (lf 9298240007368016167116) (lf 9298122879135705120814) (lf 1071965570347876372))) (node (node (node (lf 92919001325701) (lf 8707755006783841157158) (lf 92919001325701) (lf 92919001325701)) (lf 8117504253868195217548) (lf 3482023) (lf 1157536168196784198)) (node (lf 14698143899) (lf 14564384969) (lf 3375457) (lf 1071931485487513608)) (node (lf 129754184654988) (lf 1876165) (lf 9371873817837565493278) (lf 8707610878401625505806)) (node (lf 1614019) (lf 9372026984762097385646) (lf 1144050653250650166) (lf 747682206042079258))) (node (node (node (lf 1207006484530167821) (lf 8707755008982864412714) (lf 1207006484530167821) (lf 1207006484530167821)) (lf 122609439695047) (lf 3162395) (lf 6124949611188743929864)) (node (lf 14966579343) (lf 1126021967399051418) (lf 3252619) (lf 7305604284502109274124)) (node (lf 8781505959233624260750) (lf 136905372803303) (lf 1134999473396039720) (lf 7453376396575170412558)) (node (lf 963883583378350274) (lf 2040037) (lf 9372026969911710318676) (lf 891797394118197274))) (node (node (node (lf 113261375783055) (lf 8781560015069509140550) (lf 113261375783055) (lf 113261375783055)) (lf 7583965201) (lf 3162411) (lf 6125012661583527231496)) (node (lf 15436415143) (lf 8523603999) (lf 3506559) (lf 7453250294686092181516)) (node (lf 170428463505446) (lf 16040943819) (lf 8855220876281263800364) (lf 91262015537172)) (node (lf 8560262142083443769540) (lf 8523849851) (lf 1157554856002420748) (lf 1044926379994693668)))) (node (node (node (node (lf 581641) (lf 765703201621360678) (lf 581641) (lf 581641)) (lf 114912724082829) (lf 1056893) (lf 765703206922960934)) (node (lf 1753240) (lf 1777879) (lf 3260747) (lf 765686708946944008)) (node (lf 24741897609229) (lf 1892581) (lf 9297942725255005323292) (lf 8559982882616152113166)) (node (lf 8523341871) (lf 9298240007367613317292) (lf 1080973869248479286) (lf 882790193923653658))) (node (node (node (lf 110511187435657) (lf 1044926379995054118) (lf 110511187435657) (lf 110511187435657)) (lf 1695823) (lf 3260685) (lf 1157555959406379078)) (node (lf 85837127663781805736230924) (lf 16711885001) (lf 3514795) (lf 6272532573176966791180)) (node (lf 61026049810447) (lf 15638257831) (lf 9372026940224896368670) (lf 7305676343195658960910)) (node (lf 178125984563269) (lf 111225898279995991999184944) (lf 9372026963314640552008) (lf 9224119719063502241818))) (node (node (node (lf 112711552868493) (lf 1062942977796227114) (lf 112711552868493) (lf 112711552868493)) (lf 131405532717199) (lf 3391773) (lf 6124958618387998687240)) (node (lf 270361) (lf 6241820701) (lf 3539321) (lf 891789696731217932)) (node (lf 7583703081) (lf 136905372803273) (lf 9371864816135868874792) (lf 8781541969884674048014)) (node (lf 1646665) (lf 17114800343) (lf 9150666044325327929434) (lf 9224263834251578359834))) (node (node (node (lf 9346855575561) (lf 1071965570347974726) (lf 9346855575561) (lf 9346855575561)) (lf 14027448465) (lf 3326251) (lf 7453178234893030866952)) (node (lf 57727112241189) (lf 14967038159) (lf 981897981551394894) (lf 7453376395475658784780)) (node (lf 8120639513) (lf 15772246187) (lf 9372080991117006307372) (lf 882796790993436692)) (node (lf 8560262142083443769480) (lf 17114816747) (lf 1157536164438687758) (lf 891806189405683748)))) (node (node (node (node (lf 1122313) (lf 9224137740059081523238) (lf 1122313) (lf 1122313)) (lf 130306960629963) (lf 2105593) (lf 1157552658723962918)) (node (lf 14563877001) (lf 1761479) (lf 3162451) (lf 7453376393276635529224)) (node (lf 59926403915789) (lf 1892547) (lf 9298086840443081441308) (lf 78070828793870)) (node (lf 17114325151) (lf 69826438094895) (lf 954876376337989686) (lf 1044919782924910618))) (node (node (node (lf 900803498022609028) (lf 9224434977634488516646) (lf 900803498022609028) (lf 900803498022609028)) (lf 43435743043599) (lf 3490065) (lf 1157555959674814538)) (node (lf 120957017759884) (lf 67626072694859) (lf 3309933) (lf 8559928838321111941132)) (node (lf 96218744414351) (lf 1892519) (lf 8043564134837543878696) (lf 8781415869095107444750)) (node (lf 117111478853765) (lf 132507192074417) (lf 9372062994310682837068) (lf 8560054946807259938842))) (node (node (node (lf 918828891648401540) (lf 8707755023276515573828) (lf 918828891648401540) (lf 918828891648401540)) (lf 8781587041621250719886) (lf 3490079) (lf 7453124191697502322696)) (node (lf 1319065) (lf 14832853197) (lf 3391869) (lf 7305658327697637818380)) (node (lf 16174686383) (lf 9150634525732254580904) (lf 9371873823335123632168) (lf 1062927584633438222)) (node (lf 119310502125765) (lf 16644882646) (lf 1157502079175065608) (lf 1062934181703204890))) (node (node (node (lf 79724190736521) (lf 8781713137456840015942) (lf 79724190736521) (lf 79724190736521)) (lf 16174948497) (lf 3350935) (lf 9224065665972369047560)) (node (lf 96768366002312) (lf 729169) (lf 8855355968876922372112) (lf 8781541968785162420236)) (node (lf 16845889707) (lf 62129722466349) (lf 9371864819434403758126) (lf 1125991174495322132)) (node (lf 181425459003467) (lf 14020102025499227553884) (lf 1157562552718147598) (lf 909835981346619428)))) (node (node (node (node (lf 40134926082057) (lf 8781532975879558823974) (lf 40134926082057) (lf 40134926082057)) (lf 130306155323533) (lf 3318163) (lf 141298653347882)) (node (lf 155037179543579) (lf 8120901717) (lf 3359063) (lf 8781541966586139164680)) (node (lf 130304007577741) (lf 1908965) (lf 7822176178857304195102) (lf 7305658328797149446158)) (node (lf 2105535) (lf 9372026984762366017742) (lf 1080983764853276726) (lf 6272640667264605274138))) (node (node (node (lf 24740957921293) (lf 882798990956462122) (lf 24740957921293) (lf 24740957921293)) (lf 114912858300615) (lf 3293461) (lf 1157562558757945448)) (node (lf 10551960982613844549646) (lf 138003542139083) (lf 3441009) (lf 891789696731086860)) (node (lf 8781505959783715651750) (lf 66528037642281) (lf 900812289283113000) (lf 882783597793673230)) (node (lf 1630279) (lf 9445818464107209818288) (lf 8855419053356566134862) (lf 8560172040397571784730))) (node (node (node (lf 43433863667727) (lf 1071964470836346948) (lf 43433863667727) (lf 43433863667727)) (lf 5436465225) (lf 3260709) (lf 8781289765007005958152)) (node (lf 19596148773) (lf 14832738461) (lf 3359103) (lf 8707610877302113878028)) (node (lf 16174686377) (lf 16846266603) (lf 9298239969427482083368) (lf 8781713106670514438158)) (node (lf 119310502125705) (lf 13872528070709319761976) (lf 1157516373094875148) (lf 882796790993436708))) (node (node (lf 7674566190327676371080) (lf 46734814781461) (lf 3178821) (lf 6272640657369000624136)) (node (lf 1400875) (lf 1827025) (lf 8855355973274968883224) (lf 747675606019375118)) (node (lf 2056347) (lf 1639378441399271468) (lf 9298086850338686091310) (lf 909835981346619412)) (node (lf 1053962173398212802) (lf 14093889002893577273406) (lf 1157536165243994138) (lf 1126008766681628708))))))
set_option maxRecDepth 524288 in
private def p14201 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x13427c80d102a2099c1d884c5085210dc038805b028609642bb805d0b6502b620984150b72102c0cf80cd05a6061c1fd84dd08521144056809b0305053e20a841902960dc420b84130b6e16e42da840b02da053c19f8199009a1454169818711960fec17b84db0762109c2604199882e104c2db84190b6a0cfc0a7816d06e2102c18481a309f2099c1d884bf084a132c1ef82a3030b0264280414b871e0c441c540f39176048205dc35b061e0d62027c1a101f100c620984190b4a105c2d380310b260cf41508265033210542d484eb08160c240d1804f0ad2052c1ba8185076212f425f8423084a135c26583fb07be0b440b781b70b29013e027831f082e10640188353065e0d6c0cc841309d6068445c812700a30014001404f882610642d284150b52066420b85a70062164c19e863b06e616541ba8569054213ac18481a301e600f4027805109ea144c05d816f036f13f420d809881e7104c20c85a5082e169c0188593067a10542d481990c760dd413185688063105c20a830b061200c400b81b7075e03cc0f843af882e105419383ca836f14940db83ae8a4b0c2418282868957229c232c31f06a902ee20a84130b52061c16984190b4a099c0a880d1082e169c20581a307be13242658423084a113c21a84ab015a01c417c809b0176016c45b85248063104c20b85a7083216940d0803106760cfc2a4846501f90ebe20983ae88cb104c20c85a5082e169c018833f0a9200ac1d7c4eb0005098e0d0812680630c2418282630062233414342638826105c2d38309034605bc467809909f900c620b84150062176c079c31f079500c620984170b4e167414f84150b52102c1ef84cb084a10d420c85a501e60dcc2ca83750ad206640d08031024e00f402784f501a22232079c413082e169c0cc85dd119e18ec0f081e5083216940188263097e1094232862d075e0a8c27e80330a92005407948cf82da05bc2a4803309f90ebe0cc85dd0c7607840f28413083216940188263097e109426584170b4e102c1ef42638332104c20c85a508160c2c182830107620ebc131826104ce0e442ca859b09ea08b403b825a8063053c0a88549006213d2466c199082610642d284150b5206d42ca83730bba079431d488d84ce01d20ccc323111a104c20b85a7083210541848305070e066414f82a10b3a164c0da82868c170af431941998832105444683870712104c18281a30332144c02880b68333182c1b88413082e169c20c85a5082a16a4205830903460b4c0c383fb1196135c0cc816d02de108c2a484fd097a02641d8803304ca164a465c18705a60f7c1fd84c909b3136426b48c98366231e244843b01bd18862308487894a121a305c88d0826105c2d384190b4a13ac20a830b06120cec19f833d0a92164c19183870796182c0da81e68c17068418d833901f10e9e31085e7021e182a1d2c3a7062a0e92462c419082a0d741c348c386620e7a460c333039922fe1858309001200140f848bd878a18e245dc323083210541b183869173056407b41cd8352073245bc19f060203221e1c41904ea0f0a45ac1b505b6089a459c419078506ee0d381ba913706a4001488b87ba1094265480781aa0b7c02880b4895b10a425682f889bf138426f4803900e0ae44014625864206ea30fc35f0719187619b831a8c1f0564090460d86da0c6a304c31d0635181e0ac81a48bf30bb416245e38c1e18440d244d186ca13422f0c1f51136040a2d1c36509651346199831a89670cc418d449f83560dbc0ff449186ca0c6a200c40d080111be270849e88b7119c210c4d10965107e44d81f688370c2c1828003000e0014116413d884211ba044c08906ca1054209817d07e60ad420c8011002a04f41878333065217b430e862b083604a41d2822f049e189c0fc8491083e11b4081810d07121824088862c88370414233841b08b622a4304413d802a02241b28415082605f41f982b501c210640d0819f073e0e841178129027a093c12986270c3a12660fc889b02091236003800288d3106420b83410686168a231c4c70919022620a8413111a0fcc044888a883b11a406d841d08b910ee210846285130c9c18d4089860a0c04162888d061e05f414486390c3e21fc233841b0876022224bc1ab001208540de40898c02105c20a8309060a068c1e5827d016617e41438625011202ac2f14289911a10540be830f060a0c0416282b50832105c18481a303420f2c13e80b3050e06b4306862502420e240be84990c0e0a242f08621092e045c441c41b08b6037a312c419082a06840048215070e048c02c449990fe11a420e849905111836311860d0c4a220c08888b181be22be4518466888f02ac04f8089088e22b6268843a915702ac04f449b894a126a320c12d0201189620c84150c8218941098386915303bc06e48a7861e106420b830b06120cb40f4835a914b02ac04448a389a2116a216c4d10859228603b8066913f080c0fb889d911e06ba44dc46d113312942484897840607da44ac0090005224e101889183ee06cc447c48b08ff134423f488d862a222e20b841307a5222608b8207110f02ac0234885800a0c64001488390fe040c088860c9103080c0d94603898e11a22e1c6030c6e0ae431c45bf8b860e542df487f825a0412144c87f051209ea43fc41708260f5243ec33707a5) (ReplayFast.packedGroup 6 0x5a045c0710c161802038c2bb056e17fa010c419082e16842cf833f0a81005e010817d004205ec0108151002e01860cd8630802f0c0418282c701760cac045804f06620c541878419082a01c4083838900c202dc0578017117a08d41c986330bfe0aec0a64061862e0c540d18309093e07f4030841b0132023205bc30b060209540c28415002e0fac1f385c080e3105c05b818500e205b40cc813e80e3005c05e839500e2053430a82bb0bf90546010830b060a0c040d0819f0bee17b419881450bea096c0bd85e9058e0c5c18a8419082607fc2f78235057a16fc2bc414d8832105c2d685cf0686157209fc419082e05aa05dc0150c350086010814d0bd60cdc19a8413062a10541f981a1033e178c04482c306160c04198813f01750536010833702fe02242fe832b066a022c19b8617062e013c00b861308260c5420a83f3056a0f9420580bd031a059c001847508fa13a41ff82e70142003c22485d90976001423586050bbe02d6087810280e3106420a80e3072a157c1f4855c80430cdc0104017882e104c00b8071016a0d042d8402186620534010815083370f1431440218342067c09f802083330cfc1a08574830b005430b416d882a104c29e853b07d214da0b5c58b0a720d0c2b941518bee0f142f8402181820084031414f818202420a6c19f030503f607e8616817b106420b80bd08d2163c19f859081fb005431540bd8832105c2a18545067a14fa010c3170006068c184808d0042026205dc255014502de00a8618816b105c20980710ac5028e060806a81170c5c185830903ce12340f74085862e0c3c00481b8810707440d74081883e040a03ac193011901360f5830703d9012e13882d70619012606a80b68087061c1fc4041800e0c84024403f854e0bbc135830c80670d741d44031869e0d4401c402d85f2028c05f4027863e006200fc1a9000e076c0dc401d8856116200dc1db0071005e2098419002e146c00f8305034602da00cc32b0635005e20a84130832174c0c382d30816005c21184d7016a007400b8423003e106420984f306160c1411680270836006400d85c7036a16ba013c4130832007c0d081270ada0c2c00e84f3034600fc27d841b0105007600f84190826068400e8027024e15b402580430bcd009e00f804c8033104c20c830b0342068c00f808309f6135c24e844f082a174c0c382d3019a105c2e8840b060a0a7c1fd8371003201d41408041035a08b400e40198832104c18481a3010a006200dc41308320c2c0d081a3003e020c27d83090bae006c00cc0990a05005e2098419019a007c20b85d10616068c0d084430992009c28182a302de025400b808309f600642b0840b0342053c07e40278826105c20c85d1004e05ac01840278826106401385cb0992104c20b84190ba20a740b640278826106423c84150ba6061c06684170ba2102c045852f006205ac0c5819b0826106422a80cd003e105c2e8830b0612068c0d080990066009c27d802d0102054405d805b0bf6179405580bc804f106420984f3029a1584013800280671064209802f006613ec0a6856082db102c1ed4151805a00bc038401f803e104c20b887c81e711ec0cd401f8832104c2798003083203cc20b830b06120684002800901ee007c45f81e9065a11920a7c33b07b9052e22284cd0869050e215847481e703cc20c841309e6000a08ec12f0c310426270847081e70c240d18005013102d61b883fa815f18ac31a82350c7901d60c380ae80e310642098071067a01d2038c419082601c42d740ad86460e22051c4a700df1384229404b88321054209804b00de174a03ac3430ac101c619f854c80df0ddc2b7404d883210540d080f30295012e20c84130095007e20c84170176104c2e885030ac216bc1a1801f0bb5012e1b983790ad901260f281b8805706cc011c62101b9007620980ad003a013420984150b7210642da8417060a068c0d0802b0092049c2b583750bce177405b8515007e13e4011802501750126015801d0676013420b84130b6e10542dc84190b6a102c18481a3007a00142ee85d501320dd4280856b054605bc02583df09f2133c0a8826700ea10ac21c402b803a0cec20b84130b6e10542dc84190b6a102c18481a3002e01bc04c8501054605bc01584f9009601242b5851506ea232a015c417082616dc0d1801706120264280816f054600740d0802b0a9e03dc197833b082a16e420c85b502a2099c00d85ab069a01c42b5804d0342048c20984ed02120c6a038c40b06ea0ec444584be80df005c0d084130056153c07b804d082a16e420c85b506160c140d18127010615ac27c8375074e179c01f806f0a2a17cc05a81370146018a015c01708260c2c18481a3034200ac04184f900320612015c41701d6005c00e8419001212aa00ec04d082e104c2db84190b6a0684015812700e2153c19f811d117e001402585ab0bb6007427c411d882602b6276800280e3013401581a1024e104c276805101f900ae026841309da105c2db84150b7210642da81a10ad60dd431d833d067e16ac2a780fd0056000a026c419082a06840a5804d01e501760d7862101b5013620a8419009a0c8c4428386809b104c0d0804d01fa053c2a7404d882a10640a5811d007a0dc420985b508160c2c18081a1033e0cec18e8387118a0d7c1b080ad0a2a)) (q (ReplayFast.packedGroup 6 0x12660888100892b0ec44478880890b080c0f5c487113207ac0d7447d82da037a222c2c308690a46148825103990a8e16180c8830b0614151443f822e082405582810365077e0ef82c1057e11120efc0fd087e0322095c28d03be04aa1efc3fb049601941ef80fc88f70ae444b447982c2057c01c43c386ba0f9c1dc83c288ef0c7c3cb447583421182239c3270f1d0a06140804688e3082408b804688d703bc21441c5838a06c215ac2b5019111a6104808288cf204c08b86d288cb0b0c07e445f802a1faa22cc01507eb003c342437f87ea0dfa22bc1110845115600a87e48753093c09d80fd07e20ea2229c093010d0186187806088a3074c078805c82db05b41be4417882e021a1b9c37309050f9e188830f08060f9c1ae444f8e2a0054389444d854a0a1a225c05300ae0b7c0594225844a0c32224c0ef01da196a222c20f061a08fc0a3443f848e083a20fc14705d60b1a1bfc0df06fe05b60b6845c84330c3c21f420f841e08621dec0fd083e0ef2221c40307e5110608f81a4887f100c1e94425857207da124c24901fa10940a3434b86960f5a21ec2d505b60322120c2410867083c0a3441583c204aa10cc2190619012e02580fc826b046409a810a83af07540eb429f84d20a7a204c213082900de0028036871f0cac219435586560d521aec36508110bee1ae838e8597044c080404385a6010a04ac32d01290a8619282a0853f09ac14f42c985960bec1644439862a0c3c105814d04d6051a21bc35d068503661ae80d88837093c20d443586c2086c0644433863e0f841a94355863e0f841aa443186d60c6a215c2d9016510a608780da884f0da41d1428586de051a141c283050a0c32212c8c100960c02211c8b10205107e064826901f90e6e1cd826d028904e60ed812a826704e409981a488370d9c07e4419821e229406f8417830a117a20ac31d05d60322209c32b0475102e08b80da8813100c46140d9864612ca032c0d901a6092c03242a3890a06c20b7c3ef0175052e16a82e9058902560f0810680e705bc1518095029601ca042c21501090ffe15682a502550fee125814687f30d9c127814687ef0bac12d43eb84da04fa1f4c39f07cf0ea40ab88b287bf041c0e6804b85d2012a1eec3ad06f90f6e10281ae87ab0da4085422d840a08b40d9404985be01220dcc1b90971071e0e38492867309d40a242a785b60c32115c297011d08a611583030451084619c80e880970a9c02540a5814a02ca0ebc21103ae0c321bbc33506ed0f0600780150d050efe13a813e877b0bbc18643b1840607d21d7c077000a02cc02a43a786ca0e56194804e863b084c18e42b385660262155c2b305560f521c9c31706260d52150c22305410e3e19483b307450c161af8608802f005c182404b802e012a01fc017007d0e2e00b8606861b005c18641a5802e06921bdc11b0215008e01181b086f3092c07e4377852e073201bc077006d022e002808a86eb04a4117849886e705b41be435b842a051a1acc29702550d460d7847f08cd07960f281f4869f231c0d7434d86c60d0e191831a86831074081433f89b2059a19ec35f03dd0cbe1b0821b028d0c761b081468617003434c4309846a07d2183c2ab01310c160a981a486030ccc08342f984e622ca133c20704061b520f2c267092503560f280d485ef1174168c603020507ae0e781ea854300240a6429f864e053214ec26d02810a261b281ee850306e4244426f913a07d2133c13d0201099600381db0375098e0ea810684bb018c137825484b303b406d412f825e040206ac00701a9095e45781008477069c190831a845b223c0fa41ff8182018a0f5c1eb020d0526101827f036503ce0a480f283fb068423641fb820e073c0d741f1883a04020f7c1a7051107b61fa83ab06f507ae11781f483d3081c0fa401b800e006a021c40f0085033e20683fe812b033c04a41cb881e0fda0e4c4af08ad071e23b844c837b11dc22041b988ee10ca0dbc4a50895068e252843e83431294218419f899a12820cdc4cd08e5066625d8448830b12ec21e416d898e12d20b5c4d30961059e25482f881a3069c44a407381a201ca05fc0cb017d054613888b481ab069c312407f81b201fa059c0d5016505360d381b8816303540584147835607ea0a2c4190781050620c83be827f10641de4137834e06f2095c1a9039504760d481c6820f06a40e440fd835607fa04cc0d7013103260d581fc817b034c06440bb88261022020c1a7008102de0608064815f0ccc12981cc811701dc02b408984ba0bfc12b4071828206740a34061826e03a2027c31f0635005e2098017082e0f4a010c4950986128a00bc335066e005c198832b0042013c044808b00e205fc030408b8c2608ec30c406180c2005c11d8639078a190a044c0170176016c0cf81a1028a0c04185825b0832105c2bd857d0a660cfc07e4071833e02240c14021802e016c0cf81a106620514180830b04b60cac182817d02f60b1c24f808b009e0084038408b816e02bc317407186020c141638419082e15ec2be85790a66022c19f863e80430c0418282c70616016c12d84190826008430986190c2a186c11d80710b7d0086180830b00b6096c098862f0c7a170c31b8021046e038c2a940bb817604ac09886228177047430840b7847208ec31340af846e18da00bc337066a) (q (ReplayFast.packedGroup 6 0x162402f80be81e7161c29485cd031e16ea021c1a5031206340b48043019e14642c285c90b8e061c071819b019a03ca021c4e309ca13640cd80e30a1a010c2c1418d8b3a148c2b8818f0b2d062e0c681cb019e138c27384d90392056c2a3852109d2062c2aa41cb8ab615942ab85610a120a64207819784c20b4a0c6c5590a3e14d40c7855082c3083410b830d05820baa047c32307fa0f2c1f1835f070e023c110821d061a10141b183e90319023e19183fd06be0e1c0bf808e82b70b340e54145881e0b340b0408f82be047c000832307fa0f2c1af831b032e0f32000c32307fa0f2c1af81a9034e0f640478000823705740a2408f83ce09c413a400187fa0c8c1e5815f023600040d5835f044e064c1c58441034a056c0ae8039070e0acc1f983cf011d089e1fe83230796089c0af42a982ea0692139c0150f8d089e08d81670c1e00040ad8039056602320cbc2d7058a0bfc113416782ea11020b0c16709b2072a08dc11b06a9057e1578429078e06ac1f9819706be0c8c1fe8389079609cc0d482a9034e00040d283bb02be05840f380390566023a1f9c36305ae0bb405382c4855f0c8c1fe83cb08520d7c1c4827301220aa615482af07d30b5c174830c855f0f3c1b141e7855e079a1ecc3fd09710f1e21483c706c60b5c1fe835f06460e2413983cb07320f6418683d1031b0bb4048401d8a2e1474282850f0a22063400e43c786460ff41e5835f06460f1a1e6c3cd06c50f6619183fd07c60f2a1e3c3cd06350bae2028362857f0bac15f823f061907b625c81ed071d05be0d4833502de0c6a1dcc00511350e8635581130e31027e04f810286ab05dc0d2433982ba0d520a6c3fd064e05342148339070d02b61fe80ac873b1f7c3f381d10fc1063e0c7801c81db03b40778690828309dc0b088b30652050210ac48308c60c220dac36b06b6085424b826b03690e5e19a81ba86f7004432840f787c20c4418a838f06ae057c07b436386be0fca19fc4090506090c18e430787ae0f4c0ca840085f310ac02a42f3843e10a2128c30f078e0f5a04bc097011d09161288244854b076c1ac41cd860e053a0b7c335039a0f641798195073a05ba115c335052e0f5c159822a84d30d8c1bd41e385d609a418640d585de034a00fc321000e105406a801f012a0a9416d82ef03c60c32149c1a90991091e1498247023906d61b58283036a0b04064425f834e1232054c33104bd012602480a885cf100c1b2835d07d20ee417c42e5840a09ba10cc3c70431097e2018365074105961b5853c81c705a40718164847b097c11e401d85ce017c1cb801c8317062c17280be85a70334169833f008514e629c86c10f1a044c3cc402d85ca00b211ec2e3047903ce20880f281d315240748847022e1b922a4c7fb0d9e044c3f74545908a211c1d6884881d3044408786f481cf03a40738543832206922a0c117040e14fe1d6816c848b0914186453d857e032204fc46d036e027a29dc10f0dbd14e629c8117021e1ee229cc6cb02221b1229bc15d024102ee1b683690175078e13481e3029906ee1b583de81a7034c0dd43bd81a60ef210fc0d3043d077e06981de841f034c107424981a60922220c0d308810a0e06982828267034c09941d781a6075a00bc0d3002d00fe069803e8717034c1c5430d81a60c320d2c0d3034907e60e881b1111e07e2299c20b028d0ce60ae83388a4b001c25f4237846e07d228dc36d03dd08ee196823a8a070cc4281451584260d841c3450386ce0c6a25ec10d08530c8c25e42f7821e0bdc21445019106122a27ec46d020513ee087810089870db426144f986da13d60d484c2869b0cd41a644f3839e0d62276c10f0bc113ae13f843e89230ca424844e98a76155402f852089c30c941c644dd840222421ccc35f068500ee075803a81af0cc41e9839906a5034e06980d7011913460d484d084af04b412b825889b706540c14307860e023226bc2051121039e073815501d1134e3908729046a1c7a267c14501b222ca14ec35f06ca0a7225ac4cd0f8a12d443044cd899a21c415e87c6899b0ae415b87ce847b070411e44cb861e0c541c3415b82b6048222dc45b02011326196831a898f131c3ce8795056e1e4a263c803057a0aec40042c986de042a142c2c9058e0b5c14244c584ee05120a1c14309d102ce16e80b288870d9422142a7840a07da13ac275070d06ee0dd814d054a0a9a10ac2150299130e196804e80cb0c7c0324431835610c225cc31f097104ae19a812a88130d84204424186ce090220ac32d08290d6619a83588983001403b803887e70ff41f9442786220c3c09d824f0216109c142815d05f10196195809503c2019225fc1ab000512f61fe861e883b044425280ef083912ee086838c85470dac151446586d611920c2c185114912e61f083ca896b0aec43444b187fa0e1a257c2b903f112ae21a821b07da0e32254c2050dbd0a4619a829081030814087808082db05b406d44a781b603940804417882e0372252c12d0931100617880ba83f7122424981fa80cb0f841c7835702be0a7200ec401017e0074274404b80ca092c02583fa8763094c04a41fb8762080c0fd41df86d6077a124c3670491128e13f82b91121128615c8892815f0a5c05741f1825a07c224ec22f06ed07ee11781fa88b7116c1be4225840a1bea10fc21f0449) (ReplayFast.packedGroup 6 0x5be00681c082630cf40d383270c1a0a240f0800d0cd2107433a40f781760092065c01f03b203da012c0af004a0f1411480150f9d031e06580c6820f0a5c1ac834b02dd03360d4834c815f08a41394025815e05f408380250f6204c43e081110f7e065c3e180110e120334116419781de07c2066c0cd09a104c60838025045a1ec40d487c102220e9c03287c304ae19aa083c107045902be057802500e604c40fb822902fa08440778015032d08a614b825102dd08463db87db017a09fc3b241f78262052e1fe800106460d7c1e483d702961134221830305b610a408d83868263009403981f7042205f40988229046304440cd421183ee06a41d38065045507de0be815f860a04560ba815e804b01cc3c781f70f2e08c410880250f32080c0d485a3022a1e6c3c683ad025a116c006853907721992118c107042107de10881a9060a06a41d3806503ed02be118879504e61f5403981070fae09143ec8011015e1c32122c0ef0a821b241dc800d0ce105b61d6811102d9063e006818e847300543e442318f2a08c4139419b8406066c13e88c884630c7c0d48305074e18343eb87d900ca1ed40968671022212644578258845b00543dd4229802a1f2a108c0150f2107de006866483c3003433941dd915e19020d7c20503d5065e3e581970f650656008870a831f19b402886c682d70e643d54161840212f20afc35f000206941e483bb015a0e4c220860e826300543d94115804a1832083c1a9073101ce13687a5020e01cc00a82a50f8903de0d380f7004d02fe0ec83588177104c19583e1017e02ea085c13302e2063a083c7a500e61e4c08387bd0fa21d8c13f80d70fa603bc279802281af0cd41f0831f012a078414980d706ae0d4c18380f5053902ee1e9819507de02ec26d407380e619ba083c0150f8901ce00687a48053042c2134025804a1e6c3ca83c504321e72012c47708e600943c981310f2207441918799075a00a401e81e30f2a14e41e2817d0f3900a6145866506260144360402580521e44012806185161992012c3230f320c4c239847700a21b0410184690906118c0fb80250f3607cc10c84c6805300943cd8323063e0a2c3328795052204ac014830300c20f1438181610f39018613680110f1500a6186824503ba0c02012c3230f3211cc101847706260eb4012802903ea0a2c245866508420df40288538805300a43c880130e06018400a878a80530a2c332802508e60ee43608761045a09fc3ca402586461e6423b83ad072211cc10181f3063e0c9c189830f045e08e411882350f22057c083828b039e19941dc86c10452078c0d781150902000c0b58029004a0d1427f807309ed04c6187831107be1c0c124879b051a04a409882110f150a36136847704921e6c145866506461e641d6833b061e057c18883df02561e541e2879d02fa077c29c812500e2159a145c26d001a1e2a140c10f084509de13682770f5e05ec40b427782fe08f60be879e8087010c24f4021853600820e0c3c50ced008617181c1047a0084145427580221c32136c33701cd052e0a582d50bf2024211fc36109c107560ea823f04e9090e136831c82f3090c0bc4275828e0c54083409f8156027a131c2630df6043c40242638226079c368405f801212fa025c36b07f6012c02f4261910e1e02129c327036b00240da423388da0684443422781de05b210bc361042e08341f483bc84430fec16b837880bf092c123820b00be047210ec3c50e71067e104819e83c708240f141e7822e044437441e386e606ba0e5c38106b907260558281035d067e1a882ca83370dfc25c40c782e20692051c3f90836093c16b80a300d6031c163419782220d020c7c2690349042e127810a831b004400a86b282170c44187813b02160e0c1d1418b800a12fa0c4c00f002a19e20c3c43d055a05e6126830c82d30dac0f7416184a60f9a0afc3bf07d6041a066c0cd04a60f0a0adc19300c50516008874082870f144104135840622040d7827d039e07b2084c27d000103e619981a9086d0356003813903b603e406a810681f30a7c13140d78622035a079c33105cd038e1928514819f06ac28140cd84a60c02065c369026902fe1eb82f107a502f6088888105a2120a053c3c50fd9023e1d0810f02221ae2037c2ef05e20e7a02fc28d061900ce1278464803b1d7c35d82090e8900061fe832306be0f2c0af8001003a0574019831b068e0e6a019c15f003a057419183fd0796000402f827700660d1c2674033803a057c0ae83fd034a017c0ca8191006612e4262405f87fa0d7c0af8323079600740ae81a50322000418d840707a2017c1b1401d87fa12e400e405f80ce0244021c2ed0326029c05e402d8322005a00ec3fd06be0c8c1c383cb07c6058404781a5080e0d8c0bc82d7058a0c8c1fe83cb02be00041af861d070e0f8c0b0808f01f206942038179100e0d8c16b81e30326150c0c4837107ca0b84174818b008603cc0378299003a033416780cb017e14c42c685d300be1044130802c817f103406784e509ce067c0e484ad051608cc13080bf0a59032e2cc85c50afe033c0a180e280df0a640ad84d509be01bc084846f019e05a40c380cb017e051414580e3046616020c3c40f0a0e14bc0cb852682d3103c2cd8513032e1692079c1a5031203cc0ad84d509be01bc06785bd0a56)))) (q (q (ReplayFast.packedGroup 6 0xf407e836b035601340c740e781fa0124008818b0289012600a817f01ce012407e836b009a1e42073c17f009203f400887028093039c0a582c305460304024414b81ce03f41b5814b009a0054363414b802a039c07e836b0356052c087802b009a1f240cb80ed0f99052e07380fd06d601340b440e7802a05fc07380fd06d60654124814b00221aa4388810f032e08ec387414b81fa052a0b4c17d0f65039e07380fd02fe00440a2c00d0c9904ae196830481cf03f4073816902fe051413f8195025608040d984830c06004405a86a882570dac064814702560afa0b4c0fd02d1039e0bf80e682d305fc0a5c01102fa1c1a0a2c0110df904760d2813304d103f600a80fd072e007408e87f3003a14940a2411d829604720b2c00d0cf9052e00e836b035601440268145801a19ea08ec01d023a0e5c3fc411d803a04741cb81ab01da1ff208ec01d023a0dac02686cf10fe11b40d1876904fe229208ec17d06d601343f740fd802a007411480f780221c52056c1a5076a02b2079c36b01e6051c07e82c1041d03ce1268179041e0592076c2190b45023e1b581ab00330c8400c401d802a007202fc68f0d4e1294352402b83560dac013401d82fa00ac1b5801d009b0cd41ef401d82960134015801d03be092407b80e100e204ac07d808f0022003402f8652811f0924008808f001a197a047c3350022077c096800d07fe196c077864b04fe14d202ec32d043d0136015801d023a062c0dd80f2803b03b4015811d037609241b581ab02d20044027801d009a051200ec399011e061c3ae801d01de13cc02e4187832e04b435b875b09e6067a0a5c11d043d03b6015811d0376052c077801101da05a439640ed837609240d583990d5e1cd410480ec829706ec1b581ab0022013c399411d866a00aa025c36b06f20b04110824b07f6012c0eb811c81e700341bd40ed8d5e1cdc0e08734809b1ac40988744805705f40798211030e052c01580e10356014407d8169035610c4028804d001a078410c869e809b06ac2188051009a0dac422868b01da20ec0e981b50482093c1f340f38422061c07b80e9029600ac1b5822701e605a442a819703e103ce0fb83f9049e03ca0fbc00d045a07dc0f0869e83ef065c37b81f710ed08b6379887309d61e0a113c6e5108e07bc41d84eb0ef1061e01582268297061c0a5422783560e620a5c02b03560e6407484230295087e0d5821586d6013a108c1ab06d600ac027408586d60ea2015c085005605f4195833110921bdc43a810f01de0d020fbc52510b213ac3c341f18dd6216441d885507f2043c235820108c20684443877a805705f40158085001a07dc29281f10d1507de375815f107507c6006815f0c921494375411f867e000204bc00d0d2500ae0be8391010a03dc195802b01d2025c0cb815f0de5025e3728847108a15141048226805706b4006809702be1bcc35f80ef032e09fc086802b0851025e1b5868b000210f4143844d012d021604281ab00a20cc4006869e810b05f4187836b030e0214195811f107621540cb810d022212ac42b411f86560dac0c38085072205f418780e10356014407d804d023e003434d81e1032e10d410d83ed0975078634e841d0d35047e1b5868b01da21140e9811f036b15142a583eb086604fa0c3c00d0022062c32a408580120c3c042849706b610e40c340f781ee0cd40da411f8436047c19741dd8d6a1d5c0e0c1170a7d06d607b81b50de20704195886b02fa210c087801108d61d2422e83f90c06190443741c1836a1bc410081c110d605f4421810f08d611840ecc1a104c1070619580f6836b03dc1b581b5028e0cac435811f10da05f442181110022065c3a483f910dd06d618781b510a606ac100821b10da0cac435817d1086044422880510d31047e1fe84290996047c1cd416b80221d2207bc1ab06d6013c07b816b10d607040e5c17d108507060d5819702220e64436416b837605ac008817d0e6105be006865882d706ec0d580110eaa065c08883990ead057e08781dd01bd052e008872e8263043c0cb40f786d606ac02780f7049206ec008875881ef21bc1b581ab063600443a483f9049e072c07940f1821a035609d83d4817b02bc01280bd01aa0f1419b87ae81ab005405e80af004a0cd40e040bd804a035407b40af804a02bc05e801501e102f619a83310f9902be01280af026202f41f2814b01fe09da0a5c317066e1e7c00786670846014408786c28263005405740d5802a0cdc3d340af815e009406a814b02620c5c19a817d0f66065c087818e82970cd43e44131866a1e4207bc025066a1f1a078c33706621eb2073c0110e11035619b83350f4502f619b878a815f0cac012402b840200aa012c0e70049022e10f808a80e708540414025804a01cc3d783c50f4d01ce01280bd01ee01cc01280bd0f1602bc19e87ab051207bc3d680d50f4608d40078667110a1b0c10384ec81ab0c9c06a866701e2150406886c2817b04c4012878b015e08f43d0807302be1e8c0e8814b0f5602f413c889e82970cec0a5415f835205ac1018111090a11b425b849907ba0df409487ad075602a2098c0250f4d03de28d879e815f00943d4878b015e02ec3d040af8f5201cc0be879f0462057c3d54061834e0c9c2594025804a097c05780f7004a08a40308239026205ba0e0c3c50f9d) (q (ReplayFast.packedGroup 6 0x6c00b829706ee0d6411781cf00621fd4137820500461b42018c335002e04e40b24023802e0ee40b2401f875a142a00dc01701f9006600a8860802f005400f8229003a063400c80170036026c43580ef001a1a6417b86f1000a01dc225810d0681007e00c82290395006600a817d0032007c11481a701a203b401180ef02de0d04096810f0ded008e00b86f302be21d200fc229003a005c04a8019108a05fc068805101de02bc37280dd08c206dc0a5401980320194114801710aa03bc0ba816f068204b4086811110b202b442b401980820064114801e804309fc05782b90061007e00f803704fe005c00d805b003a05fc02880af11220034100805501de22a40b7802308c204b444c849b095e008413d40558de6015434d401f84fe08a400b801b003a218c077817f015e003420c80230d2e007c3774019803a0254114808104fe005c00d88450dca03bc00680190d1502561148840810309fc00e82051122014615c818c803f073c00f404180820142032c22910750146114877a80830104028800d003608a40bf80370d7e02ec3314037840a017c0408487006d0146114877880830074114877e806f09e40d9401f806e130404980eb082d006606e802308c2073c0d18453006d005e0bf80170032005400e80af00ca005c00f80e1001a032c34c401f8642069c00f804100a2210c10086f1021e0144378849110de19040ec846c80bf11b405a4017802a005a024c3b7024d005e02484f90092005c04b806500be003434a405f835201941d3812b065a0034352816100bd012600b80650615005e04b80650036005c02481a9076202541dc822f09860cb40d4883f10be1bb4087812d03ca081c182885c8093005c0328852802f005c1b684f5002e025c032801b01ae1bc402480bf10d90126024801a81af00140ca40bf822e066a024c1770239005e04b8017012a08bc1dc832d00ca0124095826301ae124c0fd822503e9012619686e90256081442781eb03ce118406f4017803a02bc04b8065003602fc4218781009201dc002801681af10ec09e84a680931bc40248205021e0394443847501b502fe04b801b003a02bc032884310de04b43c08049017701dc002844b021a108a024c6f1009208140878232812f02ec00e8065012d02ee032801d01ae218204bc00d0d4500c6448820100a9005e201832902ea0f4c2258031002e02a2032c01500ca02fc07a8107022a02ec04b4115822a02ec083845710ad045600e80af057204541d9835d06ea02a208ac12b022a02ec42c4115803a02bc0958115003602ec15c887f08da06dc44c84250402000413e88ab00aa1baa08ac0bb0ef503d605f801d015e019400a80f5020e003434b40f582f2041c42881a70642034402084910dde0804433810f110e07f432040bf803a02bc032801b01ea005407f8115024609fc2508107017e003434e4123820e003433141158572020407f811504fe1284448820100aa041c0914055800a01dc02883af05f2015416e84f0824702fc37a4115820e0ae404086bf00a204540b48784822b03fc08a40f5801a005400e80f504561a5a07ac107003a02bc0c786ef00a2006c03b800501fe0454225812301ea0ce20c7c1070efe09fc20c406580ca063c00a8107003a02bc0cb817d017620ea0cbc17d057209fc25088910402081400a8107108e1b940b3c1670851063e0c78064832b01dc225811906a9063e00e817d031e02ec41e418f82fa0074057818f03520054420418f84fe05f400a800d10821a340958051109a10fc3734065863e05f403284d1002a1de2032c015001a1de4330812b00c9006e00e801b031b05fc057418787920002083c32d020d060611a84ae82f31dfc00f877c82df037445781048033069c1b6801882db0d9403040e7866607ba00dc015003502b61af80ac8037006c07380110e920ee40b74161827a07ea073c01101ce08a40b0416988f6080c250889f091609f40e7842103d905860be874d08ae1cba073c17d003600440738169057204c43a5872f01de05b40b0873a82db0d7c0d3800904460c94259814c82c3000413e889102c20d020b4c01d002208a43a340e782fa02fe1af832b022a0d0a00dc01d01ce05a400d80110e921d4c3ab86b5040e003432c81db003e1d5407781dd08161d642308301113208bc0f4401b82d2039c00e801102da003400d82a50c89006e05f800d02f2060408b8207084a122c21688a3008a036c03680eb003611220c0c2a50cb905e6006801d054a195a0b6c7470d661d341038425091610b4444870082d3039c0b6801102d21aca0b6c0e702d200440738325034e05b42d1874e82db057c0be872e82d30cd419e414b82fa22ac3bc40e7803a039c0a5816d02d2004439e8743040e045c280842482db004439f416980221ac20a5c0e7002204c439d412b835204aa073c22901cd051622e80de826306a419a839881cf0074008818d0e8e1d2438082050945012627d86f0803b012400e80e701fb00543fc40e7803a012400883970e2d007602480e7003a119415180330496080407e8131088a00ac00a886b10de21b4077816c826303f400e846501ce092c019804900560054378886b026221ba07ec01d08ca039c12581810092013600a8842803b039c00e804906d6005402687c681cf05fc00e8275009305fc00a804901ce) (ReplayFast.packedGroup 6 0xd60d7805e805b119c088853a804720ac3f182291046008c36c83c5105a05f4140880c80470f04002c0050046000a012c0650fc1008e011802f006a06a4012802d0fe2210c00b8183033a01840b5402d806a0094011802f035200540274025800a05c40d2807d0232112a011c1ab04da06a4016800b01a606ac18b8035004a00b4136800b034e06a401c8057057209b40d48005002601bc1008203104e1dc413f802300b211040ba83c51051008e01180b309e101be15c826d0352224413f8770805b018403b8035000a022c0ce8077035606a4260806f005a057408c88a100c6060c17a826b01520952037c077000a112a030c0770a86056c0d2405784da06a400988248073004c40c403584da00e40d48035104a0f14029c17f105100d601a826d007200fe009800a807305ec017803501d2004410e8730806b00d403b81fe806b05cc0d2831902f609b418b800502aa055c03e8153006a00e402b8053056209c416f830d018600fc038806f012100fe138830d018602dc01f8090809f0f14051400b84521c7c39183c50e56013c390806100161c72030c1ab06d6009c03081270111013e03d80af009e1c9203dc723078a1cac198828900f61c72057c723078a1cac0df817d0e521c7c0f9871b0e4605fc3828181091e124c0cc813d0142040c05c810d015e1ab405f87270222023205fc091051e0a5417940af8e3e003c07e864f04be1c72044c17d04a61ab4393871b0082108c046407b8dfe1cac391827f02ea05fc38284a105721c9c05f88910d5a080403d404f8e460cac1f0822902361c841e983c50e56100c0bf83ef07e2022426980af009e0ae4277411b863e0cac3918431078a1caa005c6ff0236193c114800a8237023408d818b0d59046e391827f078a1cac0bf870502fa106438d40fd8e3e074439084d305c903a600b808c81b7028c405400b801e002a06cc2ad050d035e09982c881ab036c3f540d38026208a067c26d0fb903261e288168017002c38f40c78fe6005c42d40a38fde005c42540858276028c1fc824f083604ec06a808507e20e94033838502810316007867e814b003c343409981920fdc0a34097883e0322045c1590895012600786888053009c41a4019803201240638331019e00a404540498032005c00a812c8033006406380cf06620534014c36901aa04ec12780490051022e00b83c502c90136045802f009a005c00a812a809b00bc026404985f601241d1408b805e03f4045817d012d022e00a87ee805f08a400a802f014a005c07f80c502ca052c04c8295051e108c22b8281021a01a404586f8818b005c07f83c5029a058404c8295051e108c22b8281021a21b404586f0814b1fe41e287ff003a1fdc0bf801b0ed202bc201833104fe0f4c25081870ff501a60b1886c805f00bc00a80110e92023400b811c805f00bc0348017002a046a04cc091029e03140c1407b888210a2034c16f005f01a40174075878a1be2034c52501fe007405284db030601d41558098805f035c0688017064e069c07f80a509b6060c0c8807503260aac0488099052a001c0178069045e0a7c0b4828301b204dc100801501d2115c2f08864805f001c03d802f01a505de1e2887a82c70f1443c40d7864e069c00d85a3002a035a052c25f014901561b3805481f703ec0b1416f802a1fca0afc03104ca076c0af416b80261cc2050c2b9014105a614f825482cb00540088750829700540a54123802a00340914161802a0c2a0afc2470505053600a816a829700343504051835a014209cc35f0961044e13687e481f3044c27e40e7878a1a62046c26d011a08a4227408d81ce09b404640e7802609b4008813901ce02ec3ef87e101b61fac12487e301f21fa424e849481cf036c3f5836501ce1f8209cc26d0022029a02ac39500a904b61e2886882570f14425412787fa03aa091c3c50d4104761e287508237216c1e2885281d7038c12180ea822f045c0f14115834e0362022c11704120112083c0db0ed503de104811708e206e41ee401f8156007a07ac23503d103ae01b811b01c5027e087809e81b70e44114801b80ca03ac3fb80db04da006c3f040eb80ca036c00e80e584da1f8206dc06501af02543fc40c1857a02fe15381c7115502ee3b3827f0fbd01ae14a825d00d502b610481c881370a1424f408d80221f92032c0bb015a01940f9809b04da02fc05e81810572122c24788ad0332005405087df017202343b3809304fe021a05fc26d02fe0f1400a87ec80cb01940df826d00aa0cac0d58215010102ee136845e8137097c04d40ad84da115204dc26d03110196136806481030cac1f0830680cb00543f1405580aa020402a809b00c9029606081cc8137007404bc015012b0f143ff4081802a1fda032c7f9002a01563f1805500b705fc3f683c50fc901563c587e10fca01540d5800f091a19e202ac7e1073a1f7c007867903161d9c366827f0309014613384a88083044c08b87dc806f084c11f403184160752011c2d9014900861af814c803708a400d8015002e03da00dc0170046006c0188021002a005c367801d00a2005c0bf80af10fe11b40db88ab0ed1008600a801d004100c60188015003a006c02880170ffa1b3c0b687f309ae09fc3b44031802a007400d802181a2005c3f9817f001a19ec0108768804700540be87ee8037))) (q (ReplayFast.packedGroup 6 0x7c023801d00120824020847d069e0eac0e781d1071e012200fc07d003d0076023801d1029007e023804102890076023880f0492013a00dc04f101d005e00b800904120e4402f84871132020c07a80230026000c1e28081105d005e00482090722011c016880f078a000c009802300e6066c024400b835a011c016800b101e015c00b80288017006c005824b003a04a4033806d008a068407c401d9162040200dc8b1025d005e00e80470492204c404881500921b4c1d684f3022d004e00e826d0012003401580470036204c40a8049075a074408b80130da6002c00b80f3051e094200dc009003a011c00c818b00350036004801104da007440d803f0019006e0168422802f007413681ab06d60c6c19a8009002e001400cc00f08ae1a1a00bc01d04da011c01c4011803a011c1b5816d0022023c154801702da09b400e8019004a09b400e80470022094c016808f00320024092816d02fe02c400d842310262054369876d003e012200dc26d003a00343d34019811e094c00e8047002204940b6826d009601e4018807100fe03ea00bc3eb0a6604fa008c25302da0ff407580e3006e0eec090400d80320044006804302fe06ac08f87a1002e00ea00cc065011a00cc3c54011808e115c0bf879e801b05fc3d5400984da00444128029002209b43b8801101ca09b4004801b001a202c412817f0f4602d423681b711560ae400c4009802209b400c88250012209c136800d1016115c072401b801a1b94136802f0dad002600482b705720082008c02f01c200340084019801a0064070802f0021006600c826d0045006613687e1001a202c41283c50006108c08781110dae209c00bc21b02cd004642183c501b50036006804702fa048c12f8010801b011c008800d04be1a62008c047002e00440028160802f0f140088047000a005c0be87fe802f0f1400b801a802301bc034801102fa01d2008c17b008e004400c8017096a0f1443484d704fe1e2200cc17d01290046023801d012a011c0f98019002101a602380ff00f62184034814c80f7011c378806f00f60a9c24588a308fe1084042886d02160532042c7f9081604d4077886a80f7011c3fc801702f61332037c853008e0f140634069908602140084049808e2042021c013001500e6007818b0cfd002e136800a804f0014062401b8452052a008c0110216011c008836f003a05ec00d8027013201bc17e821701220bd402140278606083404b401b819a00461148053002221bc023801d02ed004602480530036004403d806906de06ac0438089007202ac1e28853004e03dc4354039878a00e43784089808e149400680e6810f011c00e808710b614940a54087808e0074438827f087e00e437c4069808e0074034407b80f6014c0bd83c50f8d01ee0238053003a05ec3e74011808e014c00e807b00221d4203dc3c500a61d24008c011008d00e60b8803880df011c00e825b0135014e00a80468093011c0838017002a0124114878880930f141148780808f09b40248053008e1b6c035c00507e9018e0b6802880c305fc0144053845205f40374051840601440028686808f05ec3d3804704522092023c05304da011a029c26d009305f4014c3c50007000c0d3848d04520124414400390421fb403d800300a6018437140038fda018c371807b000600a4410400380f606ac007806b0005018e11480611051014e0118205010e120c23181f5046e0c240e1800b1072018c02980f1102d021e01181ad010d014e46481ad00a5021e41082050366014e029877680c7018c1ed407d8c0602d203dc229105101e6193815e80ef0c8c09c406b800e1a22030c00f000a1a22014c1ab0026002c3bb806100520744140881702f6035c08587af021a02b441b406186de0d8440b8457106d01760bf87a1026200fe40c803f00ba062c030405d8daa1f7c02e880900d6208415d809f0edd01ae36a805d10121f7c22b881d0fbe1dbc084841880bb05f40a1403f903200fc1e2882100ba05f4404405d8046206402e881f0302123c2498199027a028408280b9025201ac048405d878a20843ef8457103a0cc4201818707a5014e419827f1041002600488190ee209fc26e805c80130454004402180a61e8a004c2a104460024010806f90520f14412405d878a059c414403b80ba05fc191803b0d8605f40378201085214dc09c406f82fe06fc0be879f000209f401281b300c7121c02f403b800209f41cc803b00c6008c15c84d680c706fc0be800104fa0e641af802500c6017c243849b0366071410082b504f5018e3b6832b102207440c2403b800209f437080630076008a031c2b9046a07e419586dc807706fc1af800104fa06b4012800f0c8e0cac36e817503a2004c0d8800b091206f421d86bd034a10f404380dd00f20364049803a80c3003c3404021864a0d7c0f78021069204e2023c773008e004c22c800b04be206c104810b1061011e0be883302e202ac00984590016097c40d80c10046069406b813300f204340318047017210bc0cc809c80bb0cc41cc40598916124c451813d01be040c067404f804606b41e288170262013a02bc1a9007a0cb406780590046032c40483c500ae205a02cc05d0191015e1828813005a066a027c8131012203c027879f08f6122c23f81490ed9013e407817f019100e60d2811901ad) (q (ReplayFast.packedGroup 4 0x2c00180228017044c136801b014d0026003811304da1f7c3f48003004602ec2504003822602341368009078a0e5c001400983e606ac13680550049001e0178005845200140298008800b0014114804d019d0016008826d002a0006000800d0046007400f801700050006006801d0002018405e4001800a00740068023078a000c000827d0572034402380070eda111c3694007845200240078005064a00741e2800302ea0ff40d2800d00020d7c068842305020434323838d0712001c0a88478800b002c02388130452002400c800505021b7a006c00d0026086c00e83c502ce000a009c00d04520024005818b014900360d58229003a00341e2800301da004a006c1ab0452002400e83c5000600ec006401f878a0076023880f0452002403582810db5005e00b801d00161dd400dc1f302fe02f415c800102ea069413e88910402006a00ec1f304fe08a4004800f02ea06940bf80bd057222441008051003710a40ae8076802f002c40e805d1035004611480088017115c0238017102a08a400480110046002c404880f06e20f14001817f0f3e060402c80d100590046023800b1012203c0088028802f011c407800b00c62022005c00b008e115c36980470452009c004400b807a0dc400e80170016008c00d83350069006e023801a803b) (ReplayFast.packedGroup 1 0x1c1368001000a00bc001811304da035413680628007001c136805b04da001c3ef878b0012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14201 : (runProg 6 (evenMask 217) (s14201,get4 s14201 0) p14201).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h57 h69 h75 h89 h105 h122 h123
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u73 := (R u89 (R u75 (R u65 Z446 65) 75) 89)
  have u11 := (R u75 Z512 75)
  have u25 := (R u89 Z1254 89)
  have u91 := (R u123 (R u89 (R u75 Z1402 75) 89) 123)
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
  have u59 := (R u123 Z2999 123)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u90 := (R (R (R u89 (R (R Z1304 u73 73) u81 81) 89) u91 91) u121 121)
  have u93 := (R (R (R u89 (R (R Z1306 u73 73) u81 81) 89) u91 91) u121 121)
  have u26 := (R u90 Z1307 90)
  have u92 := (R u122 (R u90 (R u89 Z1337 89) 90) 122)
  have u94 := (R u122 (R u90 (R u89 Z1340 89) 90) 122)
  have u82 := (R u122 (R u90 (R u89 Z1342 89) 90) 122)
  have u74 := (R u122 (R u90 (R u89 Z1343 89) 90) 122)
  have u29 := (R u93 Z1466 93)
  have good : Claims4 f s14201 := ⟨⟨⟨⟨⟨⟨(R u65 Z23 65),(R (R Z7539 u82 82) u105 105),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1924,(R Z3236 u59 59),(R Z6324 u105 105)⟩,⟨Z403,(R Z2162 u58 58),Z3633,Z6808⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R u112 Z2475 112),Z5028,(R Z7044 u74 74)⟩,⟨(R u93 Z1512 93),Z2772,Z5565,(R (R Z7258 u74 74) u105 105)⟩⟩,⟨⟨⟨Z178,Z7596,Z178,Z178⟩,Z1967,Z3328,Z6476⟩,⟨(R (R (R Z644 u5 5) u9 9) u29 29),(R u48 Z2259 48),Z3719,Z6855⟩,⟨(R (R Z1142 u82 82) u94 94),(R u113 Z2551 113),Z5206,Z7099⟩,⟨(R u96 Z1656 96),Z2835,(R Z5699 u91 91),Z7413⟩⟩,⟨⟨⟨Z262,Z7652,Z262,Z262⟩,Z2006,Z3420,Z6676⟩,⟨(R u75 Z761 75),Z2335,Z3829,(R Z6932 u82 82)⟩,⟨Z1197,Z2647,(R Z5358 u91 91),Z7131⟩,⟨Z1770,Z2891,Z5830,Z7448⟩⟩,⟨⟨⟨Z346,(R Z7769 u105 105),Z346,Z346⟩,(R u48 Z2038 48),Z3495,(R Z6752 u74 74)⟩,⟨Z936,Z2401,Z3881,Z6967⟩,⟨(R u96 Z1247 96),(R u113 Z2713 113),Z5414,(R (R Z7188 u74 74) u82 82)⟩,⟨Z1854,(R u123 (R u122 Z3080 122) 123),Z6056,(R Z7492 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z7568,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1943,Z3261,(R Z6368 u82 82)⟩,⟨(R (R (R Z484 u2 2) u9 9) u26 26),Z2189,Z3641,Z6817⟩,⟨(R u93 Z1077 93),(R u112 Z2482 112),Z5087,Z7072⟩,⟨Z1572,Z2782,Z5576,(R Z7264 u74 74)⟩⟩,⟨⟨⟨Z182,Z7604,Z182,Z182⟩,Z1973,Z3337,(R Z6576 u105 105)⟩,⟨(R (R Z666 u69 69) u73 73),(R u112 Z2274 112),Z3759,Z6886⟩,⟨Z1148,(R u113 Z2602 113),Z5301,Z7103⟩,⟨(R u113 (R u65 Z1701 65) 113),Z2839,(R Z5707 u91 91),Z7417⟩⟩,⟨⟨⟨Z284,Z7656,Z284,Z284⟩,Z2015,Z3446,Z6722⟩,⟨Z774,(R Z2346 u105 105),Z3859,(R Z6939 u105 105)⟩,⟨(R u32 Z1210 32),Z2660,(R Z5362 u91 91),(R Z7138 u105 105)⟩,⟨(R Z1814 u67 67),(R u122 (R u90 Z2988 90) 122),Z5852,Z7455⟩⟩,⟨⟨⟨(R Z351 u67 67),Z7775,(R Z351 u67 67),(R Z351 u67 67)⟩,(R u112 Z2058 112),Z3521,Z6781⟩,⟨(R (R (R Z988 u67 67) u81 81) u91 91),(R u112 Z2428 112),Z3886,(R Z6975 u105 105)⟩,⟨(R u32 Z1418 32),(R u113 Z2720 113),(R Z5453 u91 91),(R (R Z7206 u74 74) u82 82)⟩,⟨Z1866,Z3108,Z6112,(R Z7496 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z7572,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,Z1955,(R u48 (R u32 Z3284 32) 48),Z6404⟩,⟨(R (R u75 (R (R Z564 u67 67) u73 73) 75) u91 91),(R u123 Z2232 123),Z3668,Z6823⟩,⟨Z1102,(R u113 Z2507 113),(R Z5136 u91 91),Z7078⟩,⟨(R u96 (R u93 Z1600 93) 96),Z2787,(R Z5669 u91 91),(R Z7402 u82 82)⟩⟩,⟨⟨⟨Z186,(R Z7613 u105 105),Z186,Z186⟩,Z1980,Z3378,Z6600⟩,⟨(R (R Z718 u74 74) u94 94),(R u112 Z2286 112),Z3794,Z6891⟩,⟨Z1167,(R u123 (R u113 Z2612 113) 123),Z5312,(R Z7111 u105 105)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z2866,Z5787,Z7424⟩⟩,⟨⟨⟨Z293,Z7733,Z293,Z293⟩,Z2020,Z3456,Z6736⟩,⟨(R u48 (R u32 Z797 32) 48),(R u48 Z2362 48),Z3866,(R (R Z6952 u82 82) u105 105)⟩,⟨(R u32 Z1221 32),Z2672,Z5390,Z7144⟩,⟨Z1821,(R u123 Z3033 123),Z5870,(R Z7461 u105 105)⟩⟩,⟨⟨⟨Z377,(R Z7781 u105 105),Z377,Z377⟩,(R u112 Z2067 112),Z3572,(R Z6786 u105 105)⟩,⟨Z1005,(R u112 Z2433 112),Z4656,(R Z7002 u105 105)⟩,⟨(R u93 (R u89 Z1503 89) 93),Z2734,(R Z5525 u91 91),(R Z7218 u74 74)⟩,⟨Z1870,(R u93 Z3147 93),(R Z6144 u105 105),(R (R Z7505 u82 82) u105 105)⟩⟩⟩,⟨⟨⟨⟨Z158,Z7588,Z158,Z158⟩,Z1959,(R u112 (R u96 Z3310 96) 112),Z6436⟩,⟨(R (R Z617 u74 74) u92 92),(R u48 Z2243 48),Z3701,(R Z6849 u105 105)⟩,⟨Z1124,(R u113 Z2516 113),Z5177,(R Z7090 u82 82)⟩,⟨(R u32 Z1636 32),Z2815,(R Z5685 u91 91),(R Z7406 u82 82)⟩⟩,⟨⟨⟨(R Z190 u67 67),Z7629,(R Z190 u67 67),(R Z190 u67 67)⟩,Z1993,Z3399,(R Z6640 u105 105)⟩,⟨Z724,Z2313,Z3817,Z6896⟩,⟨Z1188,(R u113 Z2617 113),Z5336,Z7117⟩,⟨Z1761,Z2876,Z5816,Z7429⟩⟩,⟨⟨⟨(R Z298 u69 69),Z7737,(R Z298 u69 69),(R Z298 u69 69)⟩,Z2027,Z3467,(R Z6741 u105 105)⟩,⟨(R u112 (R u96 Z823 96) 112),(R u112 Z2378 112),Z3875,Z6963⟩,⟨(R u96 Z1238 96),Z2679,Z5402,(R Z7154 u105 105)⟩,⟨Z1847,(R u123 (R (R Z3051 u91 91) u121 121) 123),Z5980,(R Z7470 u105 105)⟩⟩,⟨⟨⟨Z385,Z7790,Z385,Z385⟩,(R u57 Z2089 57),Z3615,(R Z6793 u82 82)⟩,⟨(R (R Z1037 u82 82) u92 92),(R u48 Z2471 48),Z4875,Z7008⟩,⟨(R u93 Z1508 93),Z2754,Z5561,(R Z7229 u74 74)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z3182,(R (R Z6208 u74 74) u105 105),(R (R Z7532 u82 82) u105 105)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81),(R Z7545 u82 82),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81)⟩,Z1930,(R u123 Z3248 123),Z6336⟩,⟨Z405,(R u122 Z2176 122),Z3635,Z6810⟩,⟨(R (R (R (R Z1067 u5 5) u17 17) u29 29) u53 53),(R u112 Z2478 112),Z5053,(R Z7068 u82 82)⟩,⟨(R (R u93 Z1516 93) u94 94),Z2773,Z5570,(R Z7259 u74 74)⟩⟩,⟨⟨⟨Z179,Z7597,Z179,Z179⟩,Z1969,Z3331,Z6480⟩,⟨(R u93 Z647 93),(R u48 Z2261 48),Z3721,(R Z6856 u105 105)⟩,⟨(R (R Z1143 u82 82) u94 94),(R u122 (R u113 Z2553 113) 122),(R Z5251 u91 91),(R Z7100 u105 105)⟩,⟨(R u96 Z1657 96),Z2836,(R Z5702 u91 91),Z7414⟩⟩,⟨⟨⟨Z267,(R Z7653 u105 105),Z267,Z267⟩,Z2007,Z3433,Z6700⟩,⟨(R u75 Z763 75),Z2341,Z3830,Z6933⟩,⟨Z1198,Z2648,(R Z5359 u91 91),Z7132⟩,⟨(R u3 Z1772 3),Z2892,Z5831,Z7449⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z7770,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,(R u48 Z2044 48),Z3496,(R Z6755 u74 74)⟩,⟨Z941,(R u48 Z2406 48),Z3882,Z6970⟩,⟨Z1250,(R u113 Z2714 113),Z5416,(R Z7194 u74 74)⟩,⟨Z1856,(R u123 (R u122 Z3081 122) 123),(R Z6076 u105 105),(R Z7493 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z7569,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,Z1951,Z3264,(R Z6384 u82 82)⟩,⟨(R u75 Z545 75),(R (R Z2214 u11 11) u59 59),Z3661,Z6820⟩,⟨(R (R Z1091 u69 69) u81 81),(R u112 Z2484 112),Z5098,Z7073⟩,⟨(R u32 Z1578 32),Z2784,Z5581,(R Z7398 u82 82)⟩⟩,⟨⟨⟨Z183,(R Z7605 u105 105),Z183,Z183⟩,Z1975,Z3339,Z6580⟩,⟨Z676,(R u112 Z2275 112),Z3760,(R Z6887 u82 82)⟩,⟨Z1160,(R u123 (R u113 Z2603 113) 123),Z5302,Z7106⟩,⟨(R u113 (R u65 Z1704 65) 113),Z2840,Z5760,Z7418⟩⟩,⟨⟨⟨Z285,Z7659,Z285,Z285⟩,Z2016,Z3447,(R Z6731 u74 74)⟩,⟨(R u48 (R u32 Z787 32) 48),(R Z2347 u105 105),Z3860,Z6941⟩,⟨(R u32 Z1216 32),Z2668,Z5378,Z7139⟩,⟨(R Z1815 u67 67),(R u122 (R Z2993 u121 121) 122),Z5859,Z7456⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),(R Z7776 u105 105),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,(R u112 Z2061 112),Z3522,Z6783⟩,⟨Z989,(R u112 Z2429 112),(R Z4512 u91 91),Z6992⟩,⟨(R u32 Z1420 32),(R u113 Z2724 113),Z5480,(R (R Z7211 u74 74) u82 82)⟩,⟨Z1867,(R u57 Z3117 57),Z6124,(R Z7497 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z7573,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,Z1956,(R u112 (R u96 Z3300 96) 112),Z6416⟩,⟨Z565,(R u75 Z2233 75),Z3670,Z6839⟩,⟨Z1105,(R u113 Z2509 113),(R Z5137 u91 91),(R Z7082 u82 82)⟩,⟨(R u96 (R u93 Z1601 93) 96),Z2795,(R Z5671 u91 91),(R Z7403 u82 82)⟩⟩,⟨⟨⟨Z187,(R Z7617 u105 105),Z187,Z187⟩,Z1984,Z3380,(R Z6604 u105 105)⟩,⟨(R (R Z720 u74 74) u94 94),(R u112 Z2287 112),Z3810,Z6892⟩,⟨Z1177,(R u113 Z2613 113),Z5332,Z7112⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z2867,Z5795,Z7425⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z7734 u105 105),(R Z294 u69 69),(R Z294 u69 69)⟩,Z2022,Z3460,Z6738⟩,⟨(R u112 (R u96 Z813 96) 112),(R u48 Z2364 48),Z3868,Z6959⟩,⟨(R u96 Z1229 96),Z2675,Z5392,(R Z7145 u105 105)⟩,⟨Z1834,(R u123 (R (R Z3047 u91 91) u121 121) 123),Z5871,Z7462⟩⟩,⟨⟨⟨Z378,Z7782,Z378,Z378⟩,(R u112 Z2070 112),Z3575,Z6788⟩,⟨Z1014,(R u112 Z2435 112),Z4720,Z7003⟩,⟨(R u93 (R u89 Z1504 89) 93),Z2748,Z5547,(R (R Z7220 u74 74) u105 105)⟩,⟨Z1871,(R Z3152 u121 121),Z6152,(R Z7522 u82 82)⟩⟩⟩,⟨⟨⟨⟨Z159,(R Z7590 u105 105),Z159,Z159⟩,Z1960,Z3318,Z6448⟩,⟨Z618,(R u48 Z2247 48),Z3704,Z6850⟩,⟨Z1125,(R (R u113 (R Z2521 u81 81) 113) u121 121),Z5189,Z7095⟩,⟨(R u32 Z1642 32),Z2819,(R Z5686 u91 91),(R Z7407 u82 82)⟩⟩,⟨⟨⟨(R Z192 u67 67),Z7643,(R Z192 u67 67),(R Z192 u67 67)⟩,Z1996,Z3412,Z6656⟩,⟨Z739,Z2314,Z3823,Z6897⟩,⟨Z1190,Z2628,Z5338,Z7128⟩,⟨Z1762,Z2879,Z5826,Z7444⟩⟩,⟨⟨⟨Z300,Z7740,Z300,Z300⟩,Z2028,Z3488,Z6742⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R u112 Z2385 112),Z3877,(R Z6964 u105 105)⟩,⟨(R u96 Z1241 96),Z2680,Z5407,Z7158⟩,⟨Z1848,(R (R Z3075 u58 58) u59 59),Z6008,Z7474⟩⟩,⟨⟨⟨Z386,Z7793,Z386,Z386⟩,(R (R Z2105 u9 9) u33 33),Z3616,(R Z6797 u82 82)⟩,⟨(R (R Z1039 u82 82) u92 92),(R u112 Z2472 112),Z4900,(R Z7017 u105 105)⟩,⟨(R u93 (R u89 Z1509 89) 93),(R (R Z2755 u50 50) u53 53),Z5562,(R Z7248 u74 74)⟩,⟨(R Z1920 u69 69),(R Z3184 u58 58),(R Z6212 u74 74),(R Z7534 u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z62 65),(R (R Z7547 u82 82) u105 105),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1931,(R u123 Z3249 123),(R Z6352 u82 82)⟩,⟨Z472,(R u122 Z2179 122),Z3637,(R Z6811 u105 105)⟩,⟨(R (R (R (R Z1068 u5 5) u17 17) u29 29) u53 53),(R u112 Z2479 112),Z5071,Z7069⟩,⟨(R u32 Z1534 32),Z2776,Z5571,(R Z7260 u74 74)⟩⟩,⟨⟨⟨Z180,(R Z7598 u105 105),Z180,Z180⟩,Z1970,Z3333,Z6556⟩,⟨(R u93 Z654 93),(R u112 Z2269 112),Z3756,(R Z6864 u105 105)⟩,⟨(R (R Z1146 u82 82) u94 94),(R u113 Z2554 113),(R Z5257 u91 91),Z7101⟩,⟨(R u96 (R (R Z1658 u92 92) u94 94) 96),Z2837,(R Z5704 u91 91),Z7415⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z7654,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,Z2009,Z3434,Z6713⟩,⟨(R u75 Z767 75),(R Z2343 u105 105),Z3831,Z6934⟩,⟨Z1199,(R (R Z2649 u50 50) u51 51),(R Z5360 u91 91),Z7133⟩,⟨(R u3 Z1774 3),(R u57 (R u49 Z2910 49) 57),Z5837,Z7453⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z7771,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,(R u48 Z2047 48),Z3510,(R Z6779 u82 82)⟩,⟨(R u3 Z942 3),(R u48 Z2410 48),Z3883,Z6973⟩,⟨(R (R Z1385 u11 11) u59 59),(R u113 Z2718 113),Z5417,(R Z7196 u74 74)⟩,⟨Z1860,Z3105,Z6080,(R (R Z7494 u82 82) u105 105)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z7570,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,Z1953,(R u48 (R u32 Z3274 32) 48),(R Z6388 u82 82)⟩,⟨(R (R u75 (R (R Z559 u67 67) u73 73) 75) u91 91),(R u123 Z2223 123),Z3665,Z6821⟩,⟨Z1095,(R u112 Z2487 112),Z5108,(R Z7075 u105 105)⟩,⟨(R u32 Z1579 32),Z2785,Z5586,(R Z7399 u82 82)⟩⟩,⟨⟨⟨Z184,Z7611,Z184,Z184⟩,Z1976,Z3372,Z6584⟩,⟨Z695,(R u112 Z2279 112),Z3762,Z6888⟩,⟨Z1161,(R u113 Z2604 113),Z5308,Z7108⟩,⟨Z1712,Z2841,Z5779,Z7419⟩⟩,⟨⟨⟨Z287,Z7662,Z287,Z287⟩,Z2018,Z3449,Z6733⟩,⟨(R u48 (R u32 Z793 32) 48),(R u48 Z2360 48),Z3861,(R Z6946 u82 82)⟩,⟨(R u32 Z1218 32),Z2670,Z5381,Z7140⟩,⟨(R Z1817 u67 67),(R u123 Z3030 123),Z5862,Z7457⟩⟩,⟨⟨⟨Z353,(R Z7777 u105 105),Z353,Z353⟩,(R u112 Z2064 112),Z3524,Z6784⟩,⟨Z992,(R u112 Z2431 112),Z4620,(R Z6994 u105 105)⟩,⟨(R u32 Z1431 32),(R u113 Z2725 113),Z5505,(R Z7215 u74 74)⟩,⟨Z1868,(R u93 Z3141 93),Z6136,(R Z7500 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z7574,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,Z1957,(R u112 (R u96 Z3306 96) 112),(R Z6424 u105 105)⟩,⟨(R Z590 u11 11),(R u123 (R u75 Z2234 75) 123),Z3684,(R Z6841 u105 105)⟩,⟨Z1111,(R u113 Z2511 113),Z5164,(R Z7086 u82 82)⟩,⟨(R u96 (R u93 Z1602 93) 96),Z2796,(R Z5679 u91 91),(R (R Z7404 u82 82) u105 105)⟩⟩,⟨⟨⟨(R Z188 u67 67),Z7622,(R Z188 u67 67),(R Z188 u67 67)⟩,Z1989,Z3394,Z6608⟩,⟨(R Z721 u94 94),Z2295,Z3813,(R Z6894 u105 105)⟩,⟨Z1178,(R u123 (R u113 Z2615 113) 123),Z5333,Z7113⟩,⟨Z1749,Z2870,Z5813,(R Z7427 u105 105)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z7735,(R Z295 u69 69),(R Z295 u69 69)⟩,Z2024,Z3462,Z6739⟩,⟨(R u112 (R u96 Z819 96) 112),(R u112 Z2375 112),Z3873,Z6961⟩,⟨(R u96 Z1232 96),Z2676,Z5395,(R Z7152 u105 105)⟩,⟨Z1845,(R u123 (R (R Z3048 u91 91) u121 121) 123),Z5874,(R Z7468 u105 105)⟩⟩,⟨⟨⟨Z379,Z7783,Z379,Z379⟩,(R u112 Z2073 112),Z3579,Z6789⟩,⟨Z1034,(R u112 Z2436 112),(R Z4848 u91 91),Z7004⟩,⟨(R u93 (R u89 Z1505 89) 93),Z2749,Z5548,(R Z7222 u74 74)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z3158,Z6156,(R (R Z7524 u82 82) u105 105)⟩⟩⟩,⟨⟨⟨⟨Z160,Z7592,Z160,Z160⟩,Z1962,Z3322,Z6460⟩,⟨(R (R (R Z639 u5 5) u9 9) u29 29),(R u48 Z2248 48),Z3708,Z6851⟩,⟨Z1131,(R u113 Z2549 113),Z5192,Z7097⟩,⟨(R u96 Z1645 96),Z2827,(R Z5692 u91 91),(R Z7410 u82 82)⟩⟩,⟨⟨⟨Z247,Z7644,Z247,Z247⟩,Z2002,Z3417,Z6660⟩,⟨(R Z745 u11 11),Z2315,Z3827,(R Z6904 u74 74)⟩,⟨Z1195,Z2645,Z5339,Z7129⟩,⟨Z1763,Z2887,Z5827,Z7445⟩⟩,⟨⟨⟨Z310,(R Z7749 u105 105),Z310,Z310⟩,Z2029,Z3491,Z6743⟩,⟨(R (R (R (R Z907 u2 2) u17 17) u26 26) u50 50),(R u112 Z2387 112),Z3878,Z6965⟩,⟨(R u96 Z1242 96),(R u113 Z2708 113),Z5408,Z7159⟩,⟨Z1851,(R Z3077 u59 59),Z6012,(R Z7489 u82 82)⟩⟩,⟨⟨Z391,Z2136,Z3620,(R (R Z6799 u82 82) u105 105)⟩,⟨(R (R Z1041 u82 82) u92 92),(R u112 Z2473 112),(R Z5001 u91 91),(R Z7038 u74 74)⟩,⟨(R u93 (R u89 Z1510 89) 93),(R (R Z2757 u50 50) u53 53),Z5563,(R Z7249 u74 74)⟩,⟨(R Z1922 u69 69),(R u122 Z3189 122),Z6300,(R Z7535 u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z65 65),(R (R Z7551 u82 82) u105 105),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1934,(R u123 Z3250 123),(R Z6356 u82 82)⟩,⟨(R (R (R Z483 u2 2) u9 9) u26 26),(R (R Z2184 u74 74) u105 105),Z3639,Z6813⟩,⟨(R u93 Z1070 93),(R u112 Z2481 112),Z5072,Z7070⟩,⟨(R u32 Z1535 32),Z2781,Z5575,(R Z7261 u74 74)⟩⟩,⟨⟨⟨Z181,Z7600,Z181,Z181⟩,Z1972,Z3335,Z6572⟩,⟨(R u93 Z660 93),(R u112 Z2273 112),Z3758,(R Z6865 u105 105)⟩,⟨(R (R Z1147 u82 82) u94 94),(R u122 (R u113 Z2556 113) 122),Z5291,Z7102⟩,⟨(R u113 (R u65 Z1695 65) 113),Z2838,(R Z5706 u91 91),(R Z7416 u105 105)⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z7655,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,Z2014,Z3441,Z6718⟩,⟨(R u75 Z768 75),(R Z2344 u105 105),Z3854,Z6937⟩,⟨Z1200,Z2659,(R Z5361 u91 91),Z7137⟩,⟨(R Z1813 u67 67),(R u122 (R u90 Z2987 90) 122),Z5849,(R Z7454 u105 105)⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z7772,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,(R u48 Z2050 48),Z3517,Z6780⟩,⟨(R (R (R Z986 u67 67) u81 81) u91 91),(R u48 Z2411 48),Z3885,Z6974⟩,⟨(R (R (R Z1386 u11 11) u25 25) u59 59),(R u113 Z2719 113),Z5427,(R (R Z7202 u74 74) u82 82)⟩,⟨Z1865,(R u57 Z3106 57),Z6084,(R Z7495 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),(R Z7571 u105 105),(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,Z1954,(R u48 (R u32 Z3280 32) 48),Z6402⟩,⟨(R (R u75 (R (R Z562 u67 67) u73 73) 75) u91 91),(R u123 (R u75 Z2225 75) 123),Z3666,(R Z6822 u105 105)⟩,⟨Z1101,(R u113 Z2506 113),Z5113,Z7076⟩,⟨(R u32 Z1581 32),Z2786,(R Z5668 u91 91),(R Z7401 u82 82)⟩⟩,⟨⟨⟨Z185,(R Z7612 u105 105),Z185,Z185⟩,Z1977,Z3376,Z6588⟩,⟨Z697,(R u112 Z2285 112),Z3763,Z6889⟩,⟨Z1164,(R u113 Z2605 113),Z5309,Z7109⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z2862,Z5785,Z7422⟩⟩,⟨⟨⟨Z289,(R Z7668 u105 105),Z289,Z289⟩,Z2019,Z3452,Z6735⟩,⟨(R u48 (R u32 Z796 32) 48),(R u48 Z2361 48),Z3864,(R Z6950 u82 82)⟩,⟨(R u32 Z1219 32),Z2671,Z5389,Z7141⟩,⟨Z1818,(R u123 Z3031 123),Z5863,Z7460⟩⟩,⟨⟨⟨Z354,(R Z7778 u105 105),Z354,Z354⟩,(R u112 Z2065 112),Z3525,Z6785⟩,⟨Z993,(R u112 Z2432 112),Z4632,Z7001⟩,⟨(R u32 Z1432 32),(R u113 Z2726 113),Z5508,(R Z7217 u74 74)⟩,⟨Z1869,(R u93 Z3146 93),Z6140,(R Z7503 u82 82)⟩⟩⟩,⟨⟨⟨⟨Z141,Z7577,Z141,Z141⟩,Z1958,(R u112 (R u96 Z3309 96) 112),Z6428⟩,⟨(R u75 Z600 75),(R u123 (R u75 Z2235 75) 123),Z3697,Z6848⟩,⟨Z1114,(R u113 Z2513 113),Z5170,(R (R Z7088 u82 82) u105 105)⟩,⟨(R u96 Z1608 96),Z2807,(R Z5680 u91 91),(R Z7405 u82 82)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z7626,(R Z189 u67 67),(R Z189 u67 67)⟩,Z1990,Z3397,Z6616⟩,⟨(R (R Z723 u74 74) u94 94),Z2312,Z3816,Z6895⟩,⟨Z1186,(R u123 (R u113 Z2616 113) 123),Z5335,Z7114⟩,⟨Z1753,Z2873,Z5815,Z7428⟩⟩,⟨⟨⟨(R Z296 u69 69),Z7736,(R Z296 u69 69),(R Z296 u69 69)⟩,Z2026,Z3465,Z6740⟩,⟨(R u112 (R u96 Z822 96) 112),(R u112 Z2376 112),Z3874,Z6962⟩,⟨(R u96 Z1236 96),Z2678,Z5396,(R Z7153 u105 105)⟩,⟨Z1846,(R u123 (R (R Z3049 u91 91) u121 121) 123),Z5956,(R Z7469 u105 105)⟩⟩,⟨⟨⟨Z380,Z7787,Z380,Z380⟩,(R u112 Z2076 112),Z3613,Z6792⟩,⟨(R (R Z1036 u82 82) u92 92),(R u48 Z2465 48),Z4872,Z7005⟩,⟨(R u93 Z1507 93),Z2750,Z5558,(R Z7226 u74 74)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z3179 u58 58),Z6168,(R Z7531 u82 82)⟩⟩⟩,⟨⟨⟨⟨Z161,Z7593,Z161,Z161⟩,Z1966,Z3326,(R Z6468 u105 105)⟩,⟨(R (R (R Z643 u5 5) u9 9) u29 29),(R u48 Z2254 48),Z3716,Z6852⟩,⟨Z1137,(R u122 (R u113 Z2550 113) 122),Z5201,Z7098⟩,⟨(R u96 Z1647 96),Z2834,(R Z5698 u91 91),Z7411⟩⟩,⟨⟨⟨Z261,(R Z7645 u105 105),Z261,Z261⟩,Z2004,Z3418,Z6672⟩,⟨(R Z749 u11 11),Z2329,Z3828,(R Z6908 u74 74)⟩,⟨Z1196,Z2646,(R Z5353 u91 91),(R Z7130 u105 105)⟩,⟨Z1765,Z2890,Z5828,Z7447⟩⟩,⟨⟨⟨Z320,(R Z7750 u105 105),Z320,Z320⟩,(R u48 Z2035 48),Z3493,Z6744⟩,⟨(R (R (R (R Z908 u2 2) u17 17) u26 26) u50 50),(R u112 Z2389 112),Z3880,Z6966⟩,⟨(R u96 Z1245 96),(R u113 Z2712 113),Z5413,Z7163⟩,⟨Z1853,(R Z3078 u58 58),Z6052,(R Z7491 u82 82)⟩⟩,⟨⟨Z401,Z2145,Z3632,Z6806⟩,⟨Z1042,(R u112 Z2474 112),Z5025,(R Z7040 u74 74)⟩,⟨(R u93 (R u89 Z1511 89) 93),(R (R Z2759 u50 50) u53 53),Z5564,(R Z7257 u74 74)⟩,⟨(R Z1923 u69 69),(R Z3234 u59 59),Z6320,(R Z7538 u82 82)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14201 ok14201)
