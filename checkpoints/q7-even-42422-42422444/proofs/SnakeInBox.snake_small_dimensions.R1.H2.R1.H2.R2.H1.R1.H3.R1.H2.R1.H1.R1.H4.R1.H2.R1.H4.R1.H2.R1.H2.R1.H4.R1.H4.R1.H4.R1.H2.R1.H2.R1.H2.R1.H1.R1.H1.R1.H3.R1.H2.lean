import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s24713 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 900815591442022446) (lf 1138823) (lf 1138823)) (node (lf 1062946280492531852) (lf 1157552658992398378) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 8707854107422429315212) (lf 137454523727976) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 9445854496202495295672)) (node (node (lf 13892968583) (lf 927843786276061242) (lf 13892968583) (lf 13892968583)) (node (lf 101716973625493) (lf 1157560360137310318) (lf 101716973625493) (lf 101716973625493)) (lf 135254830153943) (lf 3522847)) (node (node (lf 1269787) (lf 1135024762298269782) (lf 1269787) (lf 1269787)) (node (lf 8389107771) (lf 135249863294996) (lf 8389107771) (lf 8389107771)) (lf 8523604055) (lf 927820696531877904)) (node (node (lf 1368103) (lf 1157554856539291668) (lf 1368103) (lf 1368103)) (node (lf 117661167575174) (lf 107763280150566) (lf 117661167575174) (lf 117661167575174)) (lf 61580100878382) (lf 8855419026968287068190))) (node (node (node (lf 92918464454791) (lf 1080959576537169966) (lf 92918464454791) (lf 92918464454791)) (node (lf 131404458746027) (lf 1157560356110778418) (lf 131404458746027) (lf 131404458746027)) (lf 131406606491847) (lf 68727329366109)) (node (node (lf 11879456909) (lf 9150503904843137646664) (lf 11879456909) (lf 11879456909)) (node (lf 855785096552530086) (lf 91268592222216) (lf 855785096552530086) (lf 855785096552530086)) (lf 16711885015) (lf 3490121)) (node (node (lf 120407194820747) (lf 141303619682337) (lf 120407194820747) (lf 120407194820747)) (node (lf 4228243487) (lf 13153894422) (lf 4228243487) (lf 4228243487)) (lf 1827033) (lf 927825094578389016)) (node (node (lf 57727112241189) (lf 141303082745878) (lf 57727112241189) (lf 57727112241189)) (node (lf 110514274869385) (lf 129753781469226) (lf 110514274869385) (lf 110514274869385)) (lf 132507192074417) (lf 7896026211044618059816))) (node (node (node (lf 1269899) (lf 1135006070600597556) (lf 1269899) (lf 1269899)) (node (lf 1450129) (lf 17248600134) (lf 1450129) (lf 1450129)) (lf 16174948559) (lf 2105473)) (node (node (lf 29139004497941) (lf 954875279644983372) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711622839) (lf 137448081276936) (lf 16711622839) (lf 16711622839)) (lf 122610245001371) (lf 3441009)) (node (node (lf 121506572230797) (lf 1157555955245629448) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564849) (lf 107762474844186) (lf 1564849) (lf 1564849)) (lf 66528037642281) (lf 8043618171436002656284)) (node (node (lf 128104447385737) (lf 1157555956453589018) (lf 128104447385737) (lf 128104447385737)) (node (lf 113813212455051) (lf 130853829984306) (lf 113813212455051) (lf 113813212455051)) (lf 68727329169461) (lf 918826691416653864))) (node (node (node (lf 13758505101) (lf 963870384271835190) (lf 13758505101) (lf 13758505101)) (node (lf 33538661834789) (lf 17248878696) (lf 33538661834789) (lf 33538661834789)) (lf 134705007206549) (lf 3440913)) (node (node (lf 47830836387863) (lf 9298239990318203011150) (lf 47830836387863) (lf 47830836387863)) (node (lf 103916399583387) (lf 137448349712396) (lf 103916399583387) (lf 103916399583387)) (lf 6241755165) (lf 3539325)) (node (node (lf 1318945) (lf 17248124940) (lf 1318945) (lf 1318945)) (node (lf 5100863557) (lf 108862657576996) (lf 5100863557) (lf 5100863557)) (lf 1941613) (lf 8043537107742221467678)) (node (node (lf 11879669901) (lf 1157552658723962918) (lf 11879669901) (lf 11879669901)) (node (lf 130306155323595) (lf 129755660517446) (lf 130306155323595) (lf 130306155323595)) (lf 69277286588502) (lf 7822230230848925761582)))) (node (node (node (node (lf 13355786375) (lf 8855364992568851546158) (lf 13355786375) (lf 13355786375)) (node (lf 1433647) (lf 1157560355573907498) (lf 1433647) (lf 1433647)) (node (lf 52232104534087) (lf 137454792163436) (lf 52232104534087) (lf 52232104534087)) (lf 68727731871803)) (node (node (lf 927837190414745734) (lf 9298122885732774887482) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 6936804533563976614036) (lf 1126035157578367094) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 5973401685) (lf 3391797)) (node (node (lf 3959660571) (lf 9298276025712291807322) (lf 3959660571) (lf 3959660571)) (node (lf 12685107381) (lf 882795691481792534) (lf 12685107381) (lf 12685107381)) (lf 8523603999) (lf 1134986279391297552)) (node (node (lf 3624255527) (lf 88521021014038) (lf 3624255527) (lf 3624255527)) (node (lf 57729259987013) (lf 111061815083046) (lf 57729259987013) (lf 57729259987013)) (lf 16108085422) (lf 1080950780444147742))) (node (node (node (lf 110512261111943) (lf 819754096684089396) (lf 110512261111943) (lf 110512261111943)) (node (lf 16040583343) (lf 1157536168062566468) (lf 16040583343) (lf 16040583343)) (lf 5436465229) (lf 114852675792886373586534460)) (node (node (lf 188437) (lf 9150512912042392404040) (lf 188437) (lf 188437)) (node (lf 3825655861) (lf 7305712368694143107080) (lf 3825655861) (lf 3825655861)) (lf 14564368537) (lf 3391829)) (node (node (lf 981871590655615114) (lf 1157502079175065608) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12819325103) (lf 15838576662) (lf 12819325103) (lf 12819325103)) (lf 1810649) (lf 8855419023669752184856)) (node (node (lf 57727112224777) (lf 141304022384662) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668906181) (lf 137450362978346) (lf 128107668906181) (lf 128107668906181)) (lf 9445818463007429755056) (lf 8043618178033072422952))) (node (node (node (lf 13624369291) (lf 8855337975369133785142) (lf 13624369291) (lf 13624369291)) (node (lf 1466419) (lf 1157559257941311558) (lf 1466419) (lf 1466419)) (lf 14027432081) (lf 1056881)) (node (node (lf 117108525703317) (lf 1117004866230616140) (lf 117108525703317) (lf 117108525703317)) (node (lf 12416524441) (lf 6272631652368769122316) (lf 12416524441) (lf 12416524441)) (lf 999920078253801626) (lf 3375481)) (node (node (lf 8117414157133615890572) (lf 1125988426656464904) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1548465) (lf 129752707727386) (lf 1548465) (lf 1548465)) (lf 65978214719528) (lf 900805695837372444)) (node (node (lf 8560118009301034123400) (lf 17248321572) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 119860593516682) (lf 9224416969833048768562) (lf 119860593516682) (lf 119860593516682)) (lf 68177573347380) (lf 8855401018067335692328))) (node (node (node (lf 13892722827) (lf 9150666024534118629430) (lf 13892722827) (lf 13892722827)) (node (lf 64325524299813) (lf 17248993398) (lf 64325524299813) (lf 64325524299813)) (lf 1098999269854716052) (lf 3358995)) (node (node (lf 47832447049751) (lf 963886876946251860) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015911211163) (lf 90169885884436) (lf 105015911211163) (lf 105015911211163)) (lf 16980353243) (lf 3506559)) (node (node (lf 270353) (lf 1157559254048997388) (lf 270353) (lf 270353)) (node (lf 116561924391109) (lf 130852890460196) (lf 116561924391109) (lf 116561924391109)) (lf 7517085772) (lf 7527091324072197799966)) (node (node (lf 15906201765) (lf 1157560355305472038) (lf 15906201765) (lf 15906201765)) (node (lf 112713566560397) (lf 137452242026566) (lf 112713566560397) (lf 112713566560397)) (lf 136905775308983) (lf 7379517380278345973806)))) (node (node (node (node (lf 1122313) (lf 9150539919346505515054) (lf 1122313) (lf 1122313)) (node (lf 11879702699) (lf 1157533967831318578) (lf 11879702699) (lf 11879702699)) (node (lf 14027448523) (lf 135256305746036) (lf 14027448523) (lf 14027448523)) (lf 16846119099)) (node (node (lf 1187857) (lf 9298140900131284402234) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 801715503818260488) (lf 1499191) (lf 1499191)) (lf 8120901717) (lf 3440961)) (node (node (lf 6107160603) (lf 1117024657439916144) (lf 6107160603) (lf 6107160603)) (node (lf 1548445) (lf 801731996492808214) (lf 1548445) (lf 1548445)) (lf 14967038159) (lf 7379481339386699038744)) (node (node (lf 819750800968704134) (lf 107762944606230) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 57729259970569) (lf 134151559610406) (lf 57729259970569) (lf 57729259970569)) (lf 1974385) (lf 7600842277067709333544))) (node (node (node (lf 756688309946753158) (lf 900818889976905780) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 7583703087) (lf 17248583748) (lf 7583703087) (lf 7583703087)) (lf 5436448841) (lf 69827243729007)) (node (node (lf 417815) (lf 9150548940839411433544) (lf 417815) (lf 417815)) (node (lf 3825639449) (lf 8560172030501967134728) (lf 3825639449) (lf 3825639449)) (lf 1794139) (lf 3375457)) (node (node (lf 1286173) (lf 1157522969896304648) (lf 1286173) (lf 1286173)) (node (lf 12819226783) (lf 16778215446) (lf 12819226783) (lf 12819226783)) (lf 1777873) (lf 6862900449926877265948)) (node (node (lf 101716168335525) (lf 882794047985975322) (lf 101716168335525) (lf 101716168335525)) (node (lf 7969930299079227113608) (lf 9076680887656518287410) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 2056439) (lf 7600959370658021179432))) (node (node (node (lf 5100404749) (lf 918834387998048310) (lf 5100404749) (lf 5100404749)) (node (lf 3959873587) (lf 13557047370) (lf 3959873587) (lf 3959873587)) (lf 64327135043605) (lf 3416479)) (node (node (lf 116558702772373) (lf 9150548944137946316878) (lf 116558702772373) (lf 116558702772373)) (node (lf 67624059232299) (lf 97865930522636) (lf 67624059232299) (lf 67624059232299)) (lf 1126021967331803290) (lf 3473785)) (node (node (lf 52231030431767) (lf 725164211797442572) (lf 52231030431767) (lf 52231030431767)) (node (lf 1515681) (lf 137449289236506) (lf 1515681) (lf 1515681)) (lf 136905372803241) (lf 963856090620674076)) (node (node (lf 376875) (lf 1157518573862993958) (lf 376875) (lf 376875)) (node (lf 42336231399437) (lf 127556503011396) (lf 42336231399437) (lf 42336231399437)) (lf 139104933028021) (lf 9298140890235679752232))) (node (node (node (lf 11745353873) (lf 8043681238323460374586) (lf 11745353873) (lf 11745353873)) (node (lf 93091568025198314593337364) (lf 1157559260223012968) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1761367) (lf 3490073)) (node (node (lf 84628054252200188107210772) (lf 1135023662786642004) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 138001260109979) (lf 97866467393556) (lf 138001260109979) (lf 138001260109979)) (lf 14832803997) (lf 7600842263873569800208)) (node (node (lf 1319057) (lf 141297176461332) (lf 1319057) (lf 1319057)) (node (lf 1630279) (lf 6567806593440074252326) (lf 1630279) (lf 1630279)) (lf 16980484301) (lf 9297996769550045495326)) (node (node (lf 11879620749) (lf 1157532867782803498) (lf 11879620749) (lf 11879620749)) (node (lf 130306155323589) (lf 134153975529546) (lf 130306155323589) (lf 130306155323589)) (lf 66528440393833) (lf 9150404811357684154414)))) (node (node (node (node (lf 40134926082057) (lf 963865986225324078) (lf 40134926082057) (lf 40134926082057)) (node (lf 105015105904807) (lf 1157552659529269298) (lf 105015105904807) (lf 105015105904807)) (lf 13893198023) (lf 68727732084829)) (node (node (lf 10035389090458612408332) (lf 9298276008120105762874) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 65424633258007) (lf 7231862342004387381256) (lf 65424633258007) (lf 65424633258007)) (lf 8120901657) (lf 3547567)) (node (node (lf 120407194837147) (lf 141300800765985) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228341791) (lf 11408850966) (lf 4228341791) (lf 4228341791)) (lf 778321) (lf 819738703521300504)) (node (node (lf 100067236438150) (lf 1056790) (lf 100067236438150) (lf 100067236438150)) (node (lf 99135754527527676485861384) (lf 107763548586026) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 111225898279995991998988336) (lf 7527082322370501181480))) (node (node (node (lf 1155211) (lf 954862085505450036) (lf 1155211) (lf 1155211)) (node (lf 1450159) (lf 1157559257807093828) (lf 1450159) (lf 1450159)) (lf 5436416017) (lf 115457138711704186634747998)) (node (node (lf 1946361877) (lf 1080973870188331080) (lf 1946361877) (lf 1946361877)) (node (lf 8120639513) (lf 129751499767816) (lf 8120639513) (lf 8120639513)) (lf 67626072629275) (lf 3490145)) (node (node (lf 85837127663781805736280076) (lf 17248092168) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 466993) (lf 93468823470106) (lf 466993) (lf 466993)) (lf 1712289) (lf 8043537106642709839900)) (node (node (lf 97318121808009) (lf 10805788698) (lf 97318121808009) (lf 97318121808009)) (node (lf 5235114059) (lf 111062620389426) (lf 5235114059) (lf 5235114059)) (lf 2007157) (lf 9298059825442386935848))) (node (node (node (lf 112710479093899) (lf 927841587252805686) (lf 112710479093899) (lf 112710479093899)) (node (lf 12550840499) (lf 1157555959674814538) (lf 12550840499) (lf 12550840499)) (lf 134704738771141) (lf 3547567)) (node (node (lf 2080579607) (lf 9150566958536455831630) (lf 2080579607) (lf 2080579607)) (node (lf 67623924949035) (lf 129751768203276) (lf 67623924949035) (lf 67623924949035)) (lf 6241820749) (lf 3416479)) (node (node (lf 12819095707) (lf 1157522970164740108) (lf 12819095707) (lf 12819095707)) (node (lf 2105505) (lf 93469494558756) (lf 2105505) (lf 2105505)) (lf 136355549880488) (lf 981870489130188828)) (node (node (lf 11745452171) (lf 1157536166049300518) (lf 11745452171) (lf 11745452171)) (node (lf 100344237589254090412032012) (lf 135253084520516) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 69827109511255) (lf 9298275998224501112872))) (node (node (node (lf 13892837515) (lf 7896134307331279798330) (lf 13892837515) (lf 13892837515)) (node (lf 103915996995749) (lf 1157559260491448428) (lf 103915996995749) (lf 103915996995749)) (lf 135804250415303) (lf 3473693)) (node (node (lf 828750302635262088) (lf 981902374967394390) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 9224227824150620029082) (lf 127553281785876) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 6376087631) (lf 8043681215233716191248)) (node (node (lf 3489988645) (lf 1157536164841340948) (lf 3489988645) (lf 3489988645)) (node (lf 5772001351) (lf 97867675353126) (lf 5772001351) (lf 5772001351)) (lf 69826572574767) (lf 918821193858514974)) (node (node (lf 15906152589) (lf 11408850977) (lf 15906152589) (lf 15906152589)) (node (lf 8707854109071898132676) (lf 129757942218856) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 113643749955258445145505848) (lf 837765196658720814))))) (node (node (node (node (node (lf 1130630) (lf 918829989951537198) (lf 1130630) (lf 1130630)) (node (lf 1062952877965000844) (lf 1157554858015686698) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 8707854109071898083468) (lf 130857722298476) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2056315)) (node (node (lf 13892968607) (lf 8043735281518988918842) (lf 13892968607) (lf 13892968607)) (node (lf 134702591025301) (lf 1157562559160598638) (lf 134702591025301) (lf 134702591025301)) (lf 135254427492550) (lf 3424553)) (node (node (lf 2080612379) (lf 9150666044325327929434) (lf 2080612379) (lf 2080612379)) (node (lf 4094074909) (lf 137448886583316) (lf 4094074909) (lf 4094074909)) (lf 6376054815) (lf 954842294296150032)) (node (node (lf 30239724216359) (lf 1157555956050935828) (lf 30239724216359) (lf 30239724216359)) (node (lf 117661570228358) (lf 8560172046994641551398) (lf 117661570228358) (lf 117661570228358)) (lf 69276682272814) (lf 9150566932148176764958))) (node (node (node (lf 110510650499207) (lf 9298276001523035996206) (lf 110510650499207) (lf 110510650499207)) (node (lf 16040452267) (lf 1125997774183022642) (lf 16040452267) (lf 16040452267)) (lf 16040714439) (lf 114852675792889672658419772)) (node (node (lf 14026940557) (lf 9298077857433082495048) (lf 14026940557) (lf 14026940557)) (node (lf 9076653869361651925158) (lf 7453250292487068925960) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 14564384921) (lf 3539273)) (node (node (lf 120409073901723) (lf 141303753916449) (lf 120409073901723) (lf 120409073901723)) (node (lf 8523341871) (lf 13288128534) (lf 8523341871) (lf 8523341871)) (lf 1827025) (lf 9150539907251877609496)) (node (node (lf 57727112241161) (lf 141303216979990) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147913) (lf 130853293113386) (lf 128106595147913) (lf 128106595147913)) (lf 9445818464107210014896) (lf 8855256902879259574312))) (node (node (node (lf 1400971) (lf 8043618185729653817398) (lf 1400971) (lf 1400971)) (node (lf 1974449) (lf 1157552660871446598) (lf 1974449) (lf 1974449)) (lf 14027448465) (lf 1056895)) (node (node (lf 46731190542357) (lf 981896877409255500) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416622761) (lf 81373255860236) (lf 12416622761) (lf 12416622761)) (lf 138003676356763) (lf 3457393)) (node (node (lf 8117288054694580748428) (lf 1157559253780561928) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1564833) (lf 108861986488346) (lf 1564833) (lf 1564833)) (lf 62129453998121) (lf 9297996768450533867548)) (node (node (lf 128105521160329) (lf 1157559254988521498) (lf 128105521160329) (lf 128105521160329)) (node (lf 120410282221707) (lf 134152364916786) (lf 120410282221707) (lf 120410282221707)) (lf 68177774944340) (lf 8855364989270316662824))) (node (node (node (lf 13758603405) (lf 8855419040162426601526) (lf 13758603405) (lf 13758603405)) (node (lf 64324987412517) (lf 17248911468) (lf 64324987412517) (lf 64324987412517)) (lf 134704470204565) (lf 3457297)) (node (node (lf 47832447000599) (lf 1080977168723214414) (lf 47832447000599) (lf 47832447000599)) (node (lf 138001394393243) (lf 747678904554274836) (lf 138001394393243) (lf 138001394393243)) (lf 8389369885) (lf 3359103)) (node (node (lf 270367) (lf 1157552656979132428) (lf 270367) (lf 270367)) (node (lf 5637734469) (lf 111061680865316) (lf 5637734469) (lf 5637734469)) (lf 68727060930637) (lf 7379481342685233922078)) (node (node (lf 15906250923) (lf 1157554857747251238) (lf 15906250923) (lf 15906250923)) (node (lf 114912724082829) (lf 130855172161606) (lf 114912724082829) (lf 114912724082829)) (lf 69277286588470) (lf 9150395804158429397038)))) (node (node (node (node (lf 1368199) (lf 9150512897748741242926) (lf 1368199) (lf 1368199)) (node (lf 26941189349415) (lf 1125993376136511530) (lf 26941189349415) (lf 26941189349415)) (node (lf 61028197556295) (lf 134156391448686) (lf 61028197556295) (lf 61028197556295)) (lf 69827243499579)) (node (node (lf 927837191354318986) (lf 963872583295090746) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 9002857885867424759972) (lf 1157562559697469558) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 8120901719) (lf 3424565)) (node (node (lf 6107144219) (lf 1117012562812010586) (lf 6107144219) (lf 6107144219)) (node (lf 1548475) (lf 11006148630) (lf 1548475) (lf 1548475)) (lf 14967070935) (lf 8043483061248158040088)) (node (node (lf 100617059377319) (lf 141298384551958) (lf 100617059377319) (lf 100617059377319)) (node (lf 40136939708425) (lf 127554489745446) (lf 40136939708425) (lf 40136939708425)) (lf 131957436039342) (lf 1116979577463177246))) (node (node (node (lf 110511187435657) (lf 8043618184630142189620) (lf 110511187435657) (lf 110511187435657)) (node (lf 8781505959783715651750) (lf 13153894433) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 5436465225) (lf 9445872513900345000124)) (node (node (lf 221205) (lf 927851482857455688) (lf 221205) (lf 221205)) (node (lf 3825655833) (lf 7453286321284087955464) (lf 3825655833) (lf 3825655833)) (lf 16711885001) (lf 3424597)) (node (node (lf 981886983952629915) (lf 1157506477221642248) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819325087) (lf 15972810774) (lf 12819325087) (lf 12819325087)) (lf 1810641) (lf 1080947481909264408)) (node (node (lf 89464347826477860678582280) (lf 765700457674129434) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 119310502109321) (lf 7305793456577180106802) (lf 119310502109321) (lf 119310502109321)) (lf 2023669) (lf 9297996775047603634216))) (node (node (node (lf 13624500363) (lf 9150485880549023481910) (lf 13624500363) (lf 13624500363)) (node (lf 32439284441139) (lf 1157560357452955718) (lf 32439284441139) (lf 32439284441139)) (lf 16174948553) (lf 2105597)) (node (node (lf 117110136316053) (lf 1135019264740130892) (lf 117110136316053) (lf 117110136316053)) (node (lf 16711622825) (lf 90169349013516) (lf 16711622825) (lf 16711622825)) (lf 1126021967399051418) (lf 3408249)) (node (node (lf 34636696870935) (lf 1157562552315494408) (lf 34636696870935) (lf 34636696870935)) (node (lf 1548449) (lf 130852219371546) (lf 1548449) (lf 1548449)) (lf 61579698176040) (lf 8043699236229295472668)) (node (node (lf 8560118009301034107016) (lf 1157552658589745188) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1679437) (lf 9224443991430813040690) (lf 1679437) (lf 1679437)) (lf 16712114357) (lf 9150548923247225389096))) (node (node (node (lf 10671497351) (lf 1080963974583681078) (lf 10671497351) (lf 10671497351)) (node (lf 64324987297813) (lf 17249026170) (lf 64324987297813) (lf 64324987297813)) (lf 1098997070629994644) (lf 3408153)) (node (node (lf 1253401) (lf 981901275455766612) (lf 1253401) (lf 1253401)) (node (lf 138001528610987) (lf 6567788569145960087572) (lf 138001528610987) (lf 138001528610987)) (lf 14832853149) (lf 3539327)) (node (node (lf 1319071) (lf 1125988426924900364) (lf 1319071) (lf 1319071)) (node (lf 13691846853) (lf 134151425392676) (lf 13691846853) (lf 13691846853)) (lf 8322392140) (lf 8043600158137004769310)) (node (node (lf 12684976269) (lf 1157562554328760358) (lf 12684976269) (lf 12684976269)) (node (lf 130306960629963) (lf 127556905664586) (lf 130306960629963) (lf 130306960629963)) (lf 16577650871) (lf 7600878309163263246382)))) (node (node (node (node (lf 22541666230281) (lf 9298113871936450363438) (lf 22541666230281) (lf 22541666230281)) (node (lf 131403519221931) (lf 1157536166854606898) (lf 131403519221931) (lf 131403519221931)) (node (lf 131405666967751) (lf 137455329034356) (lf 131405666967751) (lf 131405666967751)) (lf 138555311210682)) (node (node (lf 44531361882121) (lf 981886981804605498) (lf 44531361882121) (lf 44531361882121)) (node (lf 65424767508519) (lf 9126985736) (lf 65424767508519) (lf 65424767508519)) (lf 5973385241) (lf 3473729)) (node (node (lf 50031738740763) (lf 1135039055949430896) (lf 50031738740763) (lf 50031738740763)) (node (lf 2072765) (lf 891803990382395414) (lf 2072765) (lf 2072765)) (lf 14966972575) (lf 7600842268271616311320)) (node (node (lf 100067236446375) (lf 141300532297750) (lf 100067236446375) (lf 100067236446375)) (node (lf 57729796874249) (lf 135251071254566) (lf 57729796874249) (lf 57729796874249)) (lf 62129856946281) (lf 8855220874082240544808))) (node (node (node (lf 900812294115631238) (lf 918833288486420532) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 3288670225) (lf 1157552660737228868) (lf 3288670225) (lf 3288670225)) (lf 7583965261) (lf 69827243728991)) (node (node (lf 417819) (lf 8855419050058031251528) (lf 417819) (lf 417819)) (node (lf 8120639541) (lf 108860778528776) (lf 8120639541) (lf 8120639541)) (lf 67626206978123) (lf 3408225)) (node (node (lf 15944730714125) (lf 1157532865501102088) (lf 15944730714125) (lf 15944730714125)) (node (lf 516145) (lf 90170288537626) (lf 516145) (lf 516145)) (lf 2105561) (lf 8043492070646436053020)) (node (node (lf 92919941079177) (lf 909815645750247450) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262142083443769480) (lf 108863597101106) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 2023603) (lf 7896107275837910876200))) (node (node (node (lf 5100503053) (lf 7896134305132256542774) (lf 5100503053) (lf 5100503053)) (node (lf 31889461510195) (lf 17248632906) (lf 31889461510195) (lf 31889461510195)) (lf 12544200349672429617172) (lf 3449251)) (node (node (lf 116560313385109) (lf 9298122896727891165262) (lf 116560313385109) (lf 116560313385109)) (node (lf 67624193450035) (lf 108861046964236) (lf 67624193450035) (lf 67624193450035)) (lf 6241869909) (lf 3506553)) (node (node (lf 86441664369572614550798358) (lf 1157509776025010188) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 2105529) (lf 7231871364596804927524) (lf 2105529) (lf 2105529)) (lf 132506789159081) (lf 8855419025868775440412)) (node (node (lf 475179) (lf 1157522971909570598) (lf 475179) (lf 475179)) (node (lf 59928551710733) (lf 129755526299716) (lf 59928551710733) (lf 59928551710733)) (lf 136905641074869) (lf 981877086199955496))) (node (node (node (lf 13892837521) (lf 900822188511789114) (lf 13892837521) (lf 13892837521)) (node (lf 93091568025198314593222676) (lf 1157560359734657128) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 65426915254343) (lf 3375389)) (node (node (lf 84628054252200188107210760) (lf 8855419057754612645974) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 138001260044443) (lf 107762072190996) (lf 138001260044443) (lf 138001260044443)) (lf 16980353229) (lf 810727106220032016)) (node (node (lf 1351717) (lf 725164212334313492) (lf 1351717) (lf 1351717)) (node (lf 47834058006599) (lf 93469628776486) (lf 47834058006599) (lf 47834058006599)) (lf 138554573168844) (lf 837756400565698590)) (node (node (lf 15906250917) (lf 1157533967294447658) (lf 15906250917) (lf 15906250917)) (node (lf 114912724033677) (lf 135253487173706) (lf 114912724033677) (lf 114912724033677)) (lf 66528306077785) (lf 7600896323561772761134)))) (node (node (node (node (lf 39585103085577) (lf 8855419035764380090414) (lf 39585103085577) (lf 39585103085577)) (node (lf 11745452199) (lf 1157554858552557618) (lf 11745452199) (lf 11745452199)) (lf 131406606491851) (lf 68727732084797)) (node (node (lf 10035389090458612408328) (lf 1116994970625966138) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 65425170161703) (lf 90169080578056) (lf 65425170161703) (lf 65425170161703)) (lf 4427619445341766090776) (lf 3408201)) (node (node (lf 102814874558603) (lf 141302814277665) (lf 102814874558603) (lf 102814874558603)) (node (lf 8523341883) (lf 891810587452260374) (lf 8523341883) (lf 8523341883)) (lf 761945) (lf 8043618169236979400728)) (node (node (lf 1384489) (lf 2105366) (lf 1384489) (lf 1384489)) (node (lf 114912455614661) (lf 108863060230186) (lf 114912455614661) (lf 114912455614661)) (lf 111225898279995991730552880) (lf 9150395800859894513704))) (node (node (node (lf 10403029131) (lf 8855419039062914973748) (lf 10403029131) (lf 10403029131)) (node (lf 11879702673) (lf 1157560357318737988) (lf 11879702673) (lf 11879702673)) (lf 7583965201) (lf 115457138711704186634616894)) (node (node (lf 5704458261) (lf 9298276015816687157320) (lf 5704458261) (lf 5704458261)) (node (lf 12416639157) (lf 130851011411976) (lf 12416639157) (lf 12416639157)) (lf 104576584825608357357895706) (lf 3514795)) (node (node (lf 85837127663781805736230924) (lf 1157552656710696968) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 96718788214909369626001440) (lf 7305712378589747757082) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 9445732885817342951584) (lf 8855220867485170778140)) (node (node (lf 128104984289445) (lf 10335821850) (lf 128104984289445) (lf 128104984289445)) (node (lf 6040420427) (lf 9224281861844227407922) (lf 6040420427) (lf 6040420427)) (lf 68727597867093) (lf 900812292907139112))) (node (node (node (lf 13758472331) (lf 954863185017077814) (lf 13758472331) (lf 13758472331)) (node (lf 12550856883) (lf 1157559258209747018) (lf 12550856883) (lf 12550856883)) (lf 119311307415701) (lf 3383707)) (node (node (lf 3691192343) (lf 9298140911126400680014) (lf 3691192343) (lf 3691192343)) (node (lf 67623924949019) (lf 130851279847436) (lf 67623924949019) (lf 67623924949019)) (lf 8389369941) (lf 3441021)) (node (node (lf 14966579355) (lf 1157532865769537548) (lf 14966579355) (lf 14966579355)) (node (lf 9445588753034933305504) (lf 97867541135396) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 131957033337000) (lf 1080949680932519964)) (node (node (lf 12550758539) (lf 11140382753) (lf 12550758539) (lf 12550758539)) (node (lf 100344827939109294114947084) (lf 137452107808836) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 69827109511223) (lf 1116985075021316136))) (node (node (node (lf 13892968587) (lf 8043708259921224646714) (lf 13892968587) (lf 13892968587)) (node (lf 103915996995733) (lf 1157560360003092588) (lf 103915996995733) (lf 103915996995733)) (lf 135804653068487) (lf 3490077)) (node (node (lf 972878685320454292) (lf 9150666042126304673878) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 9224227824150619963546) (lf 129752305074196) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 8523604059) (lf 9150485859658302554128)) (node (node (lf 426021) (lf 10805739540) (lf 426021) (lf 426021)) (node (lf 118211393167559) (lf 8707664934791293583398) (lf 118211393167559) (lf 118211393167559)) (lf 62129856700463) (lf 8043735266125826129950)) (node (node (lf 15906349197) (lf 11409825834) (lf 15906349197) (lf 15906349197)) (node (lf 8117504253868195217548) (lf 130857453863016) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 113643749955257345633878072) (lf 7600959373956556062766))))) (node (node (node (node (node (lf 1122439) (lf 7896134300734210031662) (lf 1122439) (lf 1122439)) (node (lf 1062952877562298508) (lf 1157555957527330858) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 1695823) (lf 134156257230956) (lf 1695823) (lf 1695823)) (lf 69827377979483)) (node (node (lf 783713206245867654) (lf 954865384040333370) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 103915996881045) (lf 1157560360539963508) (lf 103915996881045) (lf 103915996881045)) (lf 1108007568621101254) (lf 3457321)) (node (node (lf 32437673631771) (lf 9298239996915272777818) (lf 32437673631771) (lf 32437673631771)) (node (lf 8389107765) (lf 747682203089190934) (lf 8389107765) (lf 8389107765)) (lf 8523604047) (lf 1080943083862753296)) (node (node (lf 3087335463) (lf 1157559254585868308) (lf 3087335463) (lf 3087335463)) (node (lf 1646665) (lf 9076680881059448520742) (lf 1646665) (lf 1646665)) (lf 132507191861423) (lf 9298140884738121613342))) (node (node (node (lf 92919001325703) (lf 1116988373556199470) (lf 92919001325703) (lf 92919001325703)) (node (lf 12819226791) (lf 1157562555134066738) (lf 12819226791) (lf 12819226791)) (lf 16040845519) (lf 114852675792889672658288700)) (node (node (lf 11879456905) (lf 918844283602698312) (lf 11879456905) (lf 11879456905)) (node (lf 1107989974287311026) (lf 93467615510536) (lf 1107989974287311026) (lf 1107989974287311026)) (lf 14564368585) (lf 3391821)) (node (node (lf 120409073868939) (lf 141304022384673) (lf 120409073868939) (lf 120409073868939)) (node (lf 8523341855) (lf 13556596758) (lf 8523341855) (lf 8523341855)) (lf 2105567) (lf 9298113859841822457880)) (node (node (lf 26940786647049) (lf 141303619682326) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107132035269) (lf 134151828045866) (lf 128107132035269) (lf 128107132035269)) (lf 9445818464107209818288) (lf 9150404808059149271080))) (node (node (node (lf 1663115) (lf 9297996782744185028662) (lf 1663115) (lf 1663115)) (node (lf 11879653521) (lf 1157554859894734918) (lf 11879653521) (lf 11879653521)) (lf 14027432137) (lf 1056893)) (node (node (lf 46732801155093) (lf 9298239989218691383372) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416622745) (lf 9395421196) (lf 12416622745) (lf 12416622745)) (lf 138003407790235) (lf 3482023)) (node (node (lf 8117414157133615939732) (lf 1107974028146950152) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 2105535) (lf 111061009776666) (lf 2105535) (lf 2105535)) (lf 66527500509225) (lf 837755301054070812)) (node (node (lf 6789194545579406164104) (lf 1157562553523453978) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 113263389532298) (lf 135251876560946) (lf 113263389532298) (lf 113263389532298)) (lf 68177774944308) (lf 9150512894450206359592))) (node (node (node (lf 918820095555379338) (lf 9298140897932261146678) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 64324987412501) (lf 17248927854) (lf 64324987412501) (lf 64324987412501)) (lf 1098999269854716100) (lf 3490065)) (node (node (lf 3691241495) (lf 1117005965742243918) (lf 3691241495) (lf 3691241495)) (node (lf 105015911276715) (lf 9932292116) (lf 105015911276715) (lf 105015911276715)) (lf 14832853205) (lf 3383707)) (node (node (lf 270365) (lf 1157554856002420748) (lf 270365) (lf 270365)) (node (lf 5637767237) (lf 127554355527716) (lf 5637767237) (lf 5637767237)) (lf 68177238007884) (lf 8043591150937750011934)) (node (node (lf 12684976293) (lf 1157555957258895398) (lf 12684976293) (lf 12684976293)) (node (lf 121509793849541) (lf 134153707094086) (lf 121509793849541) (lf 121509793849541)) (lf 65978684325942) (lf 9297969756748374245422)))) (node (node (node (node (lf 1630343) (lf 9298086850338686091310) (lf 1630343) (lf 1630343)) (node (lf 34637770743847) (lf 1157562554597195818) (lf 34637770743847) (lf 34637770743847)) (node (lf 61029271330891) (lf 135255903092846) (lf 61029271330891) (lf 61029271330891)) (lf 69277555056698)) (node (node (lf 927837191354318982) (lf 8855419042361449857082) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 9002857885867424759956) (lf 76974940848136) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 5973401625) (lf 3375425)) (node (node (lf 50031738724379) (lf 1135026961321525338) (lf 50031738724379) (lf 50031738724379)) (node (lf 1548469) (lf 1125990074983677974) (lf 1548469) (lf 1548469)) (lf 14967070927) (lf 7526983234382605828120)) (node (node (lf 96218610196615) (lf 141298653020182) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729796874311) (lf 129753513033766) (lf 57729796874311) (lf 57729796874311)) (lf 131957436039342) (lf 1134993975972691998))) (node (node (node (lf 110512261177481) (lf 7527172400960118521908) (lf 110512261177481) (lf 110512261177481)) (node (lf 3288719401) (lf 13154656324) (lf 3288719401) (lf 3288719401)) (lf 7583965263) (lf 9445872513899808129212)) (node (node (lf 417813) (lf 954873080621727816) (lf 417813) (lf 417813)) (node (lf 8120639543) (lf 97865662087176) (lf 8120639543) (lf 8120639543)) (lf 14564270233) (lf 3539285)) (node (node (lf 981886983818403978) (lf 1157516372826439688) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 12819292335) (lf 16375513110) (lf 12819292335) (lf 12819292335)) (lf 2105565) (lf 1116976278928293912)) (node (node (lf 89464347826477860678565896) (lf 1157518573057687578) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 128106595131529) (lf 107764085456946) (lf 128106595131529) (lf 128106595131529)) (lf 2056437) (lf 837761898123837480))) (node (node (node (lf 1155085) (lf 900819989488533558) (lf 1155085) (lf 1155085)) (node (lf 3691421747) (lf 1157562556476244038) (lf 3691421747) (lf 3691421747)) (lf 14027399313) (lf 2105593)) (node (node (lf 117110136348821) (lf 8043744299713359953998) (lf 117110136348821) (lf 117110136348821)) (node (lf 16711622809) (lf 91268860657676) (lf 16711622809) (lf 16711622809)) (lf 9224371956933029609626) (lf 3424633)) (node (node (lf 52228882915351) (lf 1157506477490077708) (lf 52228882915351) (lf 52228882915351)) (node (lf 2105533) (lf 134150754304026) (lf 2105533) (lf 2105533)) (lf 65977744687144) (lf 918820094346887196)) (node (node (lf 1400875) (lf 1157555957124677668) (lf 1400875) (lf 1400875)) (node (lf 44535388921869) (lf 108864805060676) (lf 44535388921869) (lf 44535388921869)) (lf 16443416757) (lf 8855419032465845207080))) (node (node (node (lf 11745239175) (lf 1116992771602710582) (lf 11745239175) (lf 11745239175)) (node (lf 93089501971846011145191444) (lf 1157554862176436328) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 1098999269653250196) (lf 3424537)) (node (node (lf 13745439023113) (lf 1080980467258097748) (lf 13745439023113) (lf 13745439023113)) (node (lf 138001528610971) (lf 91269397528596) (lf 138001528610971) (lf 138001528610971)) (lf 14832804045) (lf 8043492064049366286352)) (node (node (lf 1319069) (lf 1157562552583929868) (lf 1319069) (lf 1319069)) (node (lf 14228717765) (lf 135250937036836) (lf 14228717765) (lf 14228717765)) (lf 16980517101) (lf 819742002056183838)) (node (node (lf 15906349227) (lf 1157522972178006058) (lf 15906349227) (lf 15906349227)) (node (lf 121509793849485) (lf 129755928952906) (lf 121509793849485) (lf 121509793849485)) (lf 136356019486902) (lf 7896026214343152943150)))) (node (node (node (node (lf 40133852274697) (lf 954858786970566702) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879702695) (lf 11946696754) (lf 11879702695) (lf 11879702695)) (node (lf 122609439695047) (lf 137455463252086) (lf 122609439695047) (lf 122609439695047)) (lf 2072701)) (node (node (lf 10035244966473436856328) (lf 9298239979323086733370) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 30239992635415) (lf 84671522357256) (lf 30239992635415) (lf 30239992635415)) (lf 8120901705) (lf 3506497)) (node (node (lf 6107389979) (lf 1135043453995942008) (lf 6107389979) (lf 6107389979)) (node (lf 4228341815) (lf 11140382742) (lf 4228341815) (lf 4228341815)) (lf 778333) (lf 7822230218754297856024)) (node (node (lf 95668787273862) (lf 141300800765974) (lf 95668787273862) (lf 95668787273862)) (node (lf 99135754527527676485877828) (lf 137450094542886) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 62129856913457) (lf 9150368779262130241576))) (node (node (node (lf 900812294652502150) (lf 8855364995867386429492) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 7583703081) (lf 1157554859760517188) (lf 7583703081) (lf 7583703081)) (lf 5436448785) (lf 69827243728959)) (node (node (lf 1234013787435221012) (lf 9150666034429723279432) (lf 1234013787435221012) (lf 1234013787435221012)) (node (lf 3825541145) (lf 111059801817096) (lf 3825541145) (lf 3825541145)) (lf 67626341195851) (lf 3440993)) (node (node (lf 51129237069837) (lf 1157533965012746248) (lf 51129237069837) (lf 51129237069837)) (node (lf 499769) (lf 6567788572444494970906) (lf 499769) (lf 499769)) (lf 1777825) (lf 711654511487467548)) (node (node (lf 128104447402149) (lf 1157536165243994138) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560262142083443753096) (lf 8560181060790966075442) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 2056371) (lf 8043681228427855724584))) (node (node (node (lf 9731940491) (lf 8855364996966898057270) (lf 9731940491) (lf 9731940491)) (node (lf 102816619602099) (lf 1157552661139882058) (lf 102816619602099) (lf 102816619602099)) (lf 12544308438262711230484) (lf 3482023)) (node (node (lf 116560313417877) (lf 963883578411368526) (lf 116560313417877) (lf 116560313417877)) (node (lf 67624193450027) (lf 111060070252556) (lf 67624193450027) (lf 67624193450027)) (lf 8389369947) (lf 3375485)) (node (node (lf 10551960982613844549658) (lf 765700456734605324) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 1450145) (lf 91270471270436) (lf 1450145) (lf 1450145)) (lf 136904835670185) (lf 9150566931048665137180)) (node (node (lf 3892690987) (lf 1157532867514368038) (lf 3892690987) (lf 3892690987)) (node (lf 59928820162573) (lf 130855037943876) (lf 59928820162573) (lf 59928820162573)) (lf 1135043461982617780) (lf 9298239969427482083368))) (node (node (node (lf 13892968593) (lf 8043699252721969889338) (lf 13892968593) (lf 13892968593)) (node (lf 101716973740197) (lf 1157562558757945448) (lf 101716973740197) (lf 101716973740197)) (lf 65427317907479) (lf 3391773)) (node (node (lf 84628054252200188107194376) (lf 9150566962934502342742) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 7010609527555859234970) (lf 108861583835156) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 14832738461) (lf 819734305474789392)) (node (node (lf 3489988645) (lf 765700457271476244) (lf 3489988645) (lf 3489988645)) (node (lf 5235081287) (lf 7231925408891845099558) (lf 5235081287) (lf 5235081287)) (lf 1957999) (lf 8043681222930297585694)) (node (node (lf 12684927117) (lf 909820594022334506) (lf 12684927117) (lf 12684927117)) (node (lf 130306960629957) (lf 137452510462026) (lf 130306960629957) (lf 130306960629957)) (lf 113643749955258445950943288) (lf 8043618181331607306286)))) (node (node (node (node (lf 39585103151113) (lf 981880384734838830) (lf 39585103151113) (lf 39585103151113)) (node (lf 131403384971431) (lf 1157555958064201778) (lf 131403384971431) (lf 131403384971431)) (lf 14966972619) (lf 68727732019293)) (node (node (lf 82209907429036952849055752) (lf 1135009369135480890) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 65424633159703) (lf 7231871349203642138632) (lf 65424633159703) (lf 65424633159703)) (lf 14564384981) (lf 3424585)) (node (node (lf 120407060603019) (lf 141303082745889) (lf 120407060603019) (lf 120407060603019)) (node (lf 4228309039) (lf 11945787414) (lf 4228309039) (lf 4228309039)) (lf 106390194915959185433296928) (lf 900803496814116888)) (node (node (lf 26940786663461) (lf 127554154201110) (lf 26940786663461) (lf 26940786663461)) (node (lf 119310502125765) (lf 111062083518506) (lf 119310502125765) (lf 119310502125765)) (lf 111225898279994892218925104) (lf 7379517376979811090472))) (node (node (node (lf 11476770955) (lf 1080962875072053300) (lf 11476770955) (lf 11476770955)) (node (lf 16174686383) (lf 1157562556342026308) (lf 16174686383) (lf 16174686383)) (lf 14027448525) (lf 115457138711704186097745982)) (node (node (lf 3557007381) (lf 1117002667207360584) (lf 3557007381) (lf 3557007381)) (node (lf 12416639145) (lf 134149546344456) (lf 12416639145) (lf 12416639145)) (lf 121510733373595) (lf 3539297)) (node (node (lf 86322065875085) (lf 1157554855733985288) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564861) (lf 97866870046746) (lf 1564861) (lf 1564861)) (lf 1908841) (lf 783712105525526556)) (node (node (lf 101716168319113) (lf 17248239642) (lf 101716168319113) (lf 101716168319113)) (node (lf 6040436811) (lf 127555295051826) (lf 6040436811) (lf 6040436811)) (lf 68727597867061) (lf 7896125290236420390952))) (node (node (node (lf 10537279629) (lf 8855401025763917086774) (lf 10537279629) (lf 10537279629)) (node (lf 102266796671155) (lf 1157560357721391178) (lf 102266796671155) (lf 102266796671155)) (lf 134705007206597) (lf 3375377)) (node (node (lf 5838675991) (lf 981897976920883278) (lf 5838675991) (lf 5838675991)) (node (lf 67623924883483) (lf 134149814779916) (lf 67623924883483) (lf 67623924883483)) (lf 6241820701) (lf 3473789)) (node (node (lf 14966841503) (lf 1157536164304470028) (lf 14966841503) (lf 14966841503)) (node (lf 1613893) (lf 107763145932836) (lf 1613893) (lf 1613893)) (lf 136355079848104) (lf 1134992876461064220)) (node (node (lf 102266259726474) (lf 11141128230) (lf 102266259726474) (lf 102266259726474)) (node (lf 100344827939109294114897932) (lf 111063962566726) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 66528440148023) (lf 1134999473530830888))) (node (node (node (lf 11745353863) (lf 8855364999165921312826) (lf 11745353863) (lf 11745353863)) (node (lf 99517816152213) (lf 1157562559026380908) (lf 99517816152213) (lf 99517816152213)) (lf 1108007568621101254) (lf 3522845)) (node (node (lf 972878685320454280) (lf 1080981566769725526) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4094124085) (lf 130851816718356) (lf 4094124085) (lf 4094124085)) (lf 6376087583) (lf 900799098767605776)) (node (node (lf 12148088997) (lf 17248190484) (lf 12148088997) (lf 12148088997)) (node (lf 118210990497927) (lf 8781451911086266007590) (lf 118210990497927) (lf 118210990497927)) (lf 69826438094895) (lf 954849990877544478)) (node (node (lf 846773498378748044) (lf 11409563690) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 8707800064226900869260) (lf 134155988795496) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 9445854497302812229816) (lf 8855337970971087274030))))) (node (node (node (node (node (lf 11208302727) (lf 8043708253324154880046) (lf 11208302727) (lf 11208302727)) (node (lf 1062952877964951692) (lf 1157559256062263338) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 44535523139655) (lf 135255768875116) (lf 44535523139655) (lf 44535523139655)) (lf 69827377979451)) (node (node (lf 927828394321723526) (lf 8043744288718243676218) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 134702322458773) (lf 1157562559563251828) (lf 134702322458773) (lf 134702322458773)) (lf 135254830145734) (lf 3522857)) (node (node (lf 50029859676187) (lf 1080983765792981082) (lf 50029859676187) (lf 50029859676187)) (node (lf 8389107741) (lf 10334978070) (lf 8389107741) (lf 8389107741)) (lf 6375989279) (lf 1116971880881782800)) (node (node (lf 3624206375) (lf 1157560354097512468) (lf 3624206375) (lf 3624206375)) (node (lf 48933166964805) (lf 108862791794726) (lf 48933166964805) (lf 48933166964805)) (lf 16108085454) (lf 981871588641816606))) (node (node (node (lf 110511187370119) (lf 1135002772065714222) (lf 110511187370119) (lf 110511187370119)) (node (lf 16040452263) (lf 1157533969039278148) (lf 16040452263) (lf 16040452263)) (lf 8781650092566125297862) (lf 114852675792889672121417788)) (node (node (lf 7674638256168252833928) (lf 8855365006862502707272) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1107989974287311014) (lf 7231925392399170682888) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 16711885013) (lf 3457359)) (node (node (lf 837756402579759242) (lf 137449759055994) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12819325111) (lf 15570108438) (lf 12819325111) (lf 12819325111)) (lf 1826977) (lf 963853891597418520)) (node (node (lf 31338833158153) (lf 141303753916438) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912455598217) (lf 135251339690026) (lf 114912455598217) (lf 114912455598217)) (lf 9445818464106941382832) (lf 819747499614322728))) (node (node (node (lf 11476885643) (lf 837769594705231926) (lf 11476885643) (lf 11476885643)) (node (lf 16174686377) (lf 1157555959406379078) (lf 16174686377) (lf 16174686377)) (lf 16174948557) (lf 1056889)) (node (node (lf 99516339658901) (lf 1080976069211586636) (lf 99516339658901) (lf 99516339658901)) (node (lf 16711622837) (lf 84671790792716) (lf 16711622837) (lf 16711622837)) (lf 1126021967399051466) (lf 3506545)) (node (node (lf 8117414157133615939724) (lf 1157560353292206088) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1548473) (lf 127553684439066) (lf 1548473) (lf 1548473)) (lf 65978214719560) (lf 9150485866255372320796)) (node (node (lf 8560118009301034123428) (lf 1157536165915082788) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 119860459298954) (lf 137450899849266) (lf 119860459298954) (lf 119860459298954)) (lf 65978550091828) (lf 927833890671411240))) (node (node (node (lf 10671497355) (lf 981884782781349942) (lf 10671497355) (lf 10671497355)) (node (lf 64325255864357) (lf 17248977012) (lf 64325255864357) (lf 64325255864357)) (lf 990910679573102740) (lf 3522833)) (node (node (lf 5838921751) (lf 1135020364251758670) (lf 5838921751) (lf 5838921751)) (node (lf 105015911276699) (lf 84672327663636) (lf 105015911276699) (lf 105015911276699)) (lf 14832853197) (lf 3473791)) (node (node (lf 270361) (lf 1157555955514064908) (lf 270361) (lf 270361)) (node (lf 117111747322053) (lf 129753378816036) (lf 117111747322053) (lf 117111747322053)) (lf 8322416749) (lf 810734802801426462)) (node (node (lf 11476967565) (lf 1157559255793827878) (lf 11476967565) (lf 11476967565)) (node (lf 130305886871749) (lf 135253218738246) (lf 130305886871749) (lf 130305886871749)) (lf 69277219209270) (lf 810743598894448686)))) (node (node (node (node (lf 13356032135) (lf 927837189206294574) (lf 13356032135) (lf 13356032135)) (node (lf 61026049810471) (lf 1157532868319674418) (lf 61026049810471) (lf 61026049810471)) (node (lf 12322920488879407095878) (lf 137454926381166) (lf 12322920488879407095878) (lf 12322920488879407095878)) (lf 68177976049722)) (node (node (lf 927837191354269830) (lf 9150566947541339553850) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 9002857885867424645268) (lf 81372987424776) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 5973385289) (lf 3408193)) (node (node (lf 3959676955) (lf 9298276037806919712880) (lf 3959676955) (lf 3959676955)) (node (lf 12685058205) (lf 765703198936973334) (lf 12685058205) (lf 12685058205)) (lf 14967070879) (lf 8043492068447412797464)) (node (node (lf 100617059360903) (lf 141299189956630) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259986953) (lf 130853024677926) (lf 57729259986953) (lf 57729259986953)) (lf 16040706222) (lf 7379481348182792060968))) (node (node (node (lf 110512261243017) (lf 9150485879449511854132) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288719377) (lf 13154394180) (lf 3288719377) (lf 3288719377)) (lf 5436465169) (lf 9445872510601273245884)) (node (node (lf 221207) (lf 8855401035659521736776) (lf 221207) (lf 221207)) (node (lf 3825639465) (lf 107761266884616) (lf 3825639465) (lf 3825639465)) (lf 16711884953) (lf 3359067)) (node (node (lf 981886983952621706) (lf 1157518571849728008) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12819292319) (lf 16509747222) (lf 12819292319) (lf 12819292319)) (lf 1810593) (lf 1134990677437808664)) (node (node (lf 97318121824421) (lf 1157522971104264218) (lf 97318121824421) (lf 97318121824421)) (node (lf 8560262142083443769540) (lf 8560172053591711318066) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 2007219) (lf 7527172394363048755240))) (node (node (node (lf 42333143965709) (lf 7896125297933001785398) (lf 42333143965709) (lf 42333143965709)) (node (lf 3959857203) (lf 13556596769) (lf 3959857203) (lf 3959857203)) (lf 1744981) (lf 2105585)) (node (node (lf 98966516727957) (lf 8855401038958056620110) (lf 98966516727957) (lf 98966516727957)) (node (lf 1531963) (lf 93467883945996) (lf 1531963) (lf 1531963)) (lf 1126020867820175514) (lf 3449251)) (node (node (lf 52231030431771) (lf 141296639590412) (lf 52231030431771) (lf 52231030431771)) (node (lf 1515697) (lf 135250265948186) (lf 1515697) (lf 1515697)) (lf 136905372803273) (lf 927827293601644572)) (node (node (lf 3892690987) (lf 765703206922960934) (lf 3892690987) (lf 3892690987)) (node (lf 59928551710789) (lf 111063828348996) (lf 59928551710789) (lf 59928551710789)) (lf 139104933028053) (lf 9150566937645734903848))) (node (node (node (lf 13892722823) (lf 1135007170112225334) (lf 13892722823) (lf 13892722823)) (node (lf 93091568025198314593337380) (lf 1157555961688080488) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 9003002018649834291348) (lf 3473689)) (node (node (lf 48929945329673) (lf 1117009264277127252) (lf 48929945329673) (lf 48929945329673)) (node (lf 102816351084699) (lf 93468420816916) (lf 102816351084699) (lf 102816351084699)) (lf 16980353237) (lf 756683910691487760)) (node (node (lf 1319065) (lf 88520618328084) (lf 1319065) (lf 1319065)) (node (lf 14228750533) (lf 137449960325156) (lf 14228750533) (lf 14228750533)) (lf 16175177933) (lf 8043618172535514284062)) (node (node (lf 15906201741) (lf 882798996258062378) (lf 15906201741) (lf 15906201741)) (node (lf 130305886871693) (lf 130855440597066) (lf 130305886871693) (lf 130305886871693)) (lf 2039929) (lf 8855256906177794457646)))) (node (node (node (node (lf 40134926016521) (lf 9150548926545760272430) (lf 40134926016521) (lf 40134926016521)) (node (lf 16040468655) (lf 17248436274) (lf 16040468655) (lf 16040468655)) (lf 131405532717255) (lf 68727732084845)) (node (node (lf 10035389081661512712200) (lf 1080966173606936634) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 65424633258023) (lf 6567779555349635563528) (lf 65424633258023) (lf 65424633258023)) (lf 5973286937) (lf 3522881)) (node (node (lf 102815008792731) (lf 141300398063649) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341807) (lf 1071947978161569814) (lf 4228341807) (lf 4228341807)) (lf 778329) (lf 7527091320773662916632)) (node (node (lf 100066833784966) (lf 1318934) (lf 100066833784966) (lf 100066833784966)) (node (lf 99135754527527676485877768) (lf 97867943788586) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 62129722695729) (lf 783718702595293224))) (node (node (node (lf 900812294652559497) (lf 927840487741177908) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 7583703057) (lf 1157555959272161348) (lf 7583703057) (lf 7583703057)) (lf 7583965257) (lf 69826975227999)) (node (node (lf 1220629) (lf 9298239987019668127816) (lf 1220629) (lf 1220629)) (node (lf 8120639529) (lf 127552476479496) (lf 8120639529) (lf 8120639529)) (lf 52232909840411) (lf 3473761)) (node (node (lf 85837127663781805736280084) (lf 1157536164036034568) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 499745) (lf 91269800181786) (lf 499745) (lf 499745)) (lf 2105553) (lf 7527028272577902870556)) (node (node (lf 128104447402121) (lf 10335035418) (lf 128104447402121) (lf 128104447402121)) (node (lf 1663051) (lf 9076689894855773044786) (lf 1663051) (lf 1663051)) (lf 137455464251570) (lf 8855337967672552390696))) (node (node (node (lf 10537246859) (lf 9150512902146787754038) (lf 10537246859) (lf 10537246859)) (node (lf 12282405043) (lf 1157554860163170378) (lf 12282405043) (lf 12282405043)) (lf 102762974726248130400518164) (lf 3514795)) (node (node (lf 954862087519273109) (lf 8855419053356566134862) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 32439015923739) (lf 127552744914956) (lf 32439015923739) (lf 32439015923739)) (lf 6241869853) (lf 3391869)) (node (node (lf 10551960982613844549654) (lf 1157518572118163468) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 2105521) (lf 7453250307880231714852) (lf 2105521) (lf 2105521)) (lf 136355549880520) (lf 9298140883638609985564)) (node (node (lf 12550791339) (lf 1157533967026012198) (lf 12550791339) (lf 12550791339)) (node (lf 59928551661581) (lf 134153572876356) (lf 59928551661581) (lf 59928551661581)) (lf 2023543) (lf 1080956278002286632))) (node (node (node (lf 11745353867) (lf 918836587021303866) (lf 11745353867) (lf 11745353867)) (node (lf 101716973740181) (lf 1157555961956515948) (lf 101716973740181) (lf 101716973740181)) (lf 65426780905495) (lf 3440925)) (node (node (lf 119309428007061) (lf 9298140915524447191126) (lf 119309428007061) (lf 119309428007061)) (node (lf 9224227824150620029098) (lf 111060607123476) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 6376087639) (lf 8043618164838932889616)) (node (node (lf 327717) (lf 1157518572655034388) (lf 327717) (lf 327717)) (node (lf 5771952199) (lf 7305712385186817523750) (lf 5771952199) (lf 5771952199)) (lf 69826572574799) (lf 8043699237328807100446)) (node (node (lf 15906349221) (lf 1157536166317735978) (lf 15906349221) (lf 15906349221)) (node (lf 130305886822541) (lf 9224416983027188301898) (lf 130305886822541) (lf 130305886822541)) (lf 113643749955258445950812216) (lf 8855274920576303972398)))) (node (node (node (node (lf 84122371432583) (lf 9150666020136072118318) (lf 84122371432583) (lf 84122371432583)) (node (lf 12819226795) (lf 1157559256599134258) (lf 12819226795) (lf 12819226795)) (lf 16040714443) (lf 68727732019261)) (node (node (lf 9731940489) (lf 8855355999663247949896) (lf 9731940489) (lf 9731940489)) (node (lf 105015642841255) (lf 7305658325498614562824) (lf 105015642841255) (lf 105015642841255)) (lf 14564384969) (lf 3457353)) (node (node (lf 120409073885339) (lf 141303216980001) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228309023) (lf 1062947375842476054) (lf 4228309023) (lf 4228309023)) (lf 1827037) (lf 918817895323631640)) (node (node (lf 22542605918217) (lf 141302814277654) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595147973) (lf 127554758180906) (lf 128106595147973) (lf 128106595147973)) (lf 132507192107241) (lf 7527091329569755938856))) (node (node (node (lf 13624254603) (lf 1116991672091082804) (lf 13624254603) (lf 13624254603)) (node (lf 1450153) (lf 1157536168196784198) (lf 1450153) (lf 1450153)) (lf 14027448521) (lf 115457138711701987074490430)) (node (node (lf 5704687637) (lf 1135017065716875336) (lf 5704687637) (lf 5704687637)) (node (lf 12416639129) (lf 135249057988616) (lf 12416639129) (lf 12416639129)) (lf 138003676356811) (lf 3408241)) (node (node (lf 103914386186389) (lf 1071945231127920648) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564857) (lf 8707664928194223816730) (lf 1564857) (lf 1564857)) (lf 66528037642313) (lf 819740902544556060)) (node (node (lf 128105521160357) (lf 1157552657918656538) (lf 128105521160357) (lf 128105521160357)) (node (lf 120410416455883) (lf 129754318340146) (lf 120410416455883) (lf 120410416455883)) (lf 66528305913909) (lf 9298077839840896450600))) (node (node (node (lf 112710479126669) (lf 9150548930943806783542) (lf 112710479126669) (lf 112710479126669)) (node (lf 1482805) (lf 1157562556744679498) (lf 1482805) (lf 1482805)) (lf 121510330671253) (lf 3408145)) (node (node (lf 30238650343447) (lf 9150666037728258162766) (lf 30238650343447) (lf 30238650343447)) (node (lf 103916399648923) (lf 135249326424076) (lf 103916399648923) (lf 103916399648923)) (lf 8389369933) (lf 3506557)) (node (node (lf 999903581619609754) (lf 10805673996) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 46734412161093) (lf 8560172045895129923620) (lf 46734412161093) (lf 46734412161093)) (lf 1117024664621220008) (lf 7527028273677414498334)) (node (node (lf 11879669925) (lf 17248337958) (lf 11879669925) (lf 11879669925)) (node (lf 114912724082885) (lf 127556637229126) (lf 114912724082885) (lf 114912724082885)) (lf 69826975031351) (lf 7600869301964008489006))) (node (node (node (lf 13892837511) (lf 9298086856935755857978) (lf 13892837511) (lf 13892837511)) (node (lf 134702322573461) (lf 1157559260625666158) (lf 134702322573461) (lf 134702322573461)) (lf 122060287959238) (lf 3359007)) (node (node (lf 7969822190145161560200) (lf 1117010363788755030) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4094124061) (lf 134150351650836) (lf 4094124061) (lf 4094124061)) (lf 6376054863) (lf 918813497277120528)) (node (node (lf 12080971941) (lf 1157552657516003348) (lf 12080971941) (lf 12080971941)) (node (lf 113263121064070) (lf 9224173768856100552742) (lf 113263121064070) (lf 113263121064070)) (lf 69276749652046) (lf 8043744273325080887326)) (node (node (lf 1062952877965000868) (lf 17248370730) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 8707854109071898132620) (lf 135255500439656) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 9445854497302006923448) (lf 9150485876150976970798))))))
set_option maxRecDepth 524288 in
private def p24713 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b34336891d0c9a21b4325886f0c8214cc29685fb0bf216e42de8ccb08de20a407980cb0e3110ce08e864f10d6190429b852d0b3a10cc21d88510dea027c2014ccf846a08dc3d3802d0de93336299835318b9332e2eb811d0a66149453683a3148a121423b886099830474327886b0c9621bc1b388510ac624f41d68a6c997f040408e864d10da193c435864b10de190429b85330a5a0d641a680b708de05142dc873f0bf632f409986cd0ac6194c42886610806018437a823710cf10ec04e411d8c9a21b4327864b0a6614b42928573023a122c248849510c2216c426836708ca1a6e2d58480823b193c3258573023a1584326886d10de1904299852d0a4a32fc05b8cc10b7216ec2de885b1052119406580cd06ba0f9c1b387190e7e21340b384e3060e1a6c32886750dae04dc31381010992219c663c4b914a51a6e327886b086e193443682b902ce190429985250cd61a6c36580f1072a17e423b85d709022182660ccbf016e04742b0864d10da193c435864b10de190429b835906ae330439f816509c60c1c65e862906720adc15c86d70dbe1e9c38c86510cae1afc33d859d027610dc21d804d109a1bd401780a6998332fc05b864f0c9615cc08e85610c9a21b44358641198217ec36586cd0da6194432986570dae1b043388cc70e32059c07a8011196a1bd4664c23708761672663c64b10de190406480c710b620a426d8cc5860a18a2660c2b905661c640638828997f193c32585730a5a0d641a68cbf1982330e39f80630291330608e85610c9a21b4327886b0c9621bc320853306b20d4c27183070c5232f436b8339056e0ae432887a70e321afc07f859d005e10dc4264cbf8c9a21b4325886f0a6614b42dc85bb08d2216a65ec30709c617ec31486cb19771b6436b4cb9893232de07d8718996b14dc1ac835700c2029a659c64d0c9e1562423c1751395047e2ab8a70823b193c435864d10da14fc42685410f4e14f42b0864b10de19041ab8353023e32cc1248573023a0fdc1b3885b0b76136c05c81cb02e605f44148305056609bc314868b0d9e1b6a05cc64b10de1934436885b0b76193c435853f109a15043d38029005e32a463780d301710476327886b0c9a21b429f884d0a821e9c29e864b10de14dc299852d06a60d3423283b5075e211c42d802f02fa16ec14780d1023a1b8a659c11f0c9e21ac326886d0a821e9c1a98c69108f1934436864b10de20a418ac5bd14cd047e2b083150b5e1934436864f10d614fc42685410f4e14dc29e8533076a00bc38c8499057200b437a843b046e05a400885b90c9621bc320852d06b20d3465985cd08ce20a405b830501ea19ac33686510ca61a2436b86610d2209c43148623013a0cec27184d5009a0b4c39f8867108e047c0a34cb38c9a21b424c82b90c9e21ac0b485b90a821e9c325886f06a60d342ea885b02fa136c14480b701ea19ac658c6510d52115218ac64f0c9615cc435864d10da14fc42685410f4e14f432085330a5a14941ab8353069a0d741f383670baa216c2d585ad0b5e05f426381cb0512219c01683a1016e1bd423e816908760c544304caf8052000a4c3c9870be225fa656c10d0c12271205cc985069a14b41ac81490e7e32ac05c8718995714cc1ac835301f532a60218002994f0bbc12e4ca58406328e0238002823b0034325886f0006046c08e884710ce18243098a86994329342058a82993f01040974c9d8c9e161a64dc03b000532660208002992f09ac0bd4c958c9e192c2b94c93847e05f40e244f78c8e122c27b851c863b122c32382ad063a177419d85f909a61a42646c4451919046e08d80028d63147431d826d0d6132463448272991f08e41014c8d86ce0ec2645c4a506dd16a6327844b0b5132262d882a4990f0d9c27683fa990b193c2d44c8389ca139c1b74c818d1e0cea63fc5930b0131f60be81ca98ef16cc15346b98cb21af2269c6530d990c5626984f70d71092e18a824a8dc705b427a8063028d1ae6244851d08a7114c35986d90d510aa632b86b90a3909b637286e284970bf4154824b067631dc1364c7b8db21a2263cc1c9001e0eca63bc6890db21a3a63ac4ab0bfd31ce00783b098e315543004c6f847e0c340be81fc98db05bc62e853306b531ae09d82730cee1b3c3454c6982fa0c3414540f982de03e24e8c3670769273e4e789d106b5319e007800298cb0a040d8817e98c3033c63080d498c70b24630c4a918b925de13e80ce92eb25d44bb835a98bf05bc25680fc98bb05bc07e463f8c86141431f4c5b8db219d262cc6490b360cec36186c50d25315e327864b11ce15e44704c4f8c9e19346274c558c9e1934629c557070a0dd2628c38507120dac51d48698c9e19342a1854510d1313e2a1854511f5307660e8c4d8b6a285a625c64f0c96310a624c3e906dd21562be857910a9311e327864d10da21a42bb8856988b0e7c2ab4c4387ce15ca620ca810816292a61fc0c5130930f61e983ba98770a544d349b5816626d261cc09f000a00e40444c378bbe209261ac5dd11c930ce4e381a114a930c601c8c2f801a000a616c29d030d30ae01c8c29800a000a613c039000530961e783648fbf193432587df101616f44064c238c9e08742c44c21841e075260fca01041e29ba60ec0b31379306e532820f13bd3066058899a982f14dc299837b075d) (q (ReplayFast.packedGroup 6 0x1b341cc83970bf211441b885d7090a23a2206c64f0c9a047a1edc0410c9e19343258913122223b42dd8c29128501ce3278437087210ac3c4870500e6238a0a8c5330a5a11a2038c64b046208d411b81510b7a1c24038882682a30d4c1a6815100e21bcc1be86ee82a30d4c1a687e706fa1e5a08ec35706a630a40e440b9881a1c64327886b0c9a21b405c884d0a7e0474325886f06ae0d4c1a688470b7a20a40a888510ac629b41ee81ff040e00f41ed8003002200643d386858016324a1eec64f0c9a05f42af43db823a193c435864b10de158c49e864d10da02e4426853f09be103438c82b90d0a0f6c24a84370c8201341ee859d046e027c37a43dd82ce14cc29686bf0d82194432986a50cda0f7407a835d016e11ba0a8c64d10da103438c82b902ce02e442684950c9e21ac21b885b0d0e013403180610e7e1bd411b88670cbe198433186510ca6195433a866d0d261adc0a880f28d0f216c326886d0c9621bc42385bd1052103438c82b90c9e21ac05c884d0a7e125421b811d0a6e14b41ab834d0806081c1ae817302fa0e643d386a3046a06b432c8686908f1934436840d0e320ae4342864f10d602e4426853f092a10dc08e864b10de190429b852d14f217ec2b186d110a2195434f885b0732211c1ae840290b7103438c80b9109a004400a8cb50de910361ed864f10d6193443680b9109a14fc24a811d0c9621bc3208357069a216c65580b701960324414873f060a0acc2fd840d0d96081c32881731921216e1ed864d10da192c43785bd10b220a2342c64f0c9a02e42ab868490b3032c6554847809a193c435864d10da02e4426853f092a10dc32082b90bf61b34329840d02ce198439f805d0dea08dc04e440d809a193c435864d10da02e4426853f092a192c4378641197a10342b186f500c22142342c5b90c9e21ac326886d0172213429f8495023a192c43785370a5a29b42b188510d0a100c02680610dea103415b82b30f4e20a40be88468d0b193c435864b10de0474326886d0172213429f8a6d0ac621442dc83db092a14cc1ac835308c61a1402680610dea103415c8cb68d0b193c435864d10da02e4426853f12fe0474299852d06b20d5c1a9834d040e052439f8cb702e6193c435864d10da02e4426853f092a190415c80c10bf620a4368817d0caa1e9c3428235003206b21edc0b906da216c05c848b07b51db60128c5c87b714b429b811d0c9621bc327886b017221341ed8851080601341fc803f0c9a21b429f835706a6018437a876d056e0ae415987a70e3220a40be81cb004a000a245c64f0c9a155a1edc56306be28d205cc11d0c9e21ac325886f017221442b18a6286fb05f414740b986fa1e9c05c80110a660d4c65a86f50026334a1bec37d023a298a1bec0b900220474326886d0c9621bc29b85330a5a0d4c66a8cb50dea0f6c1fc8403076a0ec401f804d0a7a0df420685bd1052319c649437d8c9a21b4245886106fa000a206c64f10d610ec11b81690c9a21b4320840c8edb192c437864f10d610ec11b81690c9a21b432084338b761244206c5fb0d9a194c330809887b7192c4378cd501720044326886d0c8214cc296835906a60d341ae836710b616ec24884db07b614f42fd86cb0ca21aa422b80b701fe1c640618cc287b7192c437836710b6193443685bb0c9e21ac05c8011023a14dc299835706a60d341d981cb0392003c0be81990baa29c42c98a7f043a334410140b9823a1934436864f10d6192c43785370a660d5c1a984330a7a15043d380b9127a0ed40e5856310a205f41b388290baa16f44a140b98c9e21ac326886d086615043d3853d023a192c4378641199e332c0178029005a1c6437a8167093210ec05c885109be158c3b6804d013a197c33086630cca194432986550cae1a9433686b70d8e0f741ed80f30a3a16641ae840d10b2305c43085ed08ea29ea3b6c64f10d6192c4378563023a14b41ac8357069a2594027873f194a051a05cc64f10d6193443684330a821e9c01686f5005e1c640148ccb199e047429b852d0eda100c1b380b89973051c48ec049000502e6327886b0c9a21b42a087a7023a192c1ab834d040e02e40be85d48edb193c435843b0c9a21b424c8167009a027432f86610cc6194432986550cea19b434986b701e6054439f805980b2000a0a8c64b10de19042928359068a138c183851d02720cec0a8810102be1db2219c11d0c9a21b4327886b0c9621bc29b85330a5a0d641a984330ac6214466a891d1982100c026806100c61bd439f8169046e138c18388670cbe194433a8139027602dc65c8cbe99ab1934436853306a60ae46658cd398ba1c62668c05b00052476326886d10b61244325886f0b76193c43584330ac6214408e864106ae0d342fd86cd0ca6198448e893b196a250c37a82370baa219c103817d0ab12476326886d10b61244325886f0b7619042fd86d10caa1a1436686530cc2193c43584330ac6214408e85370a5a0d5c1a68ccf10ce100c10383ad02e629c40d685d502fa1e9a433c04d00c21bd40b4886688670474326886d0c9e21ac325886f0c8224f453683ad199e10cc36086530d9a332c48e885b0b7612442fd491d8c9a21b408e893d199629b41d18a45070a2474245837699970adc15c87a7005e1c6248ec11d127a29b41d6864f10d6333c21986c10ca6) (ReplayFast.packedGroup 6 0x22f2233c0210a6e14cc1ab835304e21de42338833107e0ed40648c9510a2003c0e4811f0ac629b451a893d13c6068c1c887ba90a309c4233883f0ef20324419802106ae0d4c64a88510016072242dca3b079e2972428c5370a660ed408f86ff0ac61d9c536884d8a821eea064c64d0c96032406385d48e3b14dc29983b50c9e1934395872d0ece1c72423c017127520fe13884670a6e14cc245800d076120ce006864b0c9a245432789130a6e14cc1d8848b0ece22fa233c009000e0084327864d0c9614cc2928353068a16ac2d7857308fa0a9c23380b900ba20a63e085631222200e2ee88fc8f83193432589150bba24023bcc35706a60d341a2877901a203541438c6d00020d5c1a6801f00ca1e3664a82068ef300042e68c95019e3334012801f00ca0d5c1a6817f040d1db61ab8353069a0d140038c6c8ecf14fc1cb8a330e3f0e2c52146ff8c9e193429985370762157c45e872d0fb600641cb411f8c9e19342af89110e561f5c45c8545022f006449d405d944230ec4f440218c9e193464a8117023e0f6c02e802104e2000c2ac85370a660d5c1a9848b005231cc0e244338c9e193429b85330762155a138c46306dd0086138805d0b721bcc026811f0a7a045c32688c90c9e231c320843319561c7c0b384990bf61b3432986610ece008437f874d846e10ec04c4433822e325418ac3db000509c608b8c9507b6193446482b70f821db4001405d822e32541ed864d1192000c02e82b70eda1f0202ec64f118e192c46586f30e9a017437f843b046e05a43c683150492013408f853d0c9a23243208271086623023a6c117192a193c463864b11960f6c3c68003016e1bcc026864d119219043a6806502ca138c183813b0cea008432887c10d1e08d4036806b10061de419082b706751e3608b864b1196193446485330a5a0d4c1a6828f195611a4419871f118216f461f4271816e047c29e864d1192192c46586410192033438f8833093209c2010c35706a6008400581c484e316f418282710db317ec34486d90d951db632688c90a660d4c15c876d0e3d0c5632688c90c96232c08b8353069a0a2c18a88328ecf32cc08f473f875a0daa37ac64f0c9a06dc2ac46f3822e32541ab834d040d119e50d8353068a001c4f182a113420c7614a80b88633010c61442d38cb2199a0c6c5af051d047e08b864d1192193c463811f0f8215044e58c9507b6000c00589e1033e001449d411f822e32541ed835706a6072c0e3811b800e000a08bc64d1192193c46381170f821504530864d0c9e156408bc1730c9a232432588cb0c9e231c3208117114a125429f817d10660dac2de8305056617ec36586510d1209cc05b811f0c9a192c299852d08ce175208bc6f3023600bc38f802d0dfe1934464864b119616f408b411b8c9a232432588cb0e7e0c7402681730c9a232432588cb0a660d641a9811b0dfe06343a684e3060e05f441982b304de02dc06086f484df0594635418d80ba0c7208dc17d0c9e231c21d823702d20c7402681730c9a232432588cb0a660d641a98833060a0acc08b871f01fe02dc3b341178c9a2324159864b11960c1432788c7046e05a418e81730c8214b41ac834d09321e3405b80c10e9a051401d883f0ca21a2436b826f022e0cec34886530d9a20a208bc2490c96232c320811b0ef2045c08c887711860b4c26a862482370d4c1a2831906420c7c43b88030172046c0c682a0907f193446482b30c821b2c414c5fb0a7a1e9e3be80028f1b193446482b30c96232c182864f118e10ec11b8169063a01340b9876784e61a24328865f01310c760b98c950c9a232432588cb0c9e231c299852d06b20d5c1a9834d063a14f429f8541114a1f0438c86ff0ece05a4101817d10660c143c681490e9a1e9c0e480ff0e3e308c06089830b2626023d3c2b3002200bc38f8499018203d41398c7b0cd51e3632688c90566192c46583050c9e231c2a087c10a7e229464a80b704e61a24328866b0f1a0044017871f093203d23c6c53d0a6e14cc1ab8353076a07241b7846314f2164c6118a7e8efb14dc299835706a600a463c47678c9a232432788c7063a15043e0864b11961cfe2de86f28e3314dc1ac8357005a029a18eca610c9a193c18e85588deb03fc38f431d863a1bce0be88328ddf193c32681b50ab11b4636889e2863b1934530864f06a60d1418e85af0b5615640da82a30172093450b46d185461a8e14b80b8863b1934464864b119616f4490830514c2193c463853706b20d5c2ac8557033607040da8385014e279c37f8185030e08dc1b0831d14720ddc1cf8a488d3f002c00146878cea1b64335440d8caa1b0a02ac357069a000c1ed817d00660154021820287b70d5c1a68207007a07fa039c64f0c9a1564017855680e301c405c80e300e50e5e49a8933071224ea0a8c5fb07321b44362869e80e70e1405c864f0c9a14cc29285ab0b5e155c24088fd11fe14fc50c829914e501c605c80df016e05440388385016e193c326864b06a60d343c687890f161df429f85bb018a250c53887670abe07041474071868a14941ac815f008202e405b8353069a01c41468003000a002c496829d0b66251a038c0b9016e037c071807302a20d14292835902be0f6c155864d00e223bc062883e80e30e1405b86410a66149429f840d00e2167436086530d3a))) (q (ReplayFast.packedGroup 6 0x188c21388e48d870e3c52046558a86211a00bc5370a66045c1d9836b07ce149400b8655084d1a3e32782270b11195632785890beb01ec0408002802f193c2c38059022e14dc29983b306da0d5c1ac836b07ee029c2fa83e70c9e0d4c00b81cb0c221a3c45c86fd02d208dc32a870108161b0c524470194b61b0e2de817d1061195632788b9085a190453f8a4714b216642de85f308121b0c4188655019a1adc3a484e30a391a3e327853f0e0a1a3c1c7862312811a3e3278a49126a16f400a883d01961caa311c38f081624da308ca4314aa102c53745f58c9e22ac47187010a7e24ec53880150b7a1c840658836802f14dc29983b308a6290c49d8a5514de102c45587c7002e1c0208bc64f0c9a155c015864f0c9a192c299811711de32342b944f78b7a0acc1cb851b0bf5119e327864b07bb0f2c2b94317860e04ea08bc02b00b214f4327864d0c96190429983530ab215cc6258c8d196a23b43818169087608dc2ce86bf0d821b0c32886530caa1b5c36686b707ba23a408b831711d6180c2da861118d2221441c82fd0b7a188a1eec6410a6614941a9847d0bae16cc2f58c69017220e415685bd0be90e5e2de8cc4862f14b42928117098e23aa08bc4d509ed0166015864f0c9a190429b85330a5a14941ac835700ae016423183e707ee0db447688ef014e0ecc2d585ad0e0614f423e84c702d210ec11b859d11d223ac36184d50caa1adc27b40598c9a14dc29983b10866017c02c88bc80bf045c1cb8a27071e28ca02cc4330a6614dc1d885af00ae16e405b864f0c820d5c1a9834d068a22e402c81cb039205cc14388310b5a07a465a82b3060a09cc17b86fd0d1221cc0b482370ca2092c34780b90676062c18b880080b314cc29b83b10866119a015c64d0c9614dc299844f192a00ac02c85bb00be1c741d883dd0baa10cc04b846788a629821eec5330a6e0ec4327835706a6250c51c8a49071622e41ee84670f7610cc0e544678c9e19340cd85410abe29c21eec00308ce05f41ee845314e11c7602f8059092216ec0158c950796113c29b85330e3a0ebc3968a7114722924371c38906c10c7650f89e706a60d1418e89a488cf14dc296834d01aa018c23386e28e5b1934325835706a617542d782870b561cb40e38353068a0a94001819900b60764637472d8a6e14b4019809f0e4f0cdc001471d802202dc32085330a4a0d4c1a2853d0dea1c742d785ab00e60a8c23e80b9055a01742fd85dd0da61c9c32b81670ce203d238ec3cb1472193c32685570dff0e141b0431d85420c72229c64f08a614fc3bc44538c9e213445c409786ae0d4c63e405f80b200ac64a844f016e193c32685370a660d641ab8353069a0d14002800b076231b406880d300be029c649811f0abe1d9c37e87bb0a8224ec009871c80bf0d5c1a2834d06a631b429985370762013402f848b0e3a072408f87670dfa10ec0b484910b76193c22980970132005411b88b888a7136c658865e80b300ac227845300b21bfc069471f8a3a026413786b68dff0d4c002800b19261bfa02ccc9500b2113c29b852d07f614b41ac834d1972034236dc66d0d9e1ad202ccc9500b2113c06844538056325408c84530005119e02483fa88a714dc296805b066f01141fd426f8caa198a08cc53306a6001462e402b992a113c326853706b20d5c1fb836d04de04640b381690e5a1c1c01580a6866b19fc0aa411984de193408c848911fe0c56299852508fd0486372867e82331934137864f12220d7426d8641066a046418a851c823332541f3826f089e0db419b864d0c9e14dc2928453121604643c5850711ca109c02080030102162208cc53306a6048408c800301a2009c62e44538c9a13e427e88e50f1601fc03c8002866f19342968525066e132448543378c9a14941ac834509fa057c3c54315885a10ec18a88e50e0e01a4001433589b602dc22943158c9a193c488842d08762394037870684df113c1b68c9507ce0d741e584db016e190429b85330a4a0d4c1a285bb0922115c35486ab0ca2194c33586b30d961b6c3148335066e0c1c2fd85f70a7a175c1d9801101ea09bc2d7847d062a177415280b8862b1d44064872684df19045248a5b0772101c204851c80af193c32580570c9a15cc2ea828708ce0c5202bcc9508ce09c402b826f0b9a0c541edc1b302fd09be2d780210c9e192c38f80b90b5615cc1ed85330a4a1204137805c8e3f0d4c1a282a084df193c3268828822f0e5c1c8871e80af119c1a98345022e09bc64a85af10c2015c2d58a3b062a1bbc15186a313a9015e233883f08ce298c01083d7079e0d5c1a6805712ba000c025820280af000c02b80ce90c316bc23380211436283c1eb83cf12b2284c368c03f000509be64a8467004209bc53143db943629ec1a983450da109be1ab80c90b7202dc327864d0c9614dc1ac83db122624443ad84df060e20fc41e82b3062a05cc137804d009e2146053870487b70d5c06485b9016e1934325853706b2158c48a875d09c220fc42082b30606000c1ed817304de013402780a70e1120fe1438314822f119c0108c95199a045a3bcc5450fad045e296835906ae0d4c1a6811703960a1c00180cf00ae080c0238146822f14dc29983b50c9a192c08f87790ac6245445f872f0fba14fc08b47798a6e14cc1da864d14da28d449e8391109a) (q (ReplayFast.packedGroup 6 0x20f40488705000a1a140d981c112e209f408e804300ce0bd433687888d0b193c326803508a6157c065897e89bf011400140918122137a139c5bd056609ca26fc17d10b200da1ecc3350ca2192c32789130c9a244426f88ed0d4a16e42de883d0db205f41ec88b9023e032c34243d9812a193c29b835706b2029c382864b1226138c0b283350ca219d435285b90c9a24442de883d0db20c5c02786f309be23b429983d913a11b6632784df11da14dc1ab8359012a029c38285330a5a0d4c05b86d901fe11bc3a4872a8d4b193c19a865109be23b429b835706b2025405387050dae19d43258913060e138c320853306a618a42b086a5016e03fc39580c1107a1b641ec83b50e930d9c010804f125205f400987d68db3193c1ac83530a6602dc07f872b018220f40be811e8d4b193c29b835706b2025405387050c96244c27181650a5a0c5c02786f308060d9c45c868508c6299a342c64f0a6e0d5c1ac8095014e1c14299835301fe24ac00a872a89bf193c29b835706b2025405387050dae1aa433a864b12260c1c27181650c9a2444320852d0b761244314856109be0c5c22b804f06ba100c37944df8c9e14cc1ac8353016e030c07f872a87b3193c29b835706b202540538705066a194435286750c96244c18384e302ca14b429284df06ba0d9c010804f086a04e41ec8101183a0edc4b684cd0e91137e327853706ae0d6404a80a70e0a0cd432886d70c96244c271864d122219042968559129e013c379817d080620f42b08396866b193c0b280950c9a244429b835906ae19ac3658685107a0cd43958499057203cc0788011016e029c38280130fae05f4320835706a60d3414781cb0b7214f42fd43358c9e1a1441e86cb0c9a2444299835906a60d1407d872101962694476827f09220cd415684de866b0d641a9853301f61c841a2864d0c9e244432085f70bae0a9419a80b88d0b19ac325864f1226193448885bd0d0a1cac36c8491092a23b445c80950a660d641ab8353069a0d1407d8c6d134a015c2318027066e000a36cc64d0c9e2444159864b122616f432086cb0bee175c33586850e561b64655471d91fa177405c46d98c96193c489864d122216f412f809506a60d144d285d500ae118c19b8335000602e42d7876d05411b2629b8533076a0d9c06a46858566059424c80c101e119fe0b384e301820c5a336c105112d14664c389848a0f132448344db8c96193c48984e309b61d6c06688ec89bf02e42d582a4866b193432789110a6614944d3848110050cce367866c82af1a4419d4095812a309a070c64f0b1102563278001012a0034036806f11c6163407089931346102c4ca80610789038632780950e3a1cac035878900de238c283806d10420c84006800500161de429e80e10c9a244415c849902ce013432589130c8214b41ac8353069a0d143b380df0bae02e42fc82a10d921b2c32d86510cfe19d40aa8101028a1d6c2718105062e225c0608255107902560028685012a0004327864d0016155c08e40958d0a137c327870501c21934488871d0e560ae424c81670c96244c320852d06b20d4c1a6877d0a7a002c04a88e3085e1464410807d0f12141c0ab8333192620f42de80c10bf61d6c36481450cb6040419a41578c9e1c743958167009a055a28cc64f0e3a1cac0b3804d045e055e36c8098812b002c342877d0a7a193c38e872b0e0a003426f864d12220ae424c8167009a192c48986410a6601fc040878910420c8411786d90132025428c843501da00840ab8c8d0cfe23b432d85bb0d9217ea36cc64d0c9e244415c84990c96244c32083530cc2194c36685fb0b7a324c41e46858c9e1c1438e872b02ce01343eb80130466001408f86850ca6198404a46858466004c326864f12220ae424c81670c8214dc299866d0d061b34079800d076614f40d585f90302175c3b344df8c9e1c14070864f0e3a1cac26f80051255137e008835306ae193c00987d7001607140b9801511721df429e864d12220ae424c864b1226190426f8c93107a16f436c827289bf192c327891306a60c14342883c81c3193c325891301c2138c26f875b00c60082396c533001a00140058c8d09161de2070c64d0c9e244438e872b05721264320800d000a002c3bc853d01c217e42fd85d70b721d9c39640e1816e193432789110e3a1cac15c849902ce013432589130a6614941ac83450d961b4c32886570cea19c418b80f10eb604f40af878901c211fc47e478b91da033441e47798a6e14cc1ab835303920ecc08f47678c9e14cc2928353068a1214153875191fa038c05c47498972241a396c0b70c9a193c488871d0e560ae424c8167009a192c48989a501e216ec2de866b11da20f432880cd0cea0c5c3ad47218c96193c489864d122216ec2de88ed019620f238ec35706a60d341a28c2b18d91c1e26586030c491c0e62e872a866f14dc29683368e030ae42fb80f50da61bf635d86708b3b08c42ce46c38c4601641c48c1f13c101664eb89f3041e291a00bc64f0c9a14dc29980170762155c02c4655841e24ba311c9f1146e083c4ea40598a5a005c02c8533005614dc1d8805f08ca22b208bc0450d3d005e327864d0a6e14cc1ac835706a6045c1d9836b07ce0fdc0538017122222f438386550fb6072453086c3126a188c34789408c47193429b85250aea) (ReplayFast.packedGroup 6 0x100c19b8c2f002d033632780230eb60d3404a852d06b205240a38357050e03340068003008e07f2066c64f069a0254296835900461d6c0a480cd11da136c326891101921cac15c849900ce024405b864b1226190429b8533002e100c1ae845706da1aa41d986510a7a1b2c2fd40938c9e14dc1ab8359012a029c3828091128614b41a680230eb6051c0208ccd0e56004c3eb806702920d4c001800b0e5a0c740e2827d01a5019e327853706ae0d6404a80a70e0a0244296834d00461d6c0a4853306a6015c4a180670fae004c3814091869a025429683590c9e008c3ad81490c96244c32689110b7616f43c54071808230ba033c64f012a192c489864d1222024441e85bd0a5a02541a683590c9e008c3ad814900ae299a011c0950c96193c489864d122214dc1ac835706a60d341a280670046029c63687050e5601c4010804f125203b4009894d0fae015c4b485bd107a02461ab834d02fa1e32038c64d0c9e24441ab8345069a0d4c0118c6d0e560ae424c853706b202540538705066a192c489830709c601c404885bb0b7a23b441e8397190e22e408f801507b202dc1be409180e214dc04a83350a5a0ffc2b0864d0c9e24441ab8345069a0d4c033802318da1cac15c849906b2029c38281310c96244c3208943197a03b400a80130a7a261445c87d7190e025c06b40718a6e025419a852d07fe1584326864f12220d5c1a2834d06a6019c0118c6d0e560ae424c8359014e1c143258913060e138c0b286410a6614942dc86290dae194435986cb0bee175c24088fd08ea258449c80930a39008e19a80670c96193c489830709c6025432689110c8214dc299852d0a4a0d4c1a28011092223b41cb82730e56126415c83d9004616e404886f3190e0ffc45c856100e218a436b86510d9617dc2eb8481054e23f4003847707022902048c09506ae0d3400284670121008e0b2864b0c9e244c27183070022124447683970a0e04e4139872b0c9a244424c82b907b202dc299852d08de194c010802306d5194e325864f1226138c1838011092223b41cb82730e561934488849905720f6405b85330a5a030441e8353069a11bc1478367000a05f401a45078c9e004424888ed04e61cac325891309c60c1c1cb864d1222126415c83d9016e14cc29685070b7211a2011cc950045141e33d86570dbe19d432886cb0c9e004424888ed04e61cac325891309c60c1c1cb864d1222126415c83d9018220f404a864106ae0d342fd86290ac2081c0be845312c2025419a852d0a6e15841ff802300410f660b283d884e70e5c325864f12260c1c2718165012a193448886410a660d641ab8353069a03ec39080cb016e20f409b86770cf6194c32b868b0dbe09cc3148173097715841034491866a193c296852506b20d14248810102be1e2408385068923193432789110922192c48985bb066a0c1c2718165012a190429b85330a5a0d641a984bb0e5603ec05b81370cee19ec32986570d561b7c22b862906ba0fec010805707ae25a225dc49102ca0ae406183d981ea1a1c09b433587b20cd40248c2887b312ec49c864f066a0404326891106ae0d141a6835300ce31b439582b9093214dc1ac8095014e1c141ec8907098a01243258913060e138c0b286410a6614940768013026e1f5c33a86510d961e9c29e85fb0bf216e42de85d7107a16dc24082570ea112ee3278357068a0d341a98c6d0e5614dc1ac8095014e1c1445c801512710f662588335009204c41e4812900fe000a00bc561002d0cd61db8067012a193c325852506b20d4c1a2815f0f120cd4483810709fa254c1ec872b01be02e425d80c1107a196c4e2861304aa322232dc64b0c9e244c1a683450c06182444b825505f112ee326864f12220ae424c864b12260c1c2718165012a190429b835906ae04dc33a86510cd61acc07a851d0022024c42843d98c9e0d14292835902be1e2427e81070c96244c18384e302ca14cc1a9834d01f602dc3908137138619cc32d86af0976180c30488970b5e0be219ac64b0c9e244c18384e302ca14cc1ac8353072e0f6439580fb016e1c8409b89c30cf6195c36f833487b3019c32783450a4a0d640af80d90f110e5e0578066866b0c1c27186410a5a14942dc870680cf192c3278913060e138c0b2864d12221904299852d06a60d3419a86510cea1b5c03383d90ac20e5c3148627107a16e42dd828f11da02dc09b868518961192342c1010c06193c2968525099a331c48343d9812a0d341ab820700cf192c32783d90ae6193c32589130c9a244418383350ca21b5c271864107b2158431485bb11da189c30185b9072e20f4033867502ca14cc296834d068a0d9c23781e9016e09f417b8137112e0b744c643d980ce0cd432886a90c96193c48984e3012a193448885370a6614b41ac835307b2100c1ae836711da16ec2488457016e030c07d872a87b30f640338021012a253c011c0950c9e0d5c1a6804f0e0a008c048cca90405019e19a86510dae192c3278913060e138c04a864d1222190429b852d1172019c47685bb0c5215841b6840300420d7c51c85d502fa0242336c56106ae0d34023820280cf193c03380b7012205f441e80c119561caa048c64f0c9a2444229855f133d019e1ec8173066a194434486750c96193c489830709c605943268911069a0d1409b810104e6)))) (q (q (ReplayFast.packedGroup 6 0xcda0a2c4990572059c32080f1131e262c33882970d761b4c2fc40c1800600141d9407794c2030403b864b0c9a245400b85370a6614fc2a088bf0fba32bc1d940c180ee192c3268915002e0d6429b85330a5a0d3401c8041028e1d740b28a610a7e150445f87dd076600b40088145005e1c24397843b0572126404d86630d8a19bc07a80c1046a054203bc35d0c96193448a80170c820d642968525069a0dc40068077117e10dc29f8495072a246c34e86cf0d6a309c0018963008201144df814714aa1d7409a851d096e132448643218436077203bc00d0c960d341a283d900060104021804505ea227403b8321072d0f661d083530c96193448a801707b215043ee800d08ea0d64299852d069a309c0018041028e1d7422b80ff085a1cbc06080971081115e1a9827d18c10f6600683a108ea192c1ac85370a5a0d5c1a683d9092209f46138003014e258c0208709028e1d743648456892300340018a190c960d341a28041008612421ecc93b0c960d64299835312fe03fc1ec872e89230bd44df8a0105ae227223ac357069a000c613804303f911be327864d1889119e01e800288af013c465442d80ae2614325864d122a14cc2968353069a14642d9828d108216fc23488f086fb193c326853305b70ec445f855700bd0ade1f4828f807e019211ac17d1081054602b864b06b214b41a9834d016e0524147875d018221020a2c0170c9608d411b87dd005a1c22039c8410b7e23c2036c6c700b71aec332405780e60134325864d122a16e402b805b19561cbc15c81450a7a190424c85fb0d9a1b3c360866102ce005c3a6870900da01bc41388e7046210b42bd859a80e7192c32689150b72015c02d8cab0e5e0ae40a2853d0c8212642fd86cd0d9e19840b3801706b214cc2968353069a05243ae80730e1208dc21d8151001a002c04c809b009e005400988cb117e1f746498c8d0ba90546002805a80e70d6429b8357000a029a02dc1450a7a16e4325864d122a193c320805b02a2309c039872f057212642fd86cd0d9e1b0415b87190ab10ade29e80170c9619041ab834d0e1200c466481c1097501ce0a2807300b7016c29985250d35016e325835906a6015c29980ff0e5e16bc2d5864b06a60d1402d41518c9a05143278556828b05441a680570a5a0d6415b814502910546325864d122a005c22b81510c96193448a801700520b6a0a8c64b02a10ade1be864b0c9a245419a875d002e002415b8457917e100e29f8a60856f14dc29982b7075d0df6325833502a314dc2998151117e00341d941518c96015c655872f06fa0d743268915057216e400b86410a7e05444bf83d981da267a1bec64b0a6e14cc1da88bf001a017a19acc2700450a260be8288856f192c3268915066a0adc15c87dd005e1cba19ac3a10022015c2dc864b0c9a245400b86410a66149419a872f093229842a087dd005a1c2411b843b06fa17dc2eb847d12020f64465836711e2030c4be43d982ca1384027809d0cce198c34c86c50d7a19bc28e847501e50df600b843b046e192c32689150932059436686d30d9e1aec3308671013a03d402780c311960d9c478433788fe240219ac64b0c9a245400b802f05b71f742a08a6082a310dc29f849502a1016e152805a828b326c0a2411988c60db2089c4c70786000a02bc5af00ae16ac006864b0a6614941a9834508fa0a944378119022503362f680cc80b70334437405780b6015c29b852d05b6118c39342db80b619343258357069a17541438ca903f9016e02b805b0006015c0318119019e1734068415587420daa066c64b0f820334480411f8d7619ea089c7c112021cbc066c0e3134d008e011800280f701ec3ac874502261cd203dc11f0ee6041c449407988320f2203bc33700ee0b6c16e89ec80ef283416b8a24804716e4296835906ae0d341a28041028e01140218023040616bc17a8321072e01e403d80c900ee03343ac87450e6a044c19b40cd869a0d142d782f506420e5c1be833480f70d341a282f50a5a0d640a380170c9e08242c6807b02aa22042bd8967019a27020aac52d069a0d640a3834505ea01ec32782090b1a005c19b810d11ba15ec4b380cd8266260a03dc64f0412163400b864b0eba1d3c3ac87450af6033203cc34d00860d1417a804506420e5c325807900f603240aa875d0e6a1d643a28609022627121cbc64b0c250c862968525099105561a6834505ea158432581550c260df20aac1650c96190444e88930ee6138c183862909fa0c8408386e102aa1964340437d823e0cde4d689c505b226ba19ac8930ee6041c4de4273802e193444d85410f59047e08681050f0d0326064873c81af0b740e940cd8c122a0a064c64b104e207465687f8812b04344e24093992a02461ab834d040500ae4f08a73052e2862011c64d0c9614dc2968357069a015c1fd84630baa0a1c0fe40178c9e14b41ac834d012a008c3ad8147002e00ac033c009193100ae1a680950a5a0d6432780230eb605240338057028e192c48985370122000c3368049066e0ffc231802b11d90246326864f12220d3404a852d06b2008c3ad8149016e024403380c90e56059c00b80110c82126438085d70a6614941a98345000e0a9c242871c80cf024453340178126019c04a864f00461d6c1a6852d06b2052432589130c9a14dc06685d508c6) (q (ReplayFast.packedGroup 6 0x6040238663023a14cc23e867b0ca619c432d85f914e519c629b85330181194e5378a8113460a74329457d8b6a29ac0ed85b50a4a14b4265853308fa19ec27041db83b6198c2e68181068a0d4c15185330a4a11f4327805d0cf61cbc05c857910b9076e52085250a5a16d417784cb04b616bc331818103b6075c2be83c9080a0dd41bc811d070a1b345308a6b0cea199a2bec5250a5a132c299847d0cc6193429b842714d61b2453482db0afa18441da867114fe17c447a46639846198c39ac5b30e4f1934299852506a60d1415087268cc7308c33189de8db7192c17986db0c25198e611864f0b120824331872f80ba0622331c64f0b0e1014331872d98aa2902331c64f0b12082461185af0e5a292c5218a490be2198c14881888cc7292c299852508fa193433d866310bd1cb632785870e57101433d837882eb098c0ba472788fe17b236bc6d700651c8623b83788caf195c2294661951629d433086528e3b27cc500838913e1177e32685df186a02e22efc5d90bbe215a38cca470b262912384c5f10bc917ee32785fb0e1215142a088a68e13193c32688df0a8622a2383c4530a6614941a98345090a0a9c32bc6570a311c160d181868e0716ec40a4701853a268a32bc5df0cad1bce327864d0f22202c2a088088db7131460e46d98012000a342c68511a91b363388a808afb149429684cb0a6611f4327864d041215f453586c911b2235c46e85d90af22a022bec57d0d9a2a0a333c64d0ccd17ee327864d0bf5194e327864d0ca51b5e0cd81848d37193434d466b869a0d1460e82fa8ccf199c33587950a7e1e3a34dc69b0f9e14fc3da46cd8c9614b429288d511a61a9430384cb05de21e228cc64d0a321b32331c66313ad1a261e783ba8cc319844f546718d12291a28cc64d0ce2313c28c468b8a4a14cc242864d148e29bc51b83890d161b3633888b10a821eca365c88f0a821ea232dc6310172114c32d89e08d93331c4de46af8c9a005c48585410fa512ee25d84b70c9602e425d860710c91aae327864b002e2414303888c8d53185c307467588a6195c33a89de863b193c18e46a58c96234c46a86051199138632584e1096e222c30288888d3b12e41de44e18c961384443469b8c9e193445989030a8a1f32333c64f0c9a199a345ca810d1311dc4d1467b948219ec534468791ca202c2bc88de8afb193c2be88048d0b214c2ed88d08d03193c32688fb0bb6217233dc477133519c632786708cef101432cc2090b19017632c898b00ba0a644e944db8c9e193432584da8ceb193c32581830af21f5430287cc8ce31f2462788ae8bf319bc229c64d002e114c2fc8543117919be3188a688cdb14fc400466b8a82150c3ff4667903e1e4c2a287fc8ccb18c43514663853a264a32bc64f0c9a195c43488490a82212a330c29d1351196e14e899e8cb313f402e46578c9e19343d187a50a7e1e72329c85d0f42150442f46518c96203c40686298c0a0ef22fdc7c30f8a14fc3d845f98c9a114c3ed45cd934602c450e42db8c9a0b6a2cdc64f0c9a202c404853f0ff515f646a8579119d0b6e16d857d0bb617643f6457d8c9a0b6c05c85dd103100ae1a98345054600ac05c45198a7e1f2a283c9df09fb0a5c50b44e191ee181c47c44db921e1f542a288b68977192c05c88430c0a211225bc60b0c12015a248c45711ba181c46d447594ee102c52244578c9621ec440860510fd10b602b881d0c121fe21ecc5771035025604a83b58afa15ec00b40958c9e03242bb87f70e76182c04a4395938212e4541437d93820b74541433787ee15ca18ec7fb115615e4453431582ca030c15a80f485b71fc461b881684cb1114273853a846b19242cd4231846216620a8c64b058e17442fe414982da05220a2c3070c4d04ee28f852307fd043624f8511087e14ea07ec16505fe043409b40cd8ae20dba052c169009e138409d40938572126428e86db01e101ce00280a5037200ca02bc057000a32a4039405780e6010c0018057106501ce02b864f0c9a192c29b853300e6001400682da80e7309c296853700ae024c1fd8045185201ca048ca6f041e2782039c64b0c9e0d5c1a680730ae6080a039c53706ae0d6405380570a6614b41a6834507f60114039800d0832022464e822b06fe0ed403bc6ef03f901ce325853706fa015e32580170c9e193432083590a6e14cc296835706a60d3403b853d08de033401c80410086051c3ae816500e6029c3848237087602442b08cc90d8e1aec332809b0e9a013c46580fd00ae03fc3978015018622fc64688f081fb192c29680cd00820d341ac8039028e1d7429b83570c9a193c03b804300e6029c384801702ca190429e80910ac2332436386bb0cca1d3402788cb08de14cc07e8559191a31bc06a40fd891601da039c3ad0aad015e0668039129a015c4c2864b0a5a01041a68359028e1d74021807708de193448a85370a660d5c1a980a701fe24ac384872f0026005402787dd117e232c6468c6f00e5033602b864b06b214cc1a9834d0006001400580fd0e5e0544066828d063a05144208265131e03b449840cd86a6002c1a280cc82a30d4c0058345016e0514066cc770c960d641a98533000a03f4397807708de1934437831501990516325835906a614cc00280fd0e5e002c03b846f0a7a193448a8525068a0a84437814501c6) (ReplayFast.packedGroup 6 0x15cc2ac83b107de07040fe40df9896037c022811d00051a2e345866500b20742345c3750d4e0e240c289d4823b002c08e465587120dd206fc4df0a6614dc1d780e1080a193c325800b00fe001402f8573077e1a2c06f837513ad037e3c7853306a6317405c8357069a0d1432a8a01103602443b1818901be1c4232ac667034619523c7c94114de068c4f2468b8a6614dc1d7864f0c961e3c3dd87b90f6e1ed42bc86050d1616c4541433982d21a5c34a826f0666026c19c80f48287050c0a3830f01a5215e188820290ab08f42d24853801e0662428c5930ad121362f8854890970e142ad48498476029a40dc99f133a0d6a047c159044a023a3b6c003109220140e8876d07a600e440d48498006201401c80b303a21db41e9884780822b1a149c473052521160588b1690870dbc22785c8908308fc101469185961a4241fc15f011d20f6186823906b520e64b0895f06b520ce4de89b906b520c62f8854c8b8b17c42e248298b52091c1b584471909209e1d081c89043090c2d2481d81622caa40dc5b515a1206613e8817838205fa40ac19b0bde1572402cc99100a2d2c05985b51781201664c865b0b6a309c56380b315a1200e0da81948fff0e4415245a9848616a23fdc4230b1d1fe609880528fef309c1ff47ed88a230923eec20f03a11f6e2da8b5a8faf102c390441388261e2a3eac2c10bf91f4e1c582a48f9f0e2415247cd815e2c2a3e5c00b184d1f265d987c781622c8a35dc6bb06e91f1614e8b0a8dff0f3c37284050dfd1c1e1b0870707711f0e58a85b50f8302c45bc47b3859617f23d8c39f06d51eb65c5874915411e9e20583b88f4b111c2d2479d888216923c9c19b0f251e5625084808f27164c2a54141825205b40a0853a8f230eb41b6478d8b260eec0ea856509620b3c30a86128f170e6c1bf4789873e0dfa3bcc19f02ed0de620583788edb0ee42bd856885370a740c4429385360a4c3294767873e0e023aec26302f51d6e0d181848eb3067c0c24751871e0dda3a7c5f10b8d0b8e17182ed06b51d3616781d28e9306a40bb4745833605da32dc3d30cb51cae11381948dff1bfc1bf465b83a20ee42b482090cb51c9e0cc871d84120742383c385080a0dfa37ac2090b22162a372c3cf07711b6e0bb81d1033608240ca46cf8616080a362c2a90dd11b0e1e9856a8d7b10141dc46bb87720e1435cc3cb06d51ade01d813d02591ad61e983b88d6704f406a4095896202520b3c5d70e0d024e0b380928d4f02e436144f78c8e13da34cc0b90e39167605c89fe862b124c18a42318c9208c20a2c6450289016605c8058862f19242ce416582ca0c5a321c64d18e104e60b28138826f059409b463b8c8618ea31ec6430c7918e632186388bef191c2fb409d82d2027204cc169013103d60b380f481e3059c07840f382ce03ca312c6450c49189e32286268b3319242cc467d8d3219f2350c6bb0d411a9636286a6816b1b9405a451d8d7a147234bc6b70a391a5635a851c8d271acc28e433b8d2a0cea334c693067502d633480b482c718c42c1415382c6054a04dc16901351a463268c748d1b05a43a640fd89ae03f2342c4a519191a0e1618c928d030b0c634467b876a315a053c171014d050e0b68142828f05b40a3415f82d6057a2d3c64f0b4d169632785a48b47193c2d140ff82de03fa07dc16f01f518be325862e8c03193430045ff8c9a17fa2fec64d0bf918b6325862c8c57192c315466f80960f22332c0b913e506ae0d5833b0d22198e36786828cb71644202858a8ca70cec28e86b90d2d17e60d081768bbf1a3419d457d86761a6434b4433884600341c1424f83a6093c0bd43598342061a152c3cf06c1076e37a84328227095406740b9822616c405c81130b6a0a9205cc5330a4a11f408985b50cc614dc1a983450546076c5238a111496275c14b8c1d01721b6c21385df188e15dc2ec868083b7076c2fc811283b7044c2da860303b6193c32686850ab2066c02e81868227290439380430d3e29ac08986630b9a0d141a982a300ba19bc05c411386b2010c29281db0c9e19342968353068a1cac1e283c909960bbc153855904ba324c002811286b3198c29b8525084e15f4190873d054a0d6429283450e8915f62968525098e14dc331842706a60d142be85cd0546196c4f58a2515160a5c329465b868a0d4c15189df0cb6102c52e86651425196e299852508fa19ec352457d8afa196c535474585de057a39ec0430436002c047432180860c8239dc0470e5f0bbc0ee47278b661b2660c8a1683b719c40ed46858a6e198c29284270a660d4c1a289e513d227644f5840b0b6a0a8c23e85df8bbe193434246758c9a005c472853f115519c6021869e854b0d4c1a282a50cc3086c00581988cb714cc292847d0cc614dc213867b0a5a149430184c70d4a138420582ef14ba1b2431888f883b7076c4ef425b8436002c12d81988ca702e4541864f0a6e14942138855031117e636d8c1c8afb198c53241db8302076c2be872688af115c25b84908afb16cc0ed44fd802e193c32584fc8923192c24844fd90fa181c47044bb948e292c5218a4d0e3218c400b41db83b615f425d804703ba08240c0872e8977307453585250a5a30742658181068a0d4c15184bb09fa29a22bec57d0b6a14cc292847d03020d4c1a28047023a0a9c33d86610a4a))) (q (q (ReplayFast.packedGroup 6 0xb4015800f032a214c327864b0ae619342dc83950b6617ac340838106ce083441187e50b7e204a106c25704190e5604b839502cd08361068810872b16e4325864f0ae60b6c016802b10a60a4400781950b6a1a04534846f0c9a192c1ca839910450e562378395073317c453043958c9a095c408836707020df623885e484af16ec12b42db812a28c212bc5c10fc508c62dc85bd0fce095c340402b812a1934299852d05b6015c412802b0b560e54016846f14c211bc3268825002e0d5c1a983be8057193416d8825002e0254016835706a600ac51d846f077e29ca015c2310c9a0b6c4128017012a192c3278573005a0d5c1a9837d07ce11bc1cc802b077f150429f8797104e20021ccc52d0a4a16bc2638a670c9a209402b85bd0be21f9c53a825908590df6326882500ae14cc296837d0b5e0e5651c84650e050df64ea8353068a0a8c3518a0e85b70b6c118c5b50b6208c219bc1d1140d08c61a983450546307418e85330a4a08c40e88a08863b011c17981dc85b7025c16d85b302cd0b6e1a983450542025c016864d05b617b419b831c86730efc2634337942e266c14a89de863b193c32687f10fde15dc3f5837b0aae100c3f442db8a661494534823189020b6a04ac02d001a02543644077870217ac03b420d8b7a1f820b3ca690c6229aa04ac20d012a192c32781670ae5032650686311411025629685b50c96193c2b9820d07de025c1a683450006012402583c3028e0bec04a845714d5025632783b5012a0f64064420d86ba193c32585730a6e14b466883fa82cf0f04001409781c2299203bc5330a4a1202016c0e10c9e19340168559033601dc04b80df93ca059c06f818682cf16cc2e640df93ca1c045404097817200b41ab834d0dde059c0fe4077805a02e41ab834d041a01dc016864f0c9a155c04b855903360e1419b837501c200b4327864d0ab2066c04b820d01be08c419b85370a4a109c02c839906390cde1da840b030a275a18ec0590ca22932118c64d0c9e15642ab80b90a6e14cc1d881c10d4d0836326864f005a156406f853701c21494213816718720d5c1a981f90389059e327802d0c960cdc0ed4097869a02e406f802d012e0d5c0fe853701c2149421381670f9627620b3c64d0c9e15641ab8353030230e40e24097817227dc326864f0ab2066c37789d900bf083c0c2402d81be14dc0708525084e02e41ab834d005a27dc52c805f03fa025c09287dd13b1025e51f8a550a6e14cc49b83b3071e0c7202fc05f0c9e192c19b402d82ce0004070809714de291c05c8a050a6e149406f84270c9a192c320852d069a309c0208967028e27041068011046210dc016802f183a19ac541839506fa13342488741111e224438d86f70812101c271813309320ce221bca050c9e19342968525183a19ac1ca837d099a1b2c446423181be02e40708a050c9e19342968525183a19ac1ca837d099a2234447853f10e108360708041000214dc29280df084e0d5c1a280a702be02320b3c0e1012e29bc52380b9140a14dc29280df084e158432785330006001408e800b07662504333816713ca1e3c2fd8453071e08343db84070c7e08c420686e6862f12c41678612812f025c1da8301881603ce0e88664812f14dc29980e10a4a037c2138097063a0ecc02f80b90c9e192c1ab834d01e615cc1fb81fd0b3a083c4ef812583661eea079c05f0a6e14cc070852501be109c04b831d0766004405c864f0c9a192c320880f1012203440583170de616543be802d005e1bc43898169057212641cc8125086e1fcc180831b06761bf407980a901e910de50682cf03a90496325880d101e0d341a286070c0a1fcc40382fb024a000a1ccc53701c2149406f84270172193c32581d10ae616b450383f718de1f7a18bc0b9062d025e06f853701c2149421380b9070a1ff420580970b360c5e0e88a00812f1ff4205805f06ba14dc070852501be109c05c867b0cea2804048800b032a025c00b881b0f69025e33d85610c9a10dc2bc831711ca1b1c35f86c1092a1a8465d84d3073213dc0088097106d1ed653a834d068a005c27e863105ee16cc53946758a6e038429280df084e19ec3fe840b070a017c05c87b5071e19d42bc881b0c520d5c1a68a0d1296083c4f58c39036607f241ac3cb0771206e326864f11be02e432585330a4a15cc2d683f70b6231bc23e8835119e16f42ec8a848ffb0e1429b80e10a4a037c213864f0c9a290c3fe859b0cea15e446f881b0b5a29242d8881f8be2292a40dc0b9069a0d14526863109fa292c2d982f68ffb19941da81d08ec70ed4327864d103e15dc412468b94aa28fc1c48a2880bf14cc29b83af01c2149406f84270d160c7402f8c390a6e037c327864b0a5a0fec2b9468b81be038451b8a59148e29bc1c4868b139a0d841e881f912cd1a2e070868b02ed1a9e1ab834d03f91a2e0d081a9033627943dd894081bf1c4406f85330a6e312c1d780e10c9e192c2b983cb07de1a2c3b1831d00be1eec35386988f77001c0ca47b58cce0ed42fd468b869a02e41ab81fd0a6614dc1d7868b00be0c741b08a36863b193c18e83b50ffa15dc400468b8d161d8e51b8a470dc629ba345c1b3033602e43458a0113c202440c2468b8366066c34583b50d3302e40e889f10d320d82388cc4b0172193c326864b0a6e14cc1ab834d0aae) (ReplayFast.packedGroup 6 0xaa40c281870dd20c8c1c64055880601541598385001e0dfc20281390962031c03b82090192192c21686130b5a16c416783c103aa2822216c38512960e441dc86b9147901de159800f03320e1403b440385660f760078ca8871b176c31d4055870a0acc0078055071a214c10d834d06ae008c0ff438d870a0acc007807680ab008c0d9805502fd0ace15985b105b7031c53542b3818e29ac32785ad071a0f0452e82b318a20b6c2c343c18be2299a1c6c81f14910df61c2836b0d150ace29b8525084e14fc00b813909f61254063864f0c9619044918a5d14962a04620838d11c213542c082a906461ba431d4139818e008c09c82ad94fa008c2d685b1051329e42f88a7a82730e1407083cb06d604e212ac3cf03a20ef41cc83b5146d04e60638139038f297c1e78a3c8273071c1e785ad0b6204e451c41c78b5a16c452d81398be2216a064ca5f0b6216b41e08a5c818f032400b81c70c0a031c070c3bb14a5031e0e380c9002e1814301864f0c9a031c2168902818f071c1e183cb0c2e032400b86050c060e142968525069a0d141b580c70202133435582fb05f2075c07085b30b5e216c3188a7e818f0e1406483cb038e0dac00b80c70a0a04e400b8629145104e61e1838501920f2c0e3836b002e031c319885b0c2e0f3c2d58a5a818f0f0c1c283cb038e0dac12a8495086218743208693018e316c09c4255922e0f3c48c41398a5a180c292838501920f0c00b81c70c0a187430f84c70796193c3a9836b02720f5c1e98a28818f0f0c0e3861d092a190421882a90a8a0f2c30b80c9002e181430183850c9e14cc2968525018e131c1b5885b0bb2120447940c78da6180c29685250bae17dc15c82ad0566131c3278353069a1a6c355872910c620ec06382550511071e1e180c90acd025e30286070046193c3148405012e075432c8a768193294c1c285430a7e071c1be83c30a7e164c30b83dd0c0a0f64301834d068a0324301852d0a4a131c19a43dd8c0614b4292834d068a0f642d782f7098e0f721ecca07077e29fa1bec3c30b26185c2b180b907b20fec540840306fa2794380818686fb003c0cc838105220df2201c209030a086c4f243fb8d7a32721ecc3fb01c2308c10485ab07b10fee2d58a7e838f294c1c281c704610f660c289e6838f071c1e1c02314c5071e29e85930ad60f2c1e783d306d628dc4ad81c713e20efe0158398838f0d5c1a981e71846071a1ccc64f03a219dc1de439782fa07fa064c5af05ed008e1cb8a530046032464a82db87961af2135c1a1030908c61c2864d0c96136c2a1853f0fb1032606481d9870a03ce006837e8047008c10480f3046209ac64e81d901920e141cb83c30c220dcc2058389071e28dc4a0836b07ee008c1ab80b904d6327406483850a6614941a681fd03660efc28c85eb090909ae1cb85370a4a1a3c21342318172008c1ab834504610766064838509150326011864f0c960d5c1a6834503b2032423780b90ae60fdc0fe86ef046308ac2fa8c9c83b709ac0bc40c9819229820ecc0c907f607641cc8a0083b30fec0118357068a07640ed822b193a325420283cb06c2315451341d9992a0f2c326864f0ab2008c1fd81d9031600341b0872713e1032621b83d9072e032422982db0a7a08c420143d987b210da229c52d0a4a16c42634437873227fa216c52d0a4a131a201c27314d5072e4f680b1131903260648a6b0a7a19341ab8353069a29a42d68a670be20e644ff80b903d216d41fd89c90516285c131882f074224e40e581a90f350fee1cb85370a5a32540f783fa81930e6406443c18be2296a139c3c104e50766011864f06ae0d1411584230b0d032601180c901720764617427384e612dc35743d983ae008a1e0c64f0c9a192c1e084b70c0a225444c85410f550f0632586ab066a15043e886070f510cd6326864b1212181c44740c98c06008c1ab834514120f0450383d90456281400580c906690f76326890b096e226a1eccc950796193c2c38405072e0ee44fb43c18c9e0f043188a050b0e10141cb89f70787193c32583dd07710f062f880230c9e178c2a6829103360efc2c3840508460dd433243bf86ae0d14115800b032d0e6638e8022872f312c1b3871100460824327864b0ae60f2c34c43958be217821b3c00d09bd0cde32784170b0d0b6e01181d7072d095e0048380812f07541da83bc812b32ec349402d8ec6193c3268686805712dc0e94023805a193c32585330a4a0d5c1a9834d0ae60f2c04b8023076a00ac007819505b60f9c1fb825703fa31bc04a81b30b66120462e838106ce034c1dc8995015225e212bc02d05b611bc015800f032a08c61ab835303d20c640e54095812e008c325864f0ae60b6c1f383b50796025411883b9142508c61da83b9008226d204ac02b18ce00b2015c023012a193c3258573005a038429b852d0056188c0f783fb041b012c617402b8c96193c2b983e7012e008c1da83cb00560ee44ec402b805a11bc04b8023041e192c327857307ce00ac4fb81e9186605dc4e3402b8c96193c2b9809700460ed441a40238c9e192c2b9802d0c9a00ac0078853032a0b6c23783f7041a005c02b8825004608c453882570cd908361068097066e16b42d58166866f00b4015800f10a601dc12bc2db005a11bc015800f032a0d5c1a983a1039607a419b420d85b6)) (q (ReplayFast.packedGroup 6 0xff2156c38b06c1025e24f8096854b0af401042a388a20d8a144c1b50ab909960b8816f000e0992139c16b02da0bbc0934265836600c212ac16d02de25da091c32b0a1e048c0af423186ee17740c3422b8bd21f520e7c2cb0c85072e1f383c4838f0c4c2b8862c82cf068c2a641418b5a18ba086c59f0b0d041e2cf858a81df035406882c518b9005e00b883c8193005c0a040b9802e0b8a04bc01704c900ae00b810c8047005c29d402186b6005e00b80b9004203bc083864f0c96285c01185890412075416782d70c2613144de4023802e025c52085250a6603bc2d8847d0b5a299c0118a6314d2059c53085f10c9e19341a9834514ca00ac2a4854711f6066c1c2838f06e6195c49c8c7f01920a8a04bc021002e16b453385b114d2059c53085f1012e00ac2a38385083203ca0b3c64d0c9e15640cd80170b5a299c07785b114d2285c0ba89c90dde277c2838186820f072c077c5b5002f008400b80ef002e193c38e858881df0cdc2ce4057879610141e24017802e29ac01180b90042193c325834d068a27fc5318a6501de16ac2d98a6705ee285c30b82d90d52225425885770056115c53084190e59005e02b8a6b004602e41ab834d002e27fc531861714ce16bc50b82d903fe1bbc60d81ce802f298400b802b804600ac53140b98042012c61780b881df059c53240e182ca1e1206fc1070e85025e19b8020812310141ba40218042266a040c509064a1ac202cc74b0eee041443a402d84de19e2010c0b100423134535402b8b262992010c02100b211bc5188a530042193c3268557070a0a941e14021804200ac4ff802d08cd0086529802100460d5c1a9834d068a298c61e88388043008c29b852d07fe294c327864b06ae0d4c1a6834514c2298c41c83d300421814462859307720204532402b8056180c2968525098e0384011809101de298a048c09114c2294c0118097059e0b6419a8a1b0b5e16cc1444097812e183a048ca53005a0d5c1a9834d068a0f4c41c81d306ae0d4c1a6834505ba326c41940818c9e10142c34059817200b40118357069a309c101402d80460d5c1a9834d068a0164040800d017200b44e78a010dde07fa040c00d0c9e193404085590336060402c80b9131a30b439a8a088103016400680b9005a280202cc00d001607341ab83450102002c327858901be294c016822b0c9e193429b8525084e071c0488c5300b1071e327864b038e203206fc02d14a6193c32684050b1a18442ac819b01be275c02c818481bf102c06f422b8046193c5368a4518aa10142c68474838f0ee42b18808810308ac0408c9c82cb22440828756825f011c097413987a20ee208ec00f032d03be00b856300ad032610487ba8183001464c40758c0a1dca033c04b03b9015601f83e9078900b6327802d0b0e019c03a80550a7a101441a80390a6e14cc060836a80ef089c0924067805a0f0c02a80b9193a10141dc864f07a6255c03b896d0b120824033407787a60efc4ab402d805a02e41ab834d0046080a016c5370a4a109c03b807500aa0f0c016853d0c9e193432586410a66013461583b306da0dac22783cb0192071c4a0891f0772101c2048139023a22f445d86170c42018c03087470df61a3432e865f04de09b462d86970c72059407784730935047629e85370a660ecc48f836b07960ee42038409027200e432585f10a822a0411887b9023a309a118c6170b62328209cc64f0c9a192c3208017116e22d430b86210be217cc36286388193008c327864b0cca1c6452388b7114e185c1da878d194101de29e85370a6604e41d980550172032452483c30a4a08c42138a7f081601dc63f42318172281c325857507b2074c1cc8317150d04e6064807500aa1ae409c8a48838f164c20588a68273193c1dc84050816161c53f407580aa0f0c064802d0a7a008c32785370a6614b41fc83af00ea28e41e7889f0b260fec53f40758a6e14b401183f90a6614f41d780b900ea0f3c4f8864b04aa12c40e982cf096e184c0e340758046193c326864b06ae0d3444f88a3114216f42a08075105903260118a630b3a015405c864f069a0d142d585ad0b5e0bdc06485870b12101410483bd03aa12dc53540c98a5a1494263853d004614dc21384bb0192164c20584fd14d50326292853308fa1b342708a8280ef008c1ab834d041230e41014075872e1eba02ac02d00aa101403a8a5d0046295c327858714b2164c2a380170be218c452d85ad14bd01d602a84050172008c52b802d0c9e14b4292834d068a16c42d9858714be0bdc2638a590f2609ca02ac02d06ea28fa016c64f070a01dc16d802d0b12161c10484050d1e01d40408055147e27641c786d7126d0156033859c805b01dc05c8357068a015429b8525084e0324016822b0016008c16d853d0a5a04e43fb837c827300b410480b9060200b410480230c9e193446f859300ce280a064c07705b602e40118a4714ee2964502838f1282001440240c7801e0e0203bc0c714d6003464c8c1c80cf192c0ea83170779017614c85e480ab031c01182ad00aa0acc29f8017027213ec2a280c7070a14f4320835706a6017449289eb00ce07244a5823109aa01da033ca5f0012032435e837e80bb12c432586130b6214f460e864f06ae0d4c1a282f1054601743d18067039103261e58155038d01de24a85450726) (ReplayFast.packedGroup 6 0x1b404e403789a2147c267401988ee0dda00ac4e90c55004e0408013022a004c040810b0102004c0b5816d02221cc2009c16d00261d04040816b021d004e0408037009e005418d8012802b05ac0408037020a00543248645003215b43c2404f82e205ac0408037020a1bb411b8019002a15bc3bb804f0ada124407082ff091615841a8834b0c2601d40a2896b0dbe07bc0fc811f1416029433f82d7016e1d940c68a22802705ac0408037020a0bfc245816102da0d2c29780130a2e146c2498499092e1dec0a58775096e01ec2be80f50c0612142e7862a802705ac0408037020a122c00a856102da016415582b905621dac0a5876500f6040c07084910c2612140a286df0daa09b409a85010efe17a4009840d003104d60b8816b010200dc08286ed02c20aa421d863b0032175c00941038a6a0d2c29781510ba216c4315405982c200dc17f81350afa1b84334826f02e205ac04081050dda00542b0816d0206026428a804f00b215c407080750c4d04d60b8816b010200dc08286ed002a05b421a843b00b215bc00c41038cd2194c1378135013100de040816b02061dba00cc16b02da1d4c0828780802705ac0b6808100f614d41a885ff091600540b8816f0b3e15442a78037029e053400980190df1053e0b5816d0e7204143b0414d92922514318893e829702040a5888e81c302040b5816d01c1052e0b5816d0929050601f83c68267167c2c440df8b6617f2061c41f0791027611b8598812b18c42f3408182d605b40958080802b05ac0b6812b002a02061a1834b06a20d54419407580ea1824303878680eb01d43b7405b84120034042401580b6045400a405b802a05ac0b6805b02161cc202dc111002b05ac0b6849f0ede0c940b6849f0e8205ac3b7853906aa016c44685a50102059418384e30aea05bc38d8015111e126415c809d02e21bdc06f816100f6142431e86e90dd60aa42be842f045e21ec2c287f481030d2c297808080b705bc24f871b002a223c04e816d0e8205c437b816b0ede05841a5852f00b60594040c1410c59016e11b849905720c1c040814f029a0cec02d86fd0935020618384e3087608dc24c82b90ca614740a582d30d1a04cc0494015813a127c0b7871b02da1d040b886f702d61dbc06f853506a205841a5852f0872005415a82b10f5220ac243888d00f610ec28480950c5e17f40e781650bae21c42718497010102560b7871b02da1d040b5876f02c216e42e985d11106059426e84930129027624f816b0ede037c0b6834b0a5e1914493814102c9005624f84cd087208cc0b7871b02da1d040b886f702d61dbc06f853506a205841a58355067632040ab805b0dfa005465d866310e2030c3d48013062a220c25d86010a7a153c0d6888d02e610ec04e804d040d030e24f84cd087208cc0b886f701be121c061843b111913360b5876f02da0c96192807a887305b424f874102d61dbc1a5852f06060c1c415843902c9030e0b7871b02da1d040b886f702d61dbc29a81610676320437e8cbb002a21c40e784bb1106137424980c30ca6053407840158dfa016c24b8014897716e42e7816509c61892119c1710dee08cc11b87a9090e223225bc53502d60ad415887610eca174c0e740f58a6a0d440b586eb0dc218ec2eb85fd0b72173c07a431b82d605b418d807a88731744317440d82d605b4082807b02e21bb421d82ff0a6a0d440b081510bfe1f5424887850c2614f42dc8a890c4a1b7436f840d055218dc11a40f58c4a1e1200ac015087203d4099809c893f04240b5816d021f043c399449b8d1a04cc07844958eaa04143c14491820a138c3c2448b82d605b40b7870f020a1c2a243c53906aa154464240df82d605b403d852f0696180c316848501be05ac3b7816d02061d02242c16b02da182c30380e081bf05ac0b6860501be1dc2241c0ab15d111f611c820688eb142c23f40ff858a032c25480fe88e7086c0ca446f8482029a22ec4a908c9116622c845d0045115e1f383c688a7088c0ee4441878e10f41e442578742095a152c2ef008e09f412e872f02fe08e419681e5054910de22780d48423087c1088020873b0e741b64431839614341e3442d873e156a0a9c6170ad5048609b8153024219ca062c363018a05e2163c2c30576065a046c27d02fd022e04580010119052609384eb02910a361d1800906fd08162ac855b09560b1c2e585fd0b660a32100c20106920812213c2bb02fd08d611b843b0469100e24385210905100621a84d90d290ffe252849d07010ff627584ca83e707dc0f9802083e307c40fa802086f7011420c83c480570dec015836b09da0db21fdc00b0e55033606685d487b3107c1e243c3888e21521e0c1b3000e200c1dfc17f032e0cb415d8016876b13a4316439783be0e5a1d7c1dd03ca077c10c8020873306d4163817e872f07940da81d703260c9c0bf82bb00410e4e22081df03d232120e3c4f3038d0e3625584a706d90df60a0861286b7012c1ab82da805700ac288836d093a008a1abc36f078e0dac252850d09ca10fc011409786fe0e0c285809686a70f441b04095812a18921a6c2f302590d1627a8148866f13c40a441bd837a05fa19ac39106c10c8e007837e862f112c2d3422783660bc20ccc00b044e0662180c4ed00450bc6186817e85c7003c1c142db80960f12159c4010a56))))) (q (q (q (ReplayFast.packedGroup 6 0x712036c23500da08da22cc2cb00411116185802105d6080a221c3a906d90b3616684af18b9009e0138c5e887713b4222802280c311240304121895e0b342fe40e98a0603a40904237887608da052c555014a16ac2ff430986120ca401043af801e065408e817f00270cb400943a382f20d8c12f84ba873713141798612851f077c01082e9051d0e5e36183838c12074a1adc3e901c90d5e2218244828b05140ea4355895610fc011435183422a741c48a9e86970adc1b6404f841e013a192c325173108de11b809a81f30b1407c43438a1a0e0a19dc43d06030e941b540338746002401942c3868e0b0c25b42f996a20b6459e401380260cea11dc0130475084e009821285eb004c18042b7802613ea152c01309350a3e009849e84ab004c249421180260be20f9c01306ad025e009809683e3004c22c417180260a920b7c01303e105b600983ae82d7004c0f9413580260842015c0130055047e00983968227004c1ad40e58026047a00bc013002d02e600980b88047004c011402180260082070c39b07be0daa06dc3e706dd030e02280c280c3018423740d986d615bc2ad404d808a0442009c0db01b2013450a816d02e2004c15b8254809b0134124813481b701344cb80e10a2d036606d804c807b102c34e4013802614045164013945a004c01e8315009900f628380d901b6254401e84fc81b7142427e40d989fa142428389b307a21412009c50700260394009828f02d6146406c80e112a200f601e853681b305c40b682f512a9004e009804d8a0e26e2009c51902d6132c07089f5051e0f4400984b102d6132c28c80e1009a036a009c0e1132e0d440b6834b06aa0d0c0b78013015203640898974899705ac28c84cb01c227ea1ecc04507b1132e0b585270a5e141c4d584cb00f50a3e28c816b13de038428a416b82d601340e6851904ab0d2c1aa825503f905ae0e684fd01cb0a3c4af40db93de255424889f481b3265c0b5816f01b61da406c871681b7265c0b5816f01ca036c386428f82e205b4147453782e205b429b413582d605b40248135025114de28080648a6b16f43924533833e05e209ac4c5026914b61f3836a8a13011c2844513873e0db209ac13502d605b41a583430a260bdc0248126826b149c09a452587a6054a28dc1b50325059e2f8816689fb13f412a8519932e145e0588a148a27149c1a5852f06860bdc263801289fb144c1aa834b03fa05c40b682f580ca00ec293852f09fa132417a4515936202bc4c845138a020d541a581fd03fe0fdc51645098a4e05ac0b6852f0252049c17984c68a0b14140b6816f0a1114061e5816d02de1404284c0d1089e0d92282c50512de02bc4b94507815e265a282c0a90156262212ac2550a03265c054897a85eb14d4293816b069614e41a1801301920bd227ec5350a4e05ac1a585390a5e0d0c2da84c70026032417d44fb88b6117c01144f7847e072226fc00509bd13d6318857e89e706c413a817e89df144424044eb894e17f2274c4ab0fa903ee25480fa848b091405344e1862207f211dc32d0475136e196832703b9135663b82a089a708fc42b44d1834630b2267c1b502fd133600e836301d612ee22780d2896f033c06984f1028d03ee06580fa84270884109432196662dbc25c8b6284b7096c19044a180960b9410c81dc893f012c1d742d7972a2cdc25c8b88806f0b5c01b42fd9906132a16bc4cb09ce0b6a042c08505ae0222157c2fd055e177a062c19f018a007224dc32d047a0082210c4210b0d01be03780648933167c24bc57306261256277862a8927139424e850b004512461e883ba86570bdc195812886030db41b5849d0601122e5b880b1161d121e1f4836a890b083c0c44473850e05fa236c419056904960038124862b012418a42b580920ad204fc09f000a00ca235c13d024d114e162828a87270e4c2c442138426008221cc44b104110d6146814f074606dc28887950ab910c61048405020d10be62e8529028d0f061e08400884f167c2ab440186ea10040c242b187120ac2123c55d048e169220bc41f020d10362cf855a8803066c42543c18b22160217cc1e518ca0082163c4e90ae504d61a1852f06960be409a4265841e0a6a092c265024908e6143817f0ad618542ea85ab0aaa1a42092c227024a06cc0cb817f04720cb41638020877f108c1464357900606d41df433b858e005a02ec5f100b90c962288aee863719f43564315898a0f1a135c20f04d50c1e0eb858885ff0bac0ee42e3812230e216bc51302bd0b4e1eb805285730f5c37142b5898a0f22158c37500ae1b8a154c29506b109ce16b81d284df0e2c1ba423187160a8a018c231006109b60d081a9154108ee11d802084670cc40af423181f203ec2568032845711c417141cf827a03420d6c30d03fd0636145830f01a1059625c83ba812f105c1e480970789058616e8c2082af0e2c1b141518522061a0a7c00907460e020a6c46d0a5211aa0a5c2d903a50516104858e826b132c00940c980760322097c1690801047e1ab83c48127191c0494059887a0162027c237009d045615e842682230f9c218410f801611ca085c21d0b1d0416177812e8207010c22940f584ca0f02070c04704e5029625581ce813b1284115409984621532040c39106c501ee02583c680eb167c2ac4059887e0daa027c43b0132) (q (ReplayFast.packedGroup 6 0x183a146c28d169217fc583829d04561b6454a428d960e0a741158a9503de0a342028139158d18961e8862388a20d920b1c1630c3e2cda310c359168d187e599861d968e068430acc2d160d18461e886e282c717dc0b1460f8c262d2a0b1cb37168a18443078b3316a22ce45a181631696184c0c1c18303a1184e0c482090265060e0c181768c23003438383d1184e2b1a307cb5116722d24305c3cf0d120e0e1c1856a82c7083c20581628bff000437f45fb870a027a2fbc5b50a1114ce13185328a9f067c1d1422b833e061a015c02b06d503361438463019904762a7811d04120a440b18095080a08aa274c40d09d201d2017c287023200bc2c9406982a6185c1e58842806707041468069006517d61a38c608bb30a040de43ab880a17621d3c3ab074d17ce20581388b472ddc0588b128a5b12e459e449d95422adc0d08a9a8897112c2964411882212722cec52d0b4511a628f852108d115465f482dd1685151e2a88246894308fc367447b8942008223cc47b08f1091e1cf8246874f0e9c01140a7810e029c4248341107d14fe1f2853e86370c6c09b413f827e151c2ce81a9170517ae28485e9816602bc58e45098a122cf22f1cba90c2e2e922f0cc2d174d177e59480b1177d17760578b368bb71f0458a45d98eb61bd42a543eb81622d6a0c7c617031d0f861f583e10045174e0588bac8ba302bc5a445cf81562d022e6ca9501562a3a2e5c51115cd16fe054856c8b7b16d42bb45bb81622c522d3cb1901622e5a12bc257163115de2bb8b1c8b3b067c2a3454b8346152a2cdcb11015e2cd22cccb9701662ce22cacc8f0406090c2c5406d80da15a20d7c1af036200821c0c381178d11660548b30870302c459842c196a207c60578b30839701141f381cb08ae0dbc64181f108d1027604e82c105ea0e0210fc23f08b1005e10f801689e312e435441e383c60082067c0d3019e0ffc278457185de040a23ec3130ae211f2061c0c307b2107c081822302460186030808a88d700ec235437f8be2178a08dc00f06fe046c1c0459388c6034a2c6c5b50b0b2d6c2c1c0b11615150622083c707d6008a24ec41d00450a660d1805e81ff0a5414c40f981fe03e41408c5f06d9091e1238556891b0d3c1a38206863f068c1c884cc84af02bc59c4099871e068c04c4239836a047202cc2570742016411c837e80b301643c5430986820c22074c31f01d1108e0068ca880df0004037433986721272078c48d01e103ce21180f2893b139c24e443b894a10ea108c1df04210a6614c8b8484ab150412a4581815e2c7a23cc479004515fe20f82b48afb2c545c98477170d15e60598b0486530ca400b4577815e2cf22bac2430b4d15b60558b06827f151c55881a11539049e09f82df024d072e1f38c8b0a5904461f381cb022210fa04bc045001a025a2b1c3d310a110fe1b7836b087e0ada2a8c4a7088511360308245089a0daa2a7c00f032910de0e083ad01b10e8e14b818686770e7c2ab84a70a2503ae00e80eb074508ce1cf833a8113182c2c14087810e08cc044413180a60d9409884368a932cb4572845116410ce6290852906710d460d483508a8f2a645af81a316a509b61368b8a8a8b2c942a1c0b117710c961928ba48a83148c298847e8a7f0f7c01142a387120a8a0f8c04d008a07c420881ca8a770e2400c4539827a033a19dc38106fe0cec11c44ef870213bc1bf449389260f1229bc19b02fd13c62788464832f0bc41014013832e05fc0098194865f0c9c197812686130c2419881268a5f0a140104527815e2c62288c0ab015e2b92155c275002d01e6022807881e30aac07180f0893b143421e802285eb12ac2fe42398a220bd20a7c14f0f220554146849d09da144419d8022831f0f5c2b541678ece1e241cf811b8a22141a07dc3d7055900d60bf803501f60db2009c18f0025024e28180ad01622b9428b8b2302362c2c2978a93071e149c5908093164a059c1e583e707be2ca411c8b3101220ad211cc04906ea10141e484c1056e0db411c81531659059e28180b101262c94024852701ca2c82049c53d015a02c457285170a5e149c5908b2315260e3c04983cb06d60dbc22d83b3087e112c26585871655024e28180ad0162145c2978b2315260e3c0b38b310772101c2048c9900162c540d1809283930b240e44093877612cc00e80930a99059e058851702362c2c2978b2315260e3c12485ad165a16c459785f102ce2c5429b84cb16561a041fd453782fe066c2a645278a4e02c428b86e31645149e1e580b102362c2c28b8b230a6e149c592428f98ca07941474527822e0f6458a8b2b0fba149a29bc3d1079e2b140fc8b288a5f03042814527963207a40f38b29158a0ae42c98b210a4e15a208dc5030162093c58c8515162a046c3a48a928237011c08d452787960f4c0898b248a330f5c0284485841e075412884848a2f01c428145158342093612681868a1302c4583450786d60db421e82b68a0b031c191c385003900ae19180c7087a00aa281c0b10a0302cc583424d849a05e227ec3d706c906360c680d285170d241a7828a89f70bcc08144cb88160dd225dc6e516cd015e1ba805706c10d3602484c50699127e1c4849e895f2d841318be4893f0e44559449b81622c920a1c0a300c903460a180d0892704f40374237815a02c457242358592) (ReplayFast.packedGroup 6 0x131a33ac67515c91a1e0548b24823b2f545958abb023a3032340cb2b01622f0233fcb2301522bd217ac2f50ab5023e005808e8cf7024c5d94679812618a215ccbbd175a2efc15c8ad08cef2ef43718bac8ceb02a40588af08ba7174c590466b8cd62a6a339c66316c10d0e291815e80f319445b14037801a106403c8343006d198e2c28663161602bc59985b316da1cec104829b04b62d5204ac477012919b62948521098d14fe16d866f098214fa335cc2b1595198e3318b688cd31f3406e46638cc6160c5ad85b316161f5c5b6466780163262331cb630b06198a208c04508220f22331cb5b0b66198a332c27b18c1198e08b8b5916d22d545b682651615197e173825c8cbb2d8c5ad8b650cba2d521d5c38f07560dd232ec65d09be2a6a32ecb0b09a216cc5b646598796054a32bcae901522c2a329c04508220f841e246518c76160a326cb6703de2b2a31dc65104921934058863b152519462dd83dd0b06194432980b10c762c52329c2490c9a0802328c4e90255193e32785e90012000c0208b3c8c9f126c326c64d029e024a2cec2870b39193631785e90c9a193c004820e8c9f002442380028c9b002464d85028bcb02bc58a40a7870a029a04ac29d0129029e14e8c2d102a1792043c087014d15ce22884fc802b15cc0fb80148c9702cc5a24579816215e2324c04b0db10bd617a85588c8f0a74384462b89720b7435444f789ee05fa2cec4d301a914de12f853689a7134c0bf42a7850205fa0a4c3cf02a50416177804702e204140f28148822b045415345818b022cfa2a5c59f0ae607dc315454787a20592019c0090066000a135c17304d50dce08c83728a1714c42a3449787ce125a184c33f06110b0e16482c2862f0c5c2ce43438a160d0a017c02f08e506a60b981a8814b0b2c05243918a960e42322c0af1619152e05880ad15c50e4658880a915d5013e0d183910ffe1d6c027854a8b1b06a42c642838506009a321c04303b9190605980dc8c7f2b5c6158ab68c7b02a457846398b5e2fc2277c77915690f0620583c0835313bc0d486390c77067c1264639808230a410041a989de010461485b50b6206a231bc0ad151d18ce54780a9152518be0588b208c5b0104261815b0251094611b862883ab075412881888c532bc40548b1c8c2b1854577462781522b12310caf30c3f02a4590461d8ff204b230ac0a91631184e59280a915ed06a65568bc503522c72103c5a1040d13be04184ef01b916f638e810682cf00340b340938162024c593450981622cba283c0b1164d1176359853907ee1172257c5f9177912763bc8aac88fb0d2414584b685ff084c17f802088af0a7458e439b880a1ad2135c181033e127210fc40d043e109a041c26b01061f6a135c58301070e6c23e8083062a0fa415a83cb083230ac13582ad8ef22aba135c7c7055a08060588a92810711f42628507008a15fc2de84af04d6115c041820084d72f541358bd08a0f12bc2de847d056a0c5420e857f0736184c29f83a90a0e02b42844613890a2f52307c7dd17c512be2de847d056a0c541e584190afe0e6c02285ad095e0ab461486058fba2aea257c4af02f516f623e808302560e6a23ec503073716f42bf85b51782020c5cb805f033e137c5564083898a0c5415a8083073504ae0588b1881070bcc18e808300c604aa1a6c31500c60d321cdc315063a11f41cd45f7871e152a2a6c38b00ad142657e805f033e137c547404f809e006a282c3851061112602281cb8222072a043c449010d105620a84bf0cdd13be2da85e8880702bc54943ff815e2c8a1b4c0af1635076e20583bc8353067c6164163871e132a06ec4030a122d3c06e8b4502c62ccc5a18b070fae2d2c08dc74507f503765a780dd00b22ccc0b185af169a046c1b48a9515ce2d1c0d481da86d32d14007839f0f1210141ff883506d10ffe007839f07fe13ba08dc00f02ce046c54a8b47070a10d62f881a90a9903762018163168a03745a78b33168e2d042828b43071210d2282c00f168213a459c870707a2119c56344e9801e1b6a21ac019160d062e148870881bb058c5a285f701ba2d3c5a08b4316a210d45a483cf06760ab459c818b152910d65a1860516962c1c39081b7880a04320c5c1b7021d04761c5801881bb17dc0b18b45001e2d0406e86ff169103761ee8b390a122d445a785af160e10d454a860f052204740cd818b02662d2c04a847101ba141208ecb4f023a13a45a5460f801e1c9a0bcc2cf02f2097c12e46058fae2c1a2ffc49906dd179e00682328acb0a5411540c587160312216c3890995058e0b184038b6614220b1cb3702c62d3a1c1c2cf04b90dce1b68427081a116c3d942b387961cfa0b1cb3302c617dc30e8509168a2d4415985af169a2d0c2ff8b490c2e1de454a83ad0f221cfc22783cb0b8615942f785910aad0cee1c183ba8567053c54a819f0c290a362168c4506761eca02cc00900b1058e0b18b40841f0f44383416382c62d3a044c40b041e075404483bc82c72cdc0b185f7168a0acc1488b3316a218841158a95051a2d0c0c3819b08062d241e78361070a027c563813907760dcc2b586050bcd100e30981ef169617cc56342b38c3e058c5a28b33051a2d0c3078b49079e0ab454a8b43160e100c23b829d0e420a6c4278405041230e4159460f968617fe583829d0fae))) (q (q (ReplayFast.packedGroup 6 0x67c61684be81bf0ea41f383ad0e7e1e4409d845b08be110c223855b0aae070c06f43e7875205141f3877915710f9e3bc83ab951a2af4560852515690ea60a28c2b0ef22b041d480d701b90ea63a686b708d6320c34542a996322e7c1548b96874f2e942928ace874b1f742fc8bfa86b730b458c430184d605da17dc2d9009a19ea16cc5b304fa05fc0cd80cd074d0b060b28c0e82c32c941638b2a819b09f40b0404d862e0454221804d0199051e2d9808d174e066c61640cd828e0b0406685450d020b1e20586ba85831f240a3c437054e07e418b827d011a31840cd81f702d6051c173815082c305fc0cd8382822b0fc418040cd8b3e0434202813304121002052c11908e6029406640298bbe060408a802905f60a9c022835a822b16cc13e817f0302058408a82fa82c32064153827d02fe016463084d300c605bc09e836b1812154c0b08c0317da2f8401e8b4882c308a42c4405986ce059c1638059001a32642cc831700b2060432781c905820b640068c990126058216cc00d05b1016602c827d02fe066c2d983a5074f178458c43a584fa05fc0c084f7057a1382160c00d19320b0216cc433082611e42db42c782ce06041f3800d1932024c2c041619782058459e41b9828a06e45858b6507d6010c2d98c2916da134454d41b98372051401a8b670ce6084e11181328373108c0a2c035028a11245b3414596de06e4109867316c62d845858b5916ca051419080c107562a6a0a2c3bd077610141e5836b070a00645b685b3028a0b645ad4213801a326433441b9858e06e42c241fd884a161a0dcc03516ce059c3398163862e0fdc2d98373074a0eb41d481fd0046085c2128106806b06040dc821302c600d424b81130a8615041e583a701262f244288bca892f137c0c0856105f60d9c04985a70f922ab45de82990aa90576296817e805316cc13e802902fd00d60c0821302c60a9c24b811303ca17d40ef8021026a10740ae803500c1125e15381810ac2084c0b18045006a0d6c1c08561054e011401a835b0b4e052c5e181530fba0f2c1ec8bc086b709f4630835b09a5084e01781c70391058e24b82130302150c2a281810a86108c3e48093177a058c18c8aac82c7058c2aac3ab1781150e021817104fa30a40bf81e70a5b0b0c27b4213892e0cb42a282a703ca059c19687c90a5a02c4281821303ce2cac2088ac48a5b2c740578b3d0426079c5e0841115a100d60e083ad000a00d2196c1e504fa077c0b8817f03ce0b0c01082e504ba0cb432144978ac2125c2a183810b06158424b85430b4e0e042aa80b117862ee430b852d0d860a04568859382fe0b2429c4543830216cc13e82fb02fe04566158114892f125c1c085a70a86160e28184868a87125c1c082a70aaa150c058852d9786030430b86c315a204f4630825f01f214b42e4455582962c7224bc2a70ac216cc13e8819011a31840cd84d3027a155424b8b25185a2fca24bc583185a304424b8b4e8b072cb458384978972125a2aacb31185a3052296c44f039d0e0e0c3838303a5121e5cb8bc317722cf416e852d0d5106e6163848703722dac5b786730cb20f622a0c3190185121e16381b90a82121c5b78b6d16d62d945b18b610132185c361866a8a8306e42438b6d16c2029c58544878b6616120dcc42306ce003464c80dd0642309c32281b901ae2d5a0dcc3bb07a6035c564415182a20972014c115090e00a43684115837209f4250820304ba0cf408a43e780b20bea0e4c47307ce08fc0e442fb84fa05fc27b823f057a0b2419f83470406097429c82fa874f054c605885117f90d2e1f283df074e0d2a1c6c38d0c0112ae2698c60892f061c354838385220e0a034c19b02fe097c034421384261256023841b83ba077c1748020838f118c08c847304e20a1c2aa81c70ba9023e020808e87eb05cc31d43e7850e164a1f0c00b16a90a9e0df82a682d305a438f40a5895602921aac4770c8d0d262f885c5017e170a18bc3f508be0dba122c7b10a260a3409d8447056d036e04b80db07ce125c3d88317048a0d2424a42c78b0616bc5ad4075821a106c2cf8075081a12ac1aa83e1058e15022fac3df07ca110e15b8443004515d65b58b6f02a62d9a293c29104b9120e24180dc8a0b0f9c2ff40a788ee029c00c44e988ee1d42270c74d04b912fe2d98ba6895b097c653449388ee2a4a141c2831935112e28784c683fb13840fe83470cc90916621844b04890fde1fb85fe88a70e1432c836a81d70e2c0754435871e10d2201c1cf08a61aca141c46302321acc14181ce807f00fc24941ad83fe06b42fa428b869e0a2c63043b3895a0eca1b4c36916750fee02486d887bb1acc254853886af066c282411b88062a52087c6490c9d01e61e881308017002c2da811b06ce01e41ee84e9021d046e00585b5023505d61ff8b42823712fc0ba811b16b505d62c284bf07f6066c1ab81750a4d12fe00585b1097d149e0588b2c897f045c25f8bb309b72ee45e08bc50fae2c7225fc1170cce1902208c40b0d690d5e2d6800a868712fc20842458aea310a10dcaff03e302ac5a6410f972e19445ce408597ea19445e3400b8cce002c0f8804308ce19840878c2909b602120f8c667022e03742938667022e037406b81f0810b010c10d800b010a0d5c12283430e791a360058c9a80f301e45ad468b82b6) (ReplayFast.packedGroup 6 0x564235405580aa30c407380550232003464c80b3041e2b1a08cc05506ce003464c864a810f1054025837b06320034236841908ce021a02ac055012504560f281df0bb2008202ac07b00a903960598a9480ab16b43e3805501ca01bc15380b101f216c459782970746066c0bf82f104be094c167858f080a10941ba83850ab615742d081210bfa129c1018529039e13241be40f9841208a410b81850042066c17840e7805218ba072c57f0a0501be0998059854e08a40b5405582561f7440e402980aa1634014405580aa0d9c08a40558052016408a85b50c9e16c402a8bbd155a2f140d18457030d0166037802900aa16b42da80590b6203945d9406f81f201540c080290b6a01640a081190b620574073800d1932104c0b0831703f2008c3fd8421045208f4037416181e610cc07385b10b521084240415d976a2aa45db81a3185a2c6a0a0c0050c9e32641b4411981f2015401485b5172e2f045de82991559045602a80290b6a01645d940f980aa00a42da805902ce2eca073c45b073903960f3828d0f6208342b7824480df0574140852e80ab024c037839f054e00a42d680550a26116c2fe855d03360e8c284406f8f8e0166014858d00de00a42da805901ce15da02cc0590892015401485ad0b6a01bc5e18bc517720b1c5e08163177a0d5458e405980aa060401485b500de0dc408a807b00b2136c02180e507ca0f7c07c81df06960adc1b683b301a60a0400b84450c85016627d8058822b00a42da806f15a22efc5cb87dd1782196c5dc81118afe15da07cc521068501be01481a90492161403780290a06039e09e862d0072030401ac2b7006900e601c80d187e6050a037c249005206a42c2802900de01ec049406f8052140c068806f0162024c0b1816081a301042628315056a11041f2841d0886024a037c503005204ac0588b25165201bc5624059808607940ef82ff0bb2016203dc1e5054e077c09a802105d6190a037c76d187a074c1e9800109620b3c30e40598502057202ac5b1005100d60e780f90d6500a602a8029065a015401481e902e600d42ef405580b200a40dc805508c604641388c4909be01bc18040558052016402a80590052012c1b381b901a201ec614830081a3012c3bc809198522aca03dc059005215040dc81810ef2137c03d8abb15262b042d98095157d02162e88b2880df0f940258111075a17d4042848d18be034202ac3e900aa0504233806f007e10741fe407b80f602142fa843f05b50216290841d0a7d01ee2a0836700960444246807b07be17d42378521083a3174337850f0116063423e83c30d0a07142ad407b80f60b6c20e82fc80b3039c02c80910b5e05e413883cb02320e1408a808482f300a40dc80910b5e01640bc842302320e142658bb315661594591417995762cac0cf8c2d0b563032048c09101cf06e4014877901bf0c6455a409183720164048802906321a040218c2f01be02c45568bb30456039c1bc40df965a2a4c2998b1c8123024401481b900b2010c61780df0ef22a4c55987d7028b16cc55f4059812206e4180805902320e1423187910a2616bc2d581b9028a1e440bc8abf00322a4a0bcc779037105165598be70a9e2eca02cc059028a053c5ee8b25014e2fcc05885b3177105160dc84ef00b3024402c411582ca030406e4091863200a202cc1b900b21de455e875d1559016601481b900b2084c11181030e760b3c3bc80dd157213c455e40598ef22b02026c115088500a601480910ac201640268093012200a42b0805905f605140268bbd163a02bc59e80c1155a1d440738704828b0b64048c0910b4e05142248028828b02440a2817903f902160428bf5181e132c5f441fd895e14542834179812205e42f382b3029607f2159cbc117722f1c0448bb284d71f745e041fd8fba303a0bcc02902c7045418b84430b3e07f2048c5b30122058c0a28b9f174e06841ad4163812205142fc8c0102ee035c13580c1168d02460148449005202440bc8163173a0b1c5d141638b5e058a0bcc09102ce2e6a048c029028a05e404882730e7e03041e580dd0fba0b045f742738fba037e3bc8aba8123037c1c28091021905e60148179075a053c06f860e82f305140b387791565037e2d983728053037c0b980350051037e0bc8ba102f2037c139817901be05145cb8779154a05ec1d6826302322e9206fc0df02f216bc0a28ba9174a1de40a982b31549037e06f83a9028905e60a280df02f20ea626f830082f305e406f814509be1de4556833b82962b020bcc0df028a05e43bc84df157105e60bc85af0ef22af456082a982a60f2c1ec860482f30eb439f83cb0ad205e42c8819b0ab509ce154814481bf037c13981450bf22e7a139c14501be09cc2fc8c0102962ef2139c27301be051419d85f917f10cee2d7801102f206846008bfd0676149431f433b97ee035c14ac0c1168909ce06f8301028905e60c381d3052205e206fc273028a0a541d681190f22113c06f8ba1172e178c5d282630b910a5606f8273028a2e5c552822b052a2c62139c0df0676001464c80dd04e6035c5e3433b828a037c1f385ab04e20f2c19d8c07177e153c55c433b8ef22b0419d8ab4874f0eac55c40df828a16bc06f83a9074e1cfc1e58ba10bc615aa1d3c3eb17420e9c5d443eb8ef22a8a1d4cc2b0b5e037c0a28aa51632)) (q (ReplayFast.packedGroup 6 0x2b9203dc04100d2025c03880ab0fba2d2a034c04109be01ec0208089009e01a4022812a80d301a40f88231017504ae547854d15e9022603d8041009e19fc024804f0a9a18ca03dc07b09be010203dc041009e01ec57f8af30892013c5818afb02a61f741e583d915f901ee22c804100f602ec04484490b9d02ee0558a9480f70104024807b0396187a03dc041009201ec044c0a901762c8203dcaaf157a072c1548ab8808304742d7807b186201040278aff01522cb2020c12b009e01ec020808915860436006820e811311441b283d10c4d0106020804f0c4101ee020804f00f602245e78bdd17e22bdc228823106c62ad41c2838917d6070404f4089809e02245798b0315fe07e40a48afa819b09d40de408981122f5c60981f90c163012044c61f08a2022406681c10bf60d8a066c623079e033431183cf046207e455c40898c460f3c04482a3019b07e45f0408983f22fe203dc04f0c26013c020807b16062f6c609862515c101ee0a5804f008201ec57a8ac315e62bfc29283d115f602241dc81b715f901ee0a58041009e04340e0881705e201ec5eb8be515ba0f443d38c0b019a167c10240cd95ba0334602407b902e097c30f84510c460d8c03d85c70fba0f441c285ef15b2109c56d410d8082052c09d8bd717ca2b7455e83d10be60ee460584050fa60434602413b8276187c311823102a1057613a81bf02fd052e027804102ba2bd4561814b15e505760ae8bd717ca2b743088bfc82bb057456b862517a1057630f8623054605461e88ad28297184457c413b955e1894546406981562d0a020c041009e01a457a80710b9501a60548b2300e215b2020c11d0b5e01040fc804f02762c0c57f8afb15ca01a40278c2d028f16cc580413b83f202a45988c2b152602ee0548b2d165201a405d807b04be0e0a05dc44f01760c8c1b640418b5e010408ec04f0c29010608e8041009e2bdc05582948083010408e804f02762c0c0028c990283035c573413b800a32640f88005193210dc2d9814101562d444db89bb169e04ec5a3414195c2035c563413b8692186430d81d303a21824303820b07760ef41ca837f079a1024149411d823a04ae0278612823b047402781218b7e172a08ec04f023a2a3c2d98b0115ca13440538af8823b02a402082c7009e32643198b2b0b662cbc04c8b270b7a1014212807f06ea047464f838505be0b9c10f4041809e0104090812b0a222d12095c51116a22d342928b4882432b545708add15b218ac5634111894205fa020c04f0222045408e8121008204b2088c4d3061e0442090c25905be21040bf411d9906131a08ac46902760dba088c337068a0dba066c3d3072e0eea03dc6170b9101ce027823680b31e743d282da809f01cc027811500b209f40664073809e01ec02cc0290ba60164039804f04fa0454066c17f010f0b940cd815080e7013c03d805980b217aa037c54d168501660278319009e079c0278423009e07a40398059030201bc0bf84f70592034c227836306ca127c5f583cf17f101be037804e80b3013c0f281e9008e0164039828102fe021c16480d3089e0d8c27e849f17f1021e546854d15a501ee13e81e702e2079403c805580aa12da03cc281058605fa039c1e5054e0162037c281050a016609a8494809f013c043806e809f013c1b3804f09be01bc02c85b300e62acc5f38bdf09a22c8a039c073157e2adc29d8a9280e709f4039838b063e00645ff407384fa0c7c593405f957a2cb460884d117f90166037807304fa013c014808d0b66066c02f8059023a2f8a039c1471631016626f82a718c20c441ec841f00b2018c2ca406f80de013c1b3804f09be013c0398bb3155a01142a640738f8e013c02280b10a9a2a4a02cc059082d013e03c85af0b4e013c03981f9005201ec5dc8bad178e182c5df407b8b4e013c03c807303ea0a1c05981d3059e0be435980f908d611842254079824203340a0807b0a8a04ac03c81f5009e04440fc8bbe82231a240888486828304840a5812b809e0e02090c07b00f207e40908b9d174a05245d04121809e2ea2088c4b101f304f401d832b0d6d01ee03d8079022203e40fc802902e602dc5eb8a2b145e2f445e9861701ce2eb413e85b302fe2f640cd884d0b8a061c0e98597049503e6088807b00f200a40738bad04fa03e406b8b40822300a40278bda81f304f4153881718c101e603c80cd00e501e607c807304fa2b3c03c8b9c81f301cc043c0cd00f700a45cc407380f6013c039806f17722f1c5688bb307a201c40b28b3c80f701cc037804f00522e5c5dc8bc715a21f741e883bb178219dc1dc8397054e10145df80f9020d01ce03985170f8d01ce095806f0162126c562848501620f441a981d507720e141c58209080a024c5958a930382041c039819680df00a40738bac80ab10bc630404f8b6a013c02a806f176601ec0438b9680f70154027806f1766025c135406f805201545d6806f03ce2b440f48bbf07ae01ec33b406f80aa013c5cb87dd02222f02027c05500522eb4027842317722ecc03d81e9177a1f3c5df404f80aa2ee40148bad172e013c5d9800d1862083c568404f805201545d687dd178201bc5de83890caa10141a98ad10242013c55641218bb203e461c406f80aa00a45d687dd17820a9c0378bbf0fa61b9432d80f9155a101461c8ad08233) (ReplayFast.packedGroup 6 0x4f401d80e0827700a406440e184820192064c13d007616d42d78c9b01b6096435985390952119428f852b09ca13b4064806b00c9036e09e803b0d6e11ac28784c70a52139427381cf00ca007c0774087827a00ec2da82ef010e11ac28784c709ca073c35982c504f6078401083090e75031609e803b065e0a8415f82bb0a71026e0628c5c8023026c00885b913b62e5456683e1170e2a8421a8b8b01c22e3c2828b8d0c2e054c0bb80db02f6159c1ea81a5034e18d41348c5881c32e5431880db08922e3206dc5d70b72185c0a9817702f6159c30683cb0336097c1318591059e0dac1b78b7904ba12943ea8558813700442eb85b9012e038406d83e11542026c3a48b8a80232e541f0801116e611245c6815307962c5416d8155080a1c845c3401193ba276c00885d70eba074c0bb8b79059e0b7416a82d102f6074459b825f04ce08b41fd825d035615f40c541378b5a071a09ac03b027a09f40bf8539059205bc173832f04b904b65c483cf171904ae6188acc823b025c32741158a6217f4144411389e608ec0ca410d801e06d411c8803054a0bd2085cc6502d500ae0158357075d04260fa80f8820b015414f865e81d705fc0fb81ae818b0b14164817e8187077c0f284f308f502f6025800b043a077408f8393021502ee0f3800a80eb012c09980bb038601d205dc22103da078a041c017010502d64228b7c814f005c5ac409f849200b45d4409b851a091c2d2834f0a1617f2017c02f039102660428aec8113005c2c6408581522c5203dc5790b3501ce3288b8880df041c103858a80db025c3278aac805b00b4618802d00da01bc03984df00da01bc0168073001a01ec2fc87dd041e2fac1df8bee80f700b4036806f00e61f740bb8adb03420efc56b4073801a1de41b38a8d041e2ad2037c02d00da01cc037807b0fba2f5203dc06f029e0e92039c02d00da01bc139806c80df03cc03783bf074217e45e8406f80de00a4156406d805a0d9c00b802d0cae005c5b1802916ba30c40868aca80a30f5c0368518805b00b4028805b8352074c3bc855101822aca028c02d002e2d82027c31b08a900b6028804f005a0114614849c805b01cc02d804f00a200b40448aad030601ea016c1a9005a2eec3bc80d7052a2aaa016c0b7005a2b42039c04f0c51014600b8b5b009f016c02780451852014202fc29b152501462d982b10a9a0212027c073009e014405b81a90b662fd45278a510bf22fac5f9817703a6029c06b817b033a0b5405a82ae80a3013c0398af7192e18e2027c05b00e6013c2d785b300a230ac044805f010902260cf80ea810b2afc55b80a71525017e29e838903421d2402f88310289014605b802d0b6617e4042402d82ee04e41e8805100a612440e9877902f60674203809b0212135c181802d026d021656f8ad7014e2b12027c05b00e616bc0428089013217e43ee813903a22be4218804e81332b0c1ae814718562a3c0cf8157185a1522044c09901120f4402980bd02f502660628c2b0c65022664b8adc810b06a40428afb0c162c0a042c0850c16325c602408598121fb46094073802e2d8c02d80730b6a005c2d980851596005c5b68089002e198c54d826f013210142de8b648113005c3e2807a810b0d4c248838b0642030454d40738b5e005c02d8b63002e2d9c00b85b5079e15d202dc05b175a00a4314405b80b601cc5e685b317b22c8414e8359014e2f4203dc1870336062404f8209070a0b8a039c01716ba016e02d8073018206a401485af0436325c0a08b0280e700a4037c7790c65016e00b80290cad013e6058c9715f9005e039801680832ebc5d88099154d005e02786290b6a005a01bc1bb04860bd200bc5af008207a400b8041009e00dc02d806f03ce010202dc1e700b501be03780ab15fe2b0c581818f15f501be5638ae7169215cc5a6403780820214025804f002e01ec01b806f015604aa037c06f15290216027804103ce005c042807b8082079c03d4085810a02ac57b8ac30a8e2c0a042c085168a2b9c3f68b4c802f005c18c804080b7077c08281e50e760cc415581bd0041005e02081e70082016c027801715e602ac5a0807b85de041439d8209066206241558526802f01040f281df002e057401082e5026a019a00bc04102260f2c00b818109ee05fc15e8ca700f600dc5f48be102a62f9203dc0c300f616cc08e805f1802054c5fc40178082077c0f2827500420b9400b806680f72af455c81531581016e0278621008201ec02d81e70bce02ea02dc04103ce01ec020804f03020454044817f09ee066c226833f057a02ec653815f030a010c02d40bb97ba2f845f28ad30a4a2fa2043c2ef010d022613c82750082077c1d3802105ca02243ad82090c85021e023812c80f702ec0ae804100f605fc0dd81e5010e008203dc279009e010405d807b0302077c34182050f4a10e41b5407b81760574020807b02fe06ec0f2802105ca040a05dc041030204ec0f3817f09ee20a415e80bb060e097209dc04103ce01ec05d408981122b5a05dc0bb023a2fac56b8bfb08222fe208ec38f03461d6c38285f70ea20dd400e857b01c62caa05dcab5151a2aec2088ab880f7010403d810281132fac5fe8c010a4a2fe203dc27504f20b940ef80208083010408e406989aa0972020c5af008201a404b804f00f62bf42d98b0104ca)))) (q (q (ReplayFast.packedGroup 6 0xd9c57a81a91606025457240138026000400b8657008e2be457e8b0100b22bd4205872115c9016602c8af300462a3c0048467010d0166000814f011d011e57e8001002e195c02c8079000200f457380471852023e3bc8a8e810f083c56140798002005c32b8af507ea16cc57840598002005c32b81a9160501561eb84fd02f617042b540238ef20002009c001002e17e432b4001800208dc000862904b6008a000c05903ce0002001c067019d0006011800104220162000c0030002008c02c8007067a0cfc10c8013010e0152009c05902fa000c00080230432077419381928007000c02380590046004c03c81e5024a05f402a40598016008a01ac035036a0bd421c8115104100d601a839908720a22017c137005d008e58a805900462e240578b3701622de42d982ef1726040c3eb8b8e80c316d40a98b9480b32e1c00685e519462cda011c059011e2bb40308b79004608345c3408f80b20212030c5bb00b3002c02c800b018601841478678806b06c401a406180c2002a034c33d068e0c34034408b966e0226566801f15d9021e0f2841a80cf019c62e407f802e2e2203ec249005901ae5b08017170d019e62f84a3018d01962a0867280b3077c02581e9017a01640da8559023e0e640b64061818617aa02ec0171701010624c8685084e103416584ea807f2c9459585f3158900ee04486670b6a2de433380890b7500e623b805c806b0e642ac40238b6a2e542f28b37003e05c42d985af17262e4400880231701009e2d78b908047008c5c48035159a009c59b816503de04b201ac3d10a8e1e9c59b8571171d008e025854d18522a8200fc041004e00d419e801f0d6e0bb407c401f806a007c287846b059e14840118041067e009c01c85391856317201cc25f0072074c0bd80a68073002c0e9848a803f04f401d80390a52139427381cf00ca051c00f8c9a807300fc01a833d00720bb408c403f8046010401a833d068203840ff40398082009c26380f8806b008c013803504be031201acc2b00460104013813d0d660f7401a846118c20d3c1a381ff0b5a0bdc23580bb02b6194a01acc2b00460104013813d010e07ec01a806708b900d63598041004e04f401d8065014600d464d82b700d618b417b846a806b00ec09e80650d660f7423284e5025201ac64d4023827a00ec011812902b205bc14085928047008c287846b059e143426180170082009c0fa82f7011e0522011cc2b027a008c29484e501dd008e01a80a1007200fc263802307ba0a0405c811902dd00d601c803f185604f401d806503f2139c01a83f8807330ac09e803b0a5614c401c80a300ca10f4077807d08ca14e46318472807f04f401d8061098200fc1f18142807f00fc030c6d10082009c09e803b0252042403f82b4807f1b4425e8023007e045c00b83dd050e2e442628027096207e4368833900fa01ac23582cf0b76018203ec13d00760a040b781590612022a01ac03b027a034401a406196f61aa45bf40418082018409e803b185601f40648129016a19b422f80ee819301840208c9b00fa036c1708283027a00e4013815b056e079c20140b581920104013807d00c219c40148b89027a30c401d81290962131c286858f016a076c2d140c980c2326c03e81d701b50106020853904be009c0f380c582f61612020cc2b008102ee35b846b09ca1a2a020c04100fb0c74179846b00fa119a020c1eb03c2018409e8041089e1acc07782c50cda008417486b68083010461881e70176078411a802700c204f4064866d01de13942638523018a16141b1817706a22e2c3bc8ab68193010409e803b025204041e58364808330c40f380bb03c208d4030813d007603241e580650146010407480c5859a19b41d8855c808300ec09e80c9079601940138c3103ce02ec0f08235059a0314030813f019603dc336813f08ea17b402081870afa1e8207bc13d007603a607f8128819330c40f380bb03c208d40f582cd004e031409e803b01921adc09482e902b6008416280f70d6603a401184ed0203019407fc06b08cd03a60ad847f0076028c0328685088e157c09f85ed019601040c38b80819705dc58440c980c204f4064866d01dd03260f581ef076a079c05d81e1046a0b3401380c500c204f408080b7019612a42728255098e148c287850d07f20ec423581d70b1e20842af813f0f321cdc3df879f0f7a1d7c18184e301d1010607f8b7500822eaa033c52909da03ba030c34d0da204f401d84df007e032419c806708d6075c030406780fa048c03340c9825201fc3374087851606b2013c02705de021c235806700fa1b42013c027019203861f7803f0da10326346814102762e22013c68d004e051419e834704f60b7c03440278192009c01d813d025212f42da815108d60b9c01d813d0252049c13b802101c2028419c83290115009e368813d0076009c3598539095216bc232806b07da0192013c027039e1a3413f827b04be050409a824903fe052c070823f048612f428784650876129c0aa40278d1a04d413d827704be1b440a08249004e07fc11f824309be0b340aac55f02f619720a8c6b30a7212a42d7846482971b4401d813d025201fc1e4414582821a3409a802917120fa40a24141876e16d464d80db059e1a340a080870293074c5b94147827a03ba0a2c0e103fd05061db813a81c3) (q (ReplayFast.packedGroup 6 0x840088001001a005c0118b5c801b004400680190036092400e80430db10086124801d8b6600c200dc11b000216cc39d8abf0412017a00cc00d0022006c55684df0c520064000810f008e00740d48bc117722f1c205813915a200f400f8b3c803b000400b8663152e043c023401b8022003401580190402006c3278047016200fa00dc04b1851006600c801d0042006c00080ad02f61d740588261002e194402380b3158a0f441a9805306ca0e1c0274021803a00641db801b000206a400b80ad18562a3c04a8ac0803b006400d801d004200ae05680b115ca007c2804021823a011c03c849b009602c402b8385164e05dc0cd80750ab6164456280211651007600c801d156a000400d80970096011c03c8057070a2adc546824d0336156c2068591157200861eb8568803b0064072801f0c6d006e00080170a822d8c000801702060c2c211804704462a6c6158acb07a21b8c5b2806f0266101425d40198002005c5ad81030616088c00080170bf200645568bbd185604cc568806f07362efa00cc00100da011c0d48aad17722f1c02582b1177a01d45df801915a20f5c0a984fd02f615ac1b085e9017e123c182804f05a5006658e80af167a007c31e400d8022008c00c80470002005c0068c311596006c1078b62803700641b380468033000400b8371071600640328b6306c20f441e7864c803309bc202838b0002055c1b083cb05b61364214819f06ee007400d8759030e122427f80e3045e26640b4812f07a20ccc34380f08023169c2d78b1900420d740088b590032005c5b98047014202dc00785b309e62e94192814d00562e7c019810d04722a940338279013a03b438a8723062614d2015c01116b2005c5b985b3174e2e94010835d0032028405b83250e9e020412f83db1549006658c802100562e7c1c485b300322e9a015c01116b2005c5b981b5011a1852010c5a7004200ac5cf402180222d6400b8b730b662e9c5cc81f3036a008406c800f16320e1400c8046805700445ac801716e616cc5d38b990b5e2e940438aa50056011c2748b18806b0414075402784fa007c08880691081008600581b505e213cc2d985af006a00dc1014011802205cc005800909be1de4552401182e6002c58c8011163202a4058809f172d004605480a28013176c008800906ce2e22008c5b300122e240088b8104920112008c027001200445c440098012011c1db81730b6a01c405c4009962a00245c683b700a22e3c2da85b3172605dc00c819b070a1034010826c80a30dc41bc85b30af900260048051170100260048055008e05cc5bc836700e5002602d8b8900aa011c0048b8b00c22e3c2b1812a80c30154023800917161d2455083a101e5002600480550466011a004c055008e16bc5c880090f620f2c030400980aa011c00487ac80b716bc02d8b9080ab01545c883710bb616cc2da857d172a114c1bb405b8bb600460b98b1500b616cc2da80111725016e64b8aed003e177202ac5af0bb5014658a8051015e02a404540518bb601540134045808e01142a68030808f0144035805116c2016c023406b80162e1a02cc4f302dd00d60fc85af09e616cc01a80b502dd01461ff8b43002e199c5c3404797361f1c5d98001030201ac023817480630144041803115422ab45598ab50016016455b81b5011a18ca02ccabf00ee016455d4077957e06642d78291157a124c384403180622de45e28bb31772002c0d9807701ea2f045de866708162cf434e8bc70caa2eb40bf825f01760f2c1b7844f0b5a1d3c5e140bb80162ee403b87a717810016002800a806316d4010c0c1000202e40028b7301562cda002c0cd000a06cc05382270062008408981908173000400580dd16e602ae06b8b9480a300b40288aa5010f030412b40518106010c0288c291559014602880df06322abc01480871576040c17785cc810f2acc55f805988161c84549405180a20c64559405181be005c0288a9b0ce630ac02c8acb0c222d9202cc10304460c2c04340518b6a005c02880ab0152037417781030172016455d8c2b15b502e62f98b2a80a30c645608a8f012a2a3409c85f30c22101455d8051156e088c0838ab8812b007c06e84b90d1207bc55c4083810601146148abe8107020c02284df0d3e2a82048c0f50015020e04180450121020e0168045010630a45524083810601142a08c2915822aec04a8a928027150400940b5853e0662053c00b04fa0f6a001c00f001613cc2d7827d00050296014800108c602942ce409f84ae2e645ce8aef003e2b3c1e8809f16e6002c13e83db099e2a9419a8b9e813f2e645ce8257002e2d640d4809f15de029c00f8acf07a227f44fc813907760d941b084f9096610ac24786970d4a02d45cd838b01822a9205ac13907a20d8421583bb09f20dc420740a7803e2b3c1e885f302720d845cd840503b1028e577802916e502865cd8aef16e616bc13e84f3001e0f6c001404f89ba013a047c71d0a35008610a82250041021e09982070b1101e628a800080b3000421685af0e76082464b83c117f9004e106867f00b2000400b8663002601e42d580ad192e2f0a03cc0590002020c00980ad00f22f045e38095163901e60568bc480b3000400b86630242011e39d820903120a44256817a8027004c2d9867480272c0400080170cae2bf40098af70002) (ReplayFast.packedGroup 4 0x2c13e8005001600540bf40198cce0482002c0050cce17aa002c667000a0484006800b18ca09f414f801b00b212aa00ac00102fa1382001c0150026000c33381210cce00642f5801b82160cf463280a704fa07e401a4019801a000400c84f3014e09f4255816f053e138200cc019008e01c42f54019803217ac049801f057100660f9800f008e024400c8b2915262c7407d8503003e2b1200cc0af01622cf45568bbf003e03ec5684003802a004c31085d30b66029c13e8bd9155e133c5908bd109d2000c0234015802a017400940158026005400b8b95002e1f0a00ac013003a01fc00b8099002e176c0008015002e006413e80b7002e022448e844f01a6005c0bf819b004a04c4550835f0999005605b80170036022402484fd06ca2e341e583c7078a12f420285db0c06005c13e85af0b6605fc5c880151726066c2c8884d1716152c27a8b8e803b007400b8aed002e021200ec01713ba276c05b801b01120f44248835306ca0ee425984b5091e10ac28e867d003a03f4029401d83a6000200dc001002e006606b8b3680270f84008c00100fa1612006c1cd000300340098011000200640148bad0022000400680e7003308dc31480138022108c023801100420064000801700260bbc08187790cc5004e01180010052004c00b84828033))) (q (q (ReplayFast.packedGroup 3 0x5c2ed8005001a005c5c9802f17220dc4124827d02fe066c0078b8b10620e3c018400f84fa001400b803b089201fc18b802f06e22064026857d0a42026c069837900822e3a006c001002e001403d8b370b6a02aa003c00d04fa05fc0028449004d001600285af04a20014005827108c60a1c052806301a900160038001000a1c9a003c01b0162000400d80070016006400a800f008e3194002808f071a2ef43a884e908e217b45e2401b8032005458e8001001600140478092800f00040058019002a001c002808f0036024c548401b8002002c00c8015001e001c002808f008e2ab455b8abd00722afc2d8833a802b) (ReplayFast.packedGroup 2 0xc0028007008e005c5c8800d06d60dbc3d88385089e005c0028b9317161d3c29b8830801b000c00380470796001400b807f001a0eec2da807105ad00360388017000a01ea003c0030026005c0028099002e001405b802f17220034044800f171a00542da8007172a149403f4015802e00142ed400f800a)) (q (ReplayFast.packedGroup 1 0x1c0018013002e001458a4007800e16cc0018013002e00143e04007801a001c008400d87c2001e003804706ce000c00b8005001a16bc0178390801b) (ReplayFast.packedGroup 0 0x14001824f00010016002802d0001001600280090005001600581730007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24713 : (runProg 6 (evenMask 217) (s24713,get4 s24713 0) p24713).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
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
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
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
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  intro h9 h41 h50 h51 h53 h66 h71 h75 h86 h105 h121 h127
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u7 := (R u71 Z300 71)
  have u73 := (R u9 Z406 9)
  have u22 := (R u86 Z1095 86)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u115 := (R u121 (R u113 Z2512 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u97 := (R u121 (R u113 Z2518 113) 121)
  have u81 := (R u121 (R u113 Z2519 113) 121)
  have u57 := (R u121 Z2893 121)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u172 := (R Z3725 u194 194)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s24713 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z5550 u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1144 86),Z6472,(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨Z1975,(R (R Z7822 u41 41) u105 105),Z1975,Z1975⟩,Z3104⟩,⟨⟨(R u71 Z345 71),(R Z5731 u127 127),(R u71 Z345 71),(R u71 Z345 71)⟩,⟨Z1347,Z6696,Z1347,Z1347⟩,(R (R Z2238 u75 75) u105 105),Z3467⟩,⟨⟨Z618,(R Z5862 u127 127),Z618,Z618⟩,⟨(R u32 Z1523 32),(R (R Z7276 u41 41) u105 105),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u48 Z2407 48),(R Z4882 u127 127)⟩,⟨⟨Z936,Z6216,Z936,Z936⟩,⟨(R (R Z1815 u97 97) u115 115),(R (R Z7590 u41 41) u105 105),(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,(R (R (R Z2810 u51 51) u53 53) u183 183),Z5303⟩⟩,⟨⟨⟨Z173,(R Z5583 u127 127),Z173,Z173⟩,⟨Z1189,Z6528,Z1189,Z1189⟩,Z2020,Z3175⟩,⟨⟨(R u71 Z382 71),Z5758,(R u71 Z382 71),(R u71 Z382 71)⟩,⟨(R Z1407 u75 75),(R (R Z6811 u41 41) u105 105),(R Z1407 u75 75),(R Z1407 u75 75)⟩,(R u112 Z2274 112),Z3658⟩,⟨⟨Z659,Z5942,Z659,Z659⟩,⟨(R u32 Z1580 32),(R (R (R Z7355 u41 41) u75 75) u105 105),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u112 Z2473 112),(R Z5035 u127 127)⟩,⟨⟨Z993,(R Z6276 u75 75),Z993,Z993⟩,⟨Z1848,(R (R Z7668 u41 41) u105 105),Z1848,Z1848⟩,Z2873,Z5357⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5652 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u96 (R u86 Z1241 86) 96),(R (R Z6576 u41 41) u105 105),(R u96 (R u86 Z1241 86) 96),(R u96 (R u86 Z1241 86) 96)⟩,(R u112 Z2064 112),Z3264⟩,⟨⟨Z471,(R Z5801 u127 127),Z471,Z471⟩,⟨(R u96 Z1446 96),(R (R Z6868 u41 41) u105 105),(R u96 Z1446 96),(R u96 Z1446 96)⟩,Z2336,Z3828⟩,⟨⟨Z706,Z6016,Z706,Z706⟩,⟨(R u96 Z1645 96),(R (R Z7446 u41 41) u105 105),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2646,Z5143⟩,⟨⟨Z1031,Z6336,Z1031,Z1031⟩,⟨Z1901,(R (R Z7714 u41 41) u105 105),Z1901,Z1901⟩,Z2965,(R Z5389 u127 127)⟩⟩,⟨⟨⟨(R u86 Z289 86),(R Z5697 u127 127),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1312,(R (R Z6632 u41 41) u105 105),Z1312,Z1312⟩,Z2181,Z3394⟩,⟨⟨Z519,Z5833,Z519,Z519⟩,⟨Z1500,(R (R Z7021 u41 41) u105 105),Z1500,Z1500⟩,(R u48 Z2363 48),Z3879⟩,⟨⟨Z777,(R (R Z6076 u41 41) u105 105),Z777,Z777⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R Z7532 u41 41) u105 105),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,Z2734,Z5203⟩,⟨⟨(R u86 Z1124 86),Z6428,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1953,(R (R Z7777 u41 41) u105 105),Z1953,Z1953⟩,(R (R (R Z3020 u51 51) u57 57) u187 187),Z5514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z5562,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1148,Z6488,Z1148,Z1148⟩,⟨Z1988,(R (R Z7826 u41 41) u105 105),Z1988,Z1988⟩,Z3115⟩,⟨⟨(R u71 Z349 71),Z5741,(R u71 Z349 71),(R u71 Z349 71)⟩,⟨Z1354,Z6710,Z1354,Z1354⟩,(R u48 Z2243 48),Z3564⟩,⟨⟨(R u9 Z624 9),Z5866,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1546 96),(R Z7310 u75 75),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u48 Z2411 48),(R Z4903 u127 127)⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R Z6234 u75 75),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1821,(R (R Z7605 u41 41) u105 105),Z1821,Z1821⟩,(R (R (R Z2835 u115 115) u117 117) u127 127),(R Z5309 u127 127)⟩⟩,⟨⟨⟨Z177,(R Z5597 u127 127),Z177,Z177⟩,⟨(R u71 Z1194 71),Z6540,(R u71 Z1194 71),(R u71 Z1194 71)⟩,(R u48 Z2032 48),Z3184⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z5765,(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨(R u32 Z1414 32),Z6830,(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u112 Z2281 112),Z3708⟩,⟨⟨(R Z666 u73 73),Z5956,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1600 96),(R (R (R Z7378 u41 41) u75 75) u105 105),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u112 Z2477 112),Z5047⟩,⟨⟨Z1005,(R Z6292 u75 75),Z1005,Z1005⟩,⟨Z1858,(R (R Z7672 u41 41) u105 105),Z1858,Z1858⟩,Z2892,Z5368⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5668,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1254,Z6592,Z1254,Z1254⟩,(R u112 Z2071 112),(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z498,(R Z5815 u127 127),Z498,Z498⟩,⟨(R u96 Z1456 96),Z6947,(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R Z2343 u105 105),Z3858⟩,⟨⟨Z723,Z6026,Z723,Z723⟩,⟨(R u96 Z1649 96),(R (R Z7469 u41 41) u105 105),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R (R (R Z2650 u50 50) u51 51) u180 180),(R Z5156 u127 127)⟩,⟨⟨Z1040,(R (R Z6376 u41 41) u105 105),Z1040,Z1040⟩,⟨(R (R Z1923 u97 97) u117 117),Z7722,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,(R (R (R Z2971 u50 50) u57 57) u186 186),Z5404⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5702,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1325,(R (R Z6648 u41 41) u105 105),Z1325,Z1325⟩,(R Z2185 u105 105),Z3401⟩,⟨⟨Z531,(R Z5842 u127 127),Z531,Z531⟩,⟨Z1506,(R (R Z7208 u41 41) u105 105),Z1506,Z1506⟩,(R u112 Z2377 112),Z3885⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6092,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1759 u97 97) u114 114),(R (R Z7548 u41 41) u105 105),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,(R (R (R (R Z2757 u22 22) u50 50) u53 53) u182 182),Z5249⟩,⟨⟨(R u86 Z1128 86),Z6444,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1957,(R (R Z7781 u41 41) u105 105),Z1957,Z1957⟩,Z3035,Z5522⟩⟩⟩,⟨⟨⟨⟨Z141,Z5569,Z141,Z141⟩,⟨(R u71 Z1177 71),Z6500,(R u71 Z1177 71),(R u71 Z1177 71)⟩,⟨(R u71 Z2007 71),(R (R Z7830 u41 41) u105 105),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z3150 121)⟩,⟨⟨Z353,Z5745,Z353,Z353⟩,⟨Z1360,(R Z6768 u75 75),Z1360,Z1360⟩,(R u48 Z2254 48),Z3616⟩,⟨⟨(R u9 Z631 9),(R Z5870 u127 127),(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 (R u86 Z1559 86) 96),(R Z7321 u75 75),(R u96 (R u86 Z1559 86) 96),(R u96 (R u86 Z1559 86) 96)⟩,(R u112 Z2432 112),Z4969⟩,⟨⟨(R Z983 u81 81),(R Z6254 u75 75),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1834,(R (R Z7615 u41 41) u105 105),Z1834,Z1834⟩,Z2840,Z5332⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z5616 u127 127),(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u32 Z1210 32),(R (R Z6544 u41 41) u105 105),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u48 Z2041 48),Z3222⟩,⟨⟨(R u9 (R u1 Z420 1) 9),Z5776,(R u9 (R u1 Z420 1) 9),(R u9 (R u1 Z420 1) 9)⟩,⟨(R u32 Z1425 32),Z6842,(R u32 Z1425 32),(R u32 Z1425 32)⟩,Z2295,Z3758⟩,⟨⟨Z671,Z5988,Z671,Z671⟩,⟨(R u96 Z1606 96),(R (R (R Z7382 u41 41) u75 75) u105 105),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u112 Z2481 112),Z5062⟩,⟨⟨Z1017,Z6310,Z1017,Z1017⟩,⟨Z1866,Z7695,Z1866,Z1866⟩,(R u121 (R u113 Z2930 113) 121),Z5374⟩⟩,⟨⟨⟨(R (R (R (R Z270 u2 2) u5 5) u22 22) u134 134),(R Z5679 u127 127),(R (R (R (R Z270 u2 2) u5 5) u22 22) u134 134),(R (R (R (R Z270 u2 2) u5 5) u22 22) u134 134)⟩,⟨(R u9 Z1266 9),(R (R Z6603 u41 41) u105 105),(R u9 Z1266 9),(R u9 Z1266 9)⟩,Z2156,Z3331⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z5825,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨Z1475,(R (R Z6985 u41 41) u105 105),Z1475,Z1475⟩,(R Z2347 u105 105),Z3862⟩,⟨⟨Z743,Z6042,Z743,Z743⟩,⟨(R u96 Z1653 96),(R (R Z7473 u41 41) u105 105),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2672,(R Z5182 u127 127)⟩,⟨⟨(R (R (R (R (R Z1065 u5 5) u17 17) u22 22) u53 53) u149 149),Z6404,(R (R (R (R (R Z1065 u5 5) u17 17) u22 22) u53 53) u149 149),(R (R (R (R (R Z1065 u5 5) u17 17) u22 22) u53 53) u149 149)⟩,⟨Z1931,(R (R Z7748 u41 41) u105 105),Z1931,Z1931⟩,Z2985,Z5410⟩⟩,⟨⟨⟨(R u71 Z334 71),Z5712,(R u71 Z334 71),(R u71 Z334 71)⟩,⟨Z1330,Z6664,Z1330,Z1330⟩,Z2189,Z3437⟩,⟨⟨Z588,(R Z5852 u127 127),Z588,Z588⟩,⟨Z1511,(R (R Z7241 u41 41) u105 105),Z1511,Z1511⟩,(R u112 Z2387 112),Z4818⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6172 u75 75),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1765,Z7567,Z1765,Z1765⟩,(R u86 Z2780 86),Z5266⟩,⟨⟨(R u86 Z1133 86),Z6456,(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨Z1962,(R (R Z7800 u41 41) u105 105),Z1962,Z1962⟩,Z3054,Z5529⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z5576 u127 127),Z161,Z161⟩,⟨Z1185,Z6512,Z1185,Z1185⟩,(R u71 Z2016 71),Z3164⟩,⟨⟨(R Z377 u7 7),Z5750,(R Z377 u7 7),(R Z377 u7 7)⟩,⟨Z1376,Z6796,Z1376,Z1376⟩,(R u48 Z2261 48),Z3620⟩,⟨⟨Z648,Z5922,Z648,Z648⟩,⟨(R u32 Z1575 32),(R (R (R Z7336 u41 41) u75 75) u105 105),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u48 Z2458 48),(R Z5001 u127 127)⟩,⟨⟨(R (R Z988 u81 81) u115 115),(R (R (R Z6267 u41 41) u75 75) u105 105),(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨Z1844,(R (R Z7645 u41 41) u105 105),Z1844,Z1844⟩,Z2864,Z5343⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5637 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u96 (R u86 Z1229 86) 96),Z6560,(R u96 (R u86 Z1229 86) 96),(R u96 (R u86 Z1229 86) 96)⟩,(R u48 Z2048 48),Z3232⟩,⟨⟨(R u9 Z460 9),(R Z5785 u127 127),(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R u32 Z1432 32),(R (R Z6864 u41 41) u105 105),(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2315,Z3762⟩,⟨⟨Z695,(R (R Z6004 u41 41) u105 105),Z695,Z695⟩,⟨(R u32 Z1636 32),(R (R Z7427 u41 41) u105 105),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u112 Z2485 112),Z5083⟩,⟨⟨Z1027,(R (R Z6322 u41 41) u105 105),Z1027,Z1027⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R Z7705 u41 41) u105 105),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,Z2946,Z5380⟩⟩,⟨⟨⟨Z282,(R Z5686 u127 127),Z282,Z282⟩,⟨(R u121 Z1287 121),Z6616,(R u121 Z1287 121),(R u121 Z1287 121)⟩,Z2176,Z3339⟩,⟨⟨(R u9 Z513 9),Z5829,(R u9 Z513 9),(R u9 Z513 9)⟩,⟨Z1484,(R (R Z7017 u41 41) u105 105),Z1484,Z1484⟩,(R u48 Z2359 48),Z3875⟩,⟨⟨(R u71 Z764 71),Z6060,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨(R u96 Z1657 96),(R (R Z7505 u41 41) u105 105),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R (R Z2676 u114 114) u115 115),(R Z5186 u127 127)⟩,⟨⟨(R u86 Z1071 86),Z6420,(R u86 Z1071 86),(R u86 Z1071 86)⟩,⟨Z1946,(R (R Z7752 u41 41) u105 105),Z1946,Z1946⟩,Z3005,Z5415⟩⟩,⟨⟨⟨(R u71 Z341 71),Z5726,(R u71 Z341 71),(R u71 Z341 71)⟩,⟨Z1338,Z6680,Z1338,Z1338⟩,Z2223,Z3455⟩,⟨⟨(R Z612 u75 75),(R Z5856 u127 127),(R Z612 u75 75),(R Z612 u75 75)⟩,⟨Z1515,(R (R Z7272 u41 41) u105 105),Z1515,Z1515⟩,(R u48 Z2403 48),Z4863⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z6204,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R Z7581 u41 41) u105 105),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,Z2796,(R Z5284 u127 127)⟩,⟨⟨(R u86 Z1140 86),(R (R Z6465 u41 41) u105 105),(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z1971,(R (R Z7818 u41 41) u105 105),Z1971,Z1971⟩,Z3077,(R Z5541 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),(R Z5558 u127 127),(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97)⟩,⟨(R u86 Z1145 86),Z6476,(R u86 Z1145 86),(R u86 Z1145 86)⟩,⟨Z1976,(R (R Z7823 u41 41) u105 105),Z1976,Z1976⟩,Z3105⟩,⟨⟨(R u71 Z346 71),Z5733,(R u71 Z346 71),(R u71 Z346 71)⟩,⟨Z1349,Z6700,Z1349,Z1349⟩,(R (R Z2239 u75 75) u105 105),Z3510⟩,⟨⟨(R u9 Z619 9),Z5863,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u32 Z1531 32),(R (R Z7277 u41 41) u105 105),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u48 Z2408 48),(R Z4888 u127 127)⟩,⟨⟨Z941,Z6220,Z941,Z941⟩,⟨(R (R Z1817 u97 97) u115 115),Z7591,(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,(R (R (R Z2813 u51 51) u53 53) u183 183),Z5304⟩⟩,⟨⟨⟨Z174,Z5584,Z174,Z174⟩,⟨(R u71 Z1190 71),Z6530,(R u71 Z1190 71),(R u71 Z1190 71)⟩,(R u71 Z2022 71),Z3180⟩,⟨⟨(R u71 Z383 71),Z5759,(R u71 Z383 71),(R u71 Z383 71)⟩,⟨Z1408,Z6821,Z1408,Z1408⟩,(R u112 Z2275 112),Z3660⟩,⟨⟨Z660,Z5946,Z660,Z660⟩,⟨(R u32 Z1581 32),(R (R (R Z7363 u41 41) u75 75) u105 105),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u112 Z2474 112),Z5039⟩,⟨⟨Z999,(R Z6280 u75 75),Z999,Z999⟩,⟨Z1854,(R (R Z7669 u41 41) u105 105),Z1854,Z1854⟩,Z2888,Z5359⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5658,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u96 (R u86 Z1242 86) 96),Z6580,(R u96 (R u86 Z1242 86) 96),(R u96 (R u86 Z1242 86) 96)⟩,(R u112 Z2065 112),(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z472,(R Z5810 u127 127),Z472,Z472⟩,⟨(R u96 Z1450 96),(R (R Z6910 u41 41) u105 105),(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2337,Z3829⟩,⟨⟨Z719,Z6020,Z719,Z719⟩,⟨(R u96 Z1646 96),(R (R Z7454 u41 41) u105 105),(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2647,Z5146⟩,⟨⟨Z1035,Z6340,Z1035,Z1035⟩,⟨Z1906,(R (R Z7715 u41 41) u105 105),Z1906,Z1906⟩,(R (R (R Z2967 u50 50) u57 57) u186 186),Z5393⟩⟩,⟨⟨⟨(R u86 Z293 86),Z5698,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1316,(R (R Z6636 u41 41) u105 105),Z1316,Z1316⟩,Z2182,Z3395⟩,⟨⟨Z522,(R Z5834 u127 127),Z522,Z522⟩,⟨Z1502,(R Z7175 u75 75),Z1502,Z1502⟩,(R u48 Z2364 48),Z3880⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6080,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R Z7539 u41 41) u105 105),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,Z2748,Z5225⟩,⟨⟨(R u86 Z1125 86),Z6432,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1954,(R (R Z7778 u41 41) u105 105),Z1954,Z1954⟩,(R (R (R Z3021 u51 51) u57 57) u187 187),Z5518⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5563,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1149,Z6490,Z1149,Z1149⟩,⟨Z1989,(R (R Z7827 u41 41) u105 105),Z1989,Z1989⟩,Z3121⟩,⟨⟨(R u71 Z350 71),(R Z5742 u127 127),(R u71 Z350 71),(R u71 Z350 71)⟩,⟨Z1355,Z6712,Z1355,Z1355⟩,(R u48 Z2248 48),Z3566⟩,⟨⟨(R u9 Z625 9),(R Z5867 u127 127),(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 (R u86 Z1547 86) 96),(R (R (R Z7313 u41 41) u75 75) u105 105),(R u96 (R u86 Z1547 86) 96),(R u96 (R u86 Z1547 86) 96)⟩,(R u112 Z2428 112),Z4916⟩,⟨⟨Z967,(R Z6244 u75 75),Z967,Z967⟩,⟨Z1822,(R (R Z7612 u41 41) u105 105),Z1822,Z1822⟩,(R (R Z2836 u115 115) u117 117),(R Z5311 u127 127)⟩⟩,⟨⟨⟨Z185,Z5603,Z185,Z185⟩,⟨Z1196,(R (R Z6541 u41 41) u105 105),Z1196,Z1196⟩,(R u48 Z2035 48),Z3207⟩,⟨⟨(R u9 (R u1 Z411 1) 9),(R Z5767 u127 127),(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u32 Z1419 32),Z6831,(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 Z2285 112),Z3710⟩,⟨⟨(R Z667 u73 73),Z5964,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1601 96),(R (R (R Z7379 u41 41) u75 75) u105 105),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u112 Z2478 112),(R Z5053 u127 127)⟩,⟨⟨Z1014,Z6302,Z1014,Z1014⟩,⟨Z1859,Z7688,Z1859,Z1859⟩,(R u121 (R u113 Z2921 113) 121),Z5371⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5669,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1255,Z6596,Z1255,Z1255⟩,(R u112 Z2073 112),(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z501,(R Z5816 u127 127),Z501,Z501⟩,⟨(R u96 Z1457 96),(R (R Z6952 u41 41) u105 105),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R Z2344 u105 105),Z3859⟩,⟨⟨Z736,Z6028,Z736,Z736⟩,⟨(R u96 Z1650 96),(R (R Z7470 u41 41) u105 105),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R (R (R Z2651 u50 50) u51 51) u180 180),Z5160⟩,⟨⟨Z1041,Z6380,Z1041,Z1041⟩,⟨Z1924,Z7729,Z1924,Z1924⟩,(R u121 Z2976 121),Z5405⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z5704 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1327,(R (R Z6652 u41 41) u105 105),Z1327,Z1327⟩,(R Z2186 u105 105),Z3433⟩,⟨⟨Z565,(R Z5846 u127 127),Z565,Z565⟩,⟨Z1507,Z7216,Z1507,Z1507⟩,(R u112 Z2378 112),Z3886⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6098,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R Z7549 u41 41) u105 105),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,(R (R (R (R Z2759 u22 22) u50 50) u53 53) u182 182),Z5253⟩,⟨⟨(R u86 Z1129 86),Z6448,(R u86 Z1129 86),(R u86 Z1129 86)⟩,⟨Z1958,(R (R Z7797 u41 41) u105 105),Z1958,Z1958⟩,(R u121 Z3041 121),Z5524⟩⟩⟩,⟨⟨⟨⟨Z158,Z5570,Z158,Z158⟩,⟨Z1178,Z6504,Z1178,Z1178⟩,⟨Z2009,(R (R Z7831 u41 41) u105 105),Z2009,Z2009⟩,(R (R Z3155 u117 117) u127 127)⟩,⟨⟨Z366,(R Z5746 u127 127),Z366,Z366⟩,⟨Z1369,(R (R (R Z6772 u41 41) u75 75) u105 105),Z1369,Z1369⟩,(R u48 Z2255 48),Z3617⟩,⟨⟨Z634,(R Z5871 u127 127),Z634,Z634⟩,⟨(R u96 (R u86 Z1560 86) 96),(R Z7323 u75 75),(R u96 (R u86 Z1560 86) 96),(R u96 (R u86 Z1560 86) 96)⟩,(R u112 Z2436 112),Z4971⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R Z6260 u75 75),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1837,(R (R Z7616 u41 41) u105 105),Z1837,Z1837⟩,Z2841,Z5336⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z5624 u127 127),(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u32 Z1218 32),Z6548,(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u48 Z2044 48),Z3223⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z5779,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u32 Z1426 32),(R (R Z6849 u41 41) u105 105),(R u32 Z1426 32),(R u32 Z1426 32)⟩,Z2303,Z3759⟩,⟨⟨Z676,Z5992,Z676,Z676⟩,⟨(R u32 Z1629 32),(R (R Z7404 u41 41) u105 105),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u112 Z2482 112),Z5068⟩,⟨⟨Z1018,Z6318,Z1018,Z1018⟩,⟨Z1869,(R (R Z7698 u41 41) u105 105),Z1869,Z1869⟩,(R u121 (R u113 Z2934 113) 121),Z5376⟩⟩,⟨⟨⟨(R (R (R (R Z272 u2 2) u5 5) u22 22) u134 134),Z5681,(R (R (R (R Z272 u2 2) u5 5) u22 22) u134 134),(R (R (R (R Z272 u2 2) u5 5) u22 22) u134 134)⟩,⟨(R (R (R Z1276 u17 17) u57 57) u153 153),(R (R Z6604 u41 41) u105 105),(R (R (R Z1276 u17 17) u57 57) u153 153),(R (R (R Z1276 u17 17) u57 57) u153 153)⟩,(R Z2158 u41 41),Z3333⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z5826,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨Z1479,(R (R Z7002 u41 41) u105 105),Z1479,Z1479⟩,(R u48 Z2349 48),Z3863⟩,⟨⟨Z747,Z6044,Z747,Z747⟩,⟨(R u96 Z1654 96),Z7491,(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2673,Z5183⟩,⟨⟨(R (R (R (R (R Z1067 u5 5) u17 17) u22 22) u53 53) u149 149),Z6408,(R (R (R (R (R Z1067 u5 5) u17 17) u22 22) u53 53) u149 149),(R (R (R (R (R Z1067 u5 5) u17 17) u22 22) u53 53) u149 149)⟩,⟨Z1934,(R (R Z7749 u41 41) u105 105),Z1934,Z1934⟩,Z2988,(R Z5411 u127 127)⟩⟩,⟨⟨⟨(R u71 Z335 71),(R Z5716 u127 127),(R u71 Z335 71),(R u71 Z335 71)⟩,⟨Z1333,Z6668,Z1333,Z1333⟩,Z2197,Z3451⟩,⟨⟨Z590,Z5853,Z590,Z590⟩,⟨Z1512,(R (R Z7250 u41 41) u105 105),Z1512,Z1512⟩,(R u112 Z2388 112),(R Z4837 u127 127)⟩,⟨⟨Z883,Z6174,Z883,Z883⟩,⟨Z1770,(R (R Z7571 u41 41) u105 105),Z1770,Z1770⟩,(R (R Z2781 u114 114) u117 117),(R Z5267 u127 127)⟩,⟨⟨(R u86 Z1134 86),Z6460,(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨Z1963,(R (R Z7801 u41 41) u105 105),Z1963,Z1963⟩,Z3066,Z5534⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z5577,(R (R (R Z164 u2 2) u3 3) u132 132),(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨(R u71 Z1186 71),Z6516,(R u71 Z1186 71),(R u71 Z1186 71)⟩,Z2017,Z3165⟩,⟨⟨(R Z378 u7 7),(R Z5751 u127 127),(R Z378 u7 7),(R Z378 u7 7)⟩,⟨Z1378,(R (R Z6799 u41 41) u105 105),Z1378,Z1378⟩,(R Z2266 u172 172),Z3653⟩,⟨⟨Z652,Z5930,Z652,Z652⟩,⟨(R u32 Z1576 32),(R Z7344 u75 75),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u48 Z2461 48),Z5007⟩,⟨⟨Z989,(R (R (R Z6268 u41 41) u75 75) u105 105),Z989,Z989⟩,⟨Z1845,(R (R Z7653 u41 41) u105 105),Z1845,Z1845⟩,Z2865,Z5349⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5643,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1235 96),Z6564,(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u48 Z2050 48),Z3234⟩,⟨⟨(R u9 Z463 9),Z5786,(R u9 Z463 9),(R u9 Z463 9)⟩,⟨(R u96 Z1440 96),(R (R Z6865 u41 41) u105 105),(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2319,Z3763⟩,⟨⟨Z697,Z6008,Z697,Z697⟩,⟨(R u32 Z1642 32),Z7435,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u112 Z2487 112),Z5111⟩,⟨⟨Z1028,(R (R Z6323 u41 41) u105 105),Z1028,Z1028⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z7711,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,Z2958,(R Z5381 u127 127)⟩⟩,⟨⟨⟨(R u86 Z283 86),(R Z5692 u127 127),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨(R u121 Z1293 121),Z6620,(R u121 Z1293 121),(R u121 Z1293 121)⟩,Z2177,Z3341⟩,⟨⟨(R u9 Z515 9),Z5830,(R u9 Z515 9),(R u9 Z515 9)⟩,⟨Z1485,(R (R Z7018 u41 41) u105 105),Z1485,Z1485⟩,(R u48 Z2360 48),Z3876⟩,⟨⟨(R u71 Z765 71),Z6064,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R u96 Z1658 96),(R (R Z7515 u41 41) u105 105),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R (R Z2677 u114 114) u115 115),(R Z5189 u127 127)⟩,⟨⟨(R u86 Z1076 86),(R (R Z6421 u41 41) u105 105),(R u86 Z1076 86),(R u86 Z1076 86)⟩,⟨Z1948,(R (R Z7753 u41 41) u105 105),Z1948,Z1948⟩,Z3006,(R Z5416 u127 127)⟩⟩,⟨⟨⟨(R u71 Z342 71),Z5727,(R u71 Z342 71),(R u71 Z342 71)⟩,⟨Z1339,Z6684,Z1339,Z1339⟩,Z2232,Z3456⟩,⟨⟨(R Z614 u75 75),Z5857,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨Z1516,(R (R Z7273 u41 41) u105 105),Z1516,Z1516⟩,(R u48 Z2404 48),Z4865⟩,⟨⟨(R (R (R (R (R Z908 u2 2) u17 17) u22 22) u50 50) u146 146),(R (R Z6206 u41 41) u105 105),(R (R (R (R (R Z908 u2 2) u17 17) u22 22) u50 50) u146 146),(R (R (R (R (R Z908 u2 2) u17 17) u22 22) u50 50) u146 146)⟩,⟨Z1796,Z7583,Z1796,Z1796⟩,Z2797,Z5293⟩,⟨⟨(R u86 Z1141 86),(R (R Z6466 u41 41) u105 105),(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨Z1972,(R (R Z7819 u41 41) u105 105),Z1972,Z1972⟩,Z3078,Z5543⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5560,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u86 Z1146 86),Z6480,(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨Z1977,(R (R Z7824 u41 41) u105 105),Z1977,Z1977⟩,Z3108⟩,⟨⟨(R u71 Z347 71),(R Z5737 u127 127),(R u71 Z347 71),(R u71 Z347 71)⟩,⟨Z1350,Z6704,Z1350,Z1350⟩,(R Z2240 u75 75),Z3512⟩,⟨⟨Z621,Z5864,Z621,Z621⟩,⟨(R u32 Z1532 32),(R Z7294 u75 75),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u48 Z2409 48),(R Z4900 u127 127)⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z6224,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1818,Z7595,Z1818,Z1818⟩,Z2823,Z5305⟩⟩,⟨⟨⟨Z175,(R Z5585 u127 127),Z175,Z175⟩,⟨(R u71 Z1191 71),Z6532,(R u71 Z1191 71),(R u71 Z1191 71)⟩,(R u71 Z2023 71),Z3181⟩,⟨⟨(R u71 Z385 71),(R Z5760 u127 127),(R u71 Z385 71),(R u71 Z385 71)⟩,⟨(R Z1409 u75 75),(R (R Z6822 u41 41) u105 105),(R Z1409 u75 75),(R Z1409 u75 75)⟩,(R u112 Z2279 112),Z3672⟩,⟨⟨Z664,Z5950,Z664,Z664⟩,⟨(R u32 Z1582 32),(R (R (R Z7370 u41 41) u75 75) u105 105),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u112 Z2475 112),Z5040⟩,⟨⟨Z1001,(R Z6284 u75 75),Z1001,Z1001⟩,⟨Z1856,(R (R Z7670 u41 41) u105 105),Z1856,Z1856⟩,Z2890,Z5360⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5661,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u96 Z1244 96),Z6584,(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u112 Z2067 112),(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z475,Z5812,Z475,Z475⟩,⟨(R u96 Z1451 96),(R (R (R Z6925 u41 41) u75 75) u105 105),(R u96 Z1451 96),(R u96 Z1451 96)⟩,Z2341,Z3830⟩,⟨⟨Z720,Z6022,Z720,Z720⟩,⟨(R u96 Z1647 96),(R (R Z7461 u41 41) u105 105),(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z2648,(R Z5147 u127 127)⟩,⟨⟨Z1036,Z6348,Z1036,Z1036⟩,⟨(R (R Z1920 u97 97) u117 117),(R (R Z7716 u41 41) u105 105),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,(R (R (R Z2968 u50 50) u57 57) u186 186),Z5394⟩⟩,⟨⟨⟨(R Z295 u66 66),Z5700,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1317,(R (R Z6640 u41 41) u105 105),Z1317,Z1317⟩,(R Z2183 u105 105),Z3397⟩,⟨⟨(R u9 Z524 9),(R Z5836 u127 127),(R u9 Z524 9),(R u9 Z524 9)⟩,⟨Z1503,(R (R (R Z7181 u41 41) u75 75) u105 105),Z1503,Z1503⟩,(R u112 Z2375 112),Z3881⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6084,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R Z7546 u41 41) u105 105),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,(R (R (R Z2755 u50 50) u53 53) u182 182),Z5242⟩,⟨⟨(R u86 Z1126 86),Z6436,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1955,(R (R Z7779 u41 41) u105 105),Z1955,Z1955⟩,(R (R (R Z3023 u51 51) u57 57) u187 187),Z5519⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5564,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1159,Z6492,Z1159,Z1159⟩,⟨Z1991,(R (R Z7828 u41 41) u105 105),Z1991,Z1991⟩,(R (R (R Z3127 u53 53) u57 57) u189 189)⟩,⟨⟨(R u71 Z351 71),Z5743,(R u71 Z351 71),(R u71 Z351 71)⟩,⟨Z1356,(R (R Z6724 u41 41) u105 105),Z1356,Z1356⟩,(R u48 Z2249 48),Z3614⟩,⟨⟨Z628,(R Z5868 u127 127),Z628,Z628⟩,⟨(R u96 (R u86 Z1556 86) 96),(R Z7319 u75 75),(R u96 (R u86 Z1556 86) 96),(R u96 (R u86 Z1556 86) 96)⟩,(R u112 Z2429 112),Z4928⟩,⟨⟨Z968,(R Z6248 u75 75),Z968,Z968⟩,⟨Z1824,(R (R Z7613 u41 41) u105 105),Z1824,Z1824⟩,(R (R Z2838 u115 115) u127 127),(R Z5312 u127 127)⟩⟩,⟨⟨⟨Z186,Z5608,Z186,Z186⟩,⟨(R u32 Z1206 32),(R (R Z6542 u41 41) u105 105),(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R u48 Z2038 48),Z3208⟩,⟨⟨(R u9 (R u1 Z414 1) 9),(R Z5773 u127 127),(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,⟨(R u32 Z1420 32),(R (R Z6832 u41 41) u105 105),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2286 112),Z3715⟩,⟨⟨(R Z669 u73 73),Z5980,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1603 96),(R (R (R Z7380 u41 41) u75 75) u105 105),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2479 112),(R Z5055 u127 127)⟩,⟨⟨Z1015,Z6304,Z1015,Z1015⟩,⟨Z1860,(R (R Z7690 u41 41) u105 105),Z1860,Z1860⟩,(R u121 (R u113 Z2924 113) 121),(R Z5372 u127 127)⟩⟩,⟨⟨⟨Z247,(R Z5671 u127 127),Z247,Z247⟩,⟨(R u9 Z1257 9),Z6600,(R u9 Z1257 9),(R u9 Z1257 9)⟩,(R u112 Z2074 112),(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z504,Z5823,Z504,Z504⟩,⟨(R u96 Z1458 96),(R (R Z6964 u41 41) u105 105),(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2345,Z3860⟩,⟨⟨Z737,Z6036,Z737,Z737⟩,⟨(R u96 Z1651 96),(R (R Z7471 u41 41) u105 105),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R (R (R Z2652 u50 50) u51 51) u180 180),(R Z5164 u127 127)⟩,⟨⟨Z1042,Z6388,Z1042,Z1042⟩,⟨Z1928,(R (R Z7734 u41 41) u105 105),Z1928,Z1928⟩,(R u121 Z2982 121),Z5408⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z5706 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1328,Z6656,Z1328,Z1328⟩,(R Z2187 u105 105),Z3434⟩,⟨⟨Z567,(R Z5849 u127 127),Z567,Z567⟩,⟨Z1508,(R (R Z7220 u41 41) u105 105),Z1508,Z1508⟩,(R u112 Z2385 112),Z4779⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6100,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R Z7550 u41 41) u105 105),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,(R u86 Z2775 86),(R Z5257 u127 127)⟩,⟨⟨(R u86 Z1130 86),Z6452,(R u86 Z1130 86),(R u86 Z1130 86)⟩,⟨Z1959,(R (R Z7798 u41 41) u105 105),Z1959,Z1959⟩,(R (R Z3050 u115 115) u127 127),Z5526⟩⟩⟩,⟨⟨⟨⟨Z159,(R Z5571 u127 127),Z159,Z159⟩,⟨(R u71 Z1180 71),(R (R Z6506 u41 41) u105 105),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨Z2014,(R (R Z7832 u41 41) u105 105),Z2014,Z2014⟩,Z3158⟩,⟨⟨(R Z374 u7 7),Z5748,(R Z374 u7 7),(R Z374 u7 7)⟩,⟨Z1374,(R (R Z6786 u41 41) u105 105),Z1374,Z1374⟩,(R u48 Z2259 48),Z3618⟩,⟨⟨(R u9 Z637 9),(R Z5872 u127 127),(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u32 Z1573 32),(R (R (R Z7325 u41 41) u75 75) u105 105),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u48 Z2456 48),Z4984⟩,⟨⟨(R (R Z985 u81 81) u115 115),(R Z6264 u75 75),(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨Z1839,(R (R Z7617 u41 41) u105 105),Z1839,Z1839⟩,Z2847,Z5337⟩⟩,⟨⟨⟨(R Z191 u66 66),Z5628,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u32 Z1219 32),Z6552,(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u48 Z2045 48),Z3224⟩,⟨⟨(R (R u9 Z429 9) u41 41),Z5783,(R (R u9 Z429 9) u41 41),(R (R u9 Z429 9) u41 41)⟩,⟨(R u32 Z1430 32),(R (R Z6856 u41 41) u105 105),(R u32 Z1430 32),(R u32 Z1430 32)⟩,Z2309,Z3760⟩,⟨⟨Z680,Z5996,Z680,Z680⟩,⟨(R u32 Z1632 32),Z7412,(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R u112 Z2483 112),(R Z5072 u127 127)⟩,⟨⟨Z1019,Z6320,Z1019,Z1019⟩,⟨Z1870,Z7699,Z1870,Z1870⟩,(R u121 (R u113 Z2937 113) 121),Z5377⟩⟩,⟨⟨⟨(R u86 Z276 86),Z5683,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1281,Z6608,Z1281,Z1281⟩,(R Z2159 u41 41),Z3335⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R Z5827 u127 127),(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨Z1481,(R (R Z7009 u41 41) u105 105),Z1481,Z1481⟩,(R u48 Z2351 48),Z3873⟩,⟨⟨(R Z748 u7 7),Z6054,(R Z748 u7 7),(R Z748 u7 7)⟩,⟨(R u96 Z1655 96),(R (R Z7494 u41 41) u105 105),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2674,Z5184⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z6412,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1940,(R (R Z7750 u41 41) u105 105),Z1940,Z1940⟩,(R Z2998 u114 114),Z5413⟩⟩,⟨⟨⟨(R u71 Z336 71),Z5720,(R u71 Z336 71),(R u71 Z336 71)⟩,⟨Z1335,Z6672,Z1335,Z1335⟩,Z2208,Z3452⟩,⟨⟨Z591,Z5854,Z591,Z591⟩,⟨Z1513,(R (R Z7258 u41 41) u105 105),Z1513,Z1513⟩,(R u112 Z2389 112),(R Z4848 u127 127)⟩,⟨⟨(R (R (R (R Z905 u17 17) u22 22) u50 50) u146 146),Z6186,(R (R (R (R Z905 u17 17) u22 22) u50 50) u146 146),(R (R (R (R Z905 u17 17) u22 22) u50 50) u146 146)⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z7578,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,Z2787,Z5272⟩,⟨⟨(R u86 Z1138 86),Z6462,(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨Z1967,(R (R Z7802 u41 41) u105 105),Z1967,Z1967⟩,Z3074,Z5537⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),(R Z5580 u127 127),(R (R (R Z165 u2 2) u3 3) u132 132),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨Z1187,Z6520,Z1187,Z1187⟩,(R u71 Z2018 71),Z3166⟩,⟨⟨Z379,(R Z5752 u127 127),Z379,Z379⟩,⟨Z1380,Z6808,Z1380,Z1380⟩,(R u112 Z2269 112),Z3654⟩,⟨⟨Z653,Z5934,Z653,Z653⟩,⟨(R u32 Z1577 32),(R (R (R Z7346 u41 41) u75 75) u105 105),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u48 Z2471 48),(R Z5020 u127 127)⟩,⟨⟨Z990,(R Z6270 u75 75),Z990,Z990⟩,⟨Z1846,(R (R Z7660 u41 41) u105 105),Z1846,Z1846⟩,Z2866,Z5353⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5649 u127 127),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u96 Z1236 96),Z6568,(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u112 Z2058 112),Z3235⟩,⟨⟨(R u9 Z465 9),(R Z5787 u127 127),(R u9 Z465 9),(R u9 Z465 9)⟩,⟨(R u96 Z1444 96),(R (R Z6866 u41 41) u105 105),(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2330,Z3764⟩,⟨⟨Z702,Z6012,Z702,Z702⟩,⟨(R u96 Z1643 96),(R (R Z7437 u41 41) u105 105),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2628,(R Z5114 u127 127)⟩,⟨⟨Z1029,(R (R Z6324 u41 41) u105 105),Z1029,Z1029⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R Z7712 u41 41) u105 105),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,Z2959,Z5384⟩⟩,⟨⟨⟨(R u86 Z287 86),Z5694,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R (R Z1301 u73 73) u81 81),Z6624,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,Z2179,Z3392⟩,⟨⟨(R u9 Z516 9),(R Z5831 u127 127),(R u9 Z516 9),(R u9 Z516 9)⟩,⟨Z1486,(R (R Z7019 u41 41) u105 105),Z1486,Z1486⟩,(R u48 Z2361 48),Z3877⟩,⟨⟨(R u71 Z770 71),Z6072,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1712,(R (R Z7524 u41 41) u105 105),Z1712,Z1712⟩,(R (R Z2678 u114 114) u115 115),(R Z5192 u127 127)⟩,⟨⟨(R (R Z1094 u81 81) u117 117),(R (R Z6423 u41 41) u105 105),(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨Z1950,(R (R Z7769 u41 41) u105 105),Z1950,Z1950⟩,Z3009,(R Z5417 u127 127)⟩⟩,⟨⟨⟨(R u71 Z343 71),Z5728,(R u71 Z343 71),(R u71 Z343 71)⟩,⟨Z1341,Z6688,Z1341,Z1341⟩,(R Z2236 u105 105),Z3458⟩,⟨⟨(R Z616 u75 75),(R Z5859 u127 127),(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u32 Z1520 32),(R (R Z7274 u41 41) u105 105),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u48 Z2405 48),(R Z4867 u127 127)⟩,⟨⟨(R u86 Z920 86),(R (R Z6208 u41 41) u105 105),(R u86 Z920 86),(R u86 Z920 86)⟩,⟨Z1800,Z7584,Z1800,Z1800⟩,Z2807,(R Z5297 u127 127)⟩,⟨⟨(R u86 Z1142 86),(R (R Z6467 u41 41) u105 105),(R u86 Z1142 86),(R u86 Z1142 86)⟩,⟨Z1973,(R (R Z7820 u41 41) u105 105),Z1973,Z1973⟩,Z3101,Z5547⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z117 65),Z5561,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z1147 86),Z6484,(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨Z1978,(R (R Z7825 u41 41) u105 105),Z1978,Z1978⟩,Z3109⟩,⟨⟨(R u71 Z348 71),Z5738,(R u71 Z348 71),(R u71 Z348 71)⟩,⟨Z1353,Z6708,Z1353,Z1353⟩,(R (R Z2241 u75 75) u105 105),Z3515⟩,⟨⟨Z622,(R Z5865 u127 127),Z622,Z622⟩,⟨(R u32 Z1535 32),(R (R (R Z7300 u41 41) u75 75) u105 105),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u48 Z2410 48),(R Z4902 u127 127)⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z6228,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1820,(R (R Z7598 u41 41) u105 105),Z1820,Z1820⟩,(R (R (R Z2834 u115 115) u117 117) u127 127),(R Z5306 u127 127)⟩⟩,⟨⟨⟨Z176,(R Z5586 u127 127),Z176,Z176⟩,⟨(R u71 Z1193 71),Z6536,(R u71 Z1193 71),(R u71 Z1193 71)⟩,Z2024,Z3182⟩,⟨⟨Z405,Z5764,Z405,Z405⟩,⟨(R Z1411 u75 75),Z6829,(R Z1411 u75 75),(R Z1411 u75 75)⟩,(R u112 Z2280 112),Z3684⟩,⟨⟨(R Z665 u73 73),Z5951,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1599 96),(R (R (R Z7377 u41 41) u75 75) u105 105),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u112 Z2476 112),(R Z5046 u127 127)⟩,⟨⟨Z1003,(R Z6288 u75 75),Z1003,Z1003⟩,⟨Z1857,(R (R Z7671 u41 41) u105 105),Z1857,Z1857⟩,Z2891,(R Z5362 u127 127)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5662 u127 127),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u96 Z1245 96),Z6588,(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u112 Z2070 112),(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z497,(R Z5813 u127 127),Z497,Z497⟩,⟨(R u96 Z1452 96),(R (R Z6939 u41 41) u105 105),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R Z2342 u105 105),Z3831⟩,⟨⟨Z721,Z6024,Z721,Z721⟩,⟨(R u96 Z1648 96),(R (R Z7468 u41 41) u105 105),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R (R (R Z2649 u50 50) u51 51) u180 180),Z5154⟩,⟨⟨Z1037,Z6372,Z1037,Z1037⟩,⟨(R (R Z1922 u97 97) u117 117),(R (R Z7717 u41 41) u105 105),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,(R (R (R Z2970 u50 50) u57 57) u186 186),(R Z5396 u127 127)⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z5701 u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1322,(R (R Z6644 u41 41) u105 105),Z1322,Z1322⟩,(R Z2184 u105 105),Z3399⟩,⟨⟨(R u9 Z528 9),(R Z5837 u127 127),(R u9 Z528 9),(R u9 Z528 9)⟩,⟨Z1504,(R (R Z7195 u41 41) u105 105),Z1504,Z1504⟩,(R u112 Z2376 112),Z3884⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6088,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1749,(R (R Z7547 u41 41) u105 105),Z1749,Z1749⟩,(R (R (R (R Z2756 u22 22) u50 50) u53 53) u182 182),(R Z5246 u127 127)⟩,⟨⟨(R u86 Z1127 86),Z6440,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1956,(R (R Z7780 u41 41) u105 105),Z1956,Z1956⟩,(R (R (R Z3025 u51 51) u57 57) u187 187),(R Z5520 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),(R Z5565 u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1161,Z6496,Z1161,Z1161⟩,⟨(R Z2002 u7 7),(R (R Z7829 u41 41) u105 105),(R Z2002 u7 7),(R Z2002 u7 7)⟩,(R (R (R Z3130 u53 53) u57 57) u189 189)⟩,⟨⟨(R u71 Z352 71),Z5744,(R u71 Z352 71),(R u71 Z352 71)⟩,⟨Z1359,(R (R Z6757 u41 41) u105 105),Z1359,Z1359⟩,(R u48 Z2253 48),Z3615⟩,⟨⟨(R u9 Z630 9),Z5869,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1557 96),(R Z7320 u75 75),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2431 112),Z4932⟩,⟨⟨Z979,(R Z6252 u75 75),Z979,Z979⟩,⟨Z1828,(R (R Z7614 u41 41) u105 105),Z1828,Z1828⟩,(R (R (R Z2839 u115 115) u117 117) u127 127),Z5330⟩⟩,⟨⟨⟨Z187,Z5614,Z187,Z187⟩,⟨(R u32 Z1209 32),(R (R Z6543 u41 41) u105 105),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u48 Z2039 48),Z3210⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z5775,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨(R u32 Z1424 32),(R (R Z6841 u41 41) u105 105),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u112 Z2287 112),Z3733⟩,⟨⟨(R Z670 u73 73),Z5984,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1604 96),(R (R (R Z7381 u41 41) u75 75) u105 105),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2480 112),(R Z5056 u127 127)⟩,⟨⟨Z1016,Z6308,Z1016,Z1016⟩,⟨Z1865,Z7691,Z1865,Z1865⟩,(R u121 (R u113 Z2928 113) 121),Z5373⟩⟩,⟨⟨⟨Z262,Z5674,Z262,Z262⟩,⟨(R u9 Z1260 9),(R (R Z6601 u41 41) u105 105),(R u9 Z1260 9),(R u9 Z1260 9)⟩,Z2136,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z5824,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨Z1466,(R (R Z6975 u41 41) u105 105),Z1466,Z1466⟩,(R Z2346 u105 105),Z3861⟩,⟨⟨Z740,(R Z6040 u75 75),Z740,Z740⟩,⟨(R u96 Z1652 96),(R (R Z7472 u41 41) u105 105),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z2671,(R Z5171 u127 127)⟩,⟨⟨(R (R (R (R Z1064 u17 17) u22 22) u53 53) u149 149),Z6402,(R (R (R (R Z1064 u17 17) u22 22) u53 53) u149 149),(R (R (R (R Z1064 u17 17) u22 22) u53 53) u149 149)⟩,⟨Z1930,(R (R Z7741 u41 41) u105 105),Z1930,Z1930⟩,Z2984,Z5409⟩⟩,⟨⟨⟨(R u71 Z333 71),(R Z5707 u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1329,Z6660,Z1329,Z1329⟩,Z2188,Z3436⟩,⟨⟨Z580,(R Z5851 u127 127),Z580,Z580⟩,⟨Z1509,(R (R Z7231 u41 41) u105 105),Z1509,Z1509⟩,(R u112 Z2386 112),(R Z4798 u127 127)⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6170 u75 75),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R Z7551 u41 41) u105 105),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,(R u86 Z2776 86),Z5263⟩,⟨⟨(R u86 Z1131 86),Z6454,(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨Z1960,(R (R Z7799 u41 41) u105 105),Z1960,Z1960⟩,Z3052,Z5528⟩⟩⟩,⟨⟨⟨⟨Z160,Z5574,Z160,Z160⟩,⟨(R u71 Z1184 71),(R (R Z6508 u41 41) u105 105),(R u71 Z1184 71),(R u71 Z1184 71)⟩,Z2015,Z3163⟩,⟨⟨(R Z375 u7 7),(R Z5749 u127 127),(R Z375 u7 7),(R Z375 u7 7)⟩,⟨Z1375,Z6795,Z1375,Z1375⟩,(R u48 Z2260 48),Z3619⟩,⟨⟨Z647,Z5914,Z647,Z647⟩,⟨(R u32 Z1574 32),(R Z7328 u75 75),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u48 Z2457 48),Z4993⟩,⟨⟨(R (R Z986 u81 81) u115 115),(R (R (R Z6266 u41 41) u75 75) u105 105),(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨Z1843,(R (R Z7636 u41 41) u105 105),Z1843,Z1843⟩,Z2853,(R Z5339 u127 127)⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z5631 u127 127),(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u32 Z1221 32),Z6556,(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u48 Z2047 48),Z3228⟩,⟨⟨Z459,Z5784,Z459,Z459⟩,⟨(R u32 Z1431 32),(R (R Z6863 u41 41) u105 105),(R u32 Z1431 32),(R u32 Z1431 32)⟩,Z2310,Z3761⟩,⟨⟨Z694,Z6000,Z694,Z694⟩,⟨(R u32 Z1634 32),(R (R Z7416 u41 41) u105 105),(R u32 Z1634 32),(R u32 Z1634 32)⟩,(R u112 Z2484 112),Z5079⟩,⟨⟨Z1025,(R (R Z6321 u41 41) u105 105),Z1025,Z1025⟩,⟨Z1871,Z7703,Z1871,Z1871⟩,(R u121 (R Z2942 u105 105) 121),Z5378⟩⟩,⟨⟨⟨(R u86 Z281 86),Z5684,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u121 Z1284 121),Z6612,(R u121 Z1284 121),(R u121 Z1284 121)⟩,Z2162,Z3337⟩,⟨⟨(R Z511 u66 66),Z5828,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1483,(R (R Z7016 u41 41) u105 105),Z1483,Z1483⟩,(R u48 Z2352 48),Z3874⟩,⟨⟨(R Z749 u7 7),Z6056,(R Z749 u7 7),(R Z749 u7 7)⟩,⟨(R u96 Z1656 96),Z7504,(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R (R Z2675 u114 114) u115 115),Z5185⟩,⟨⟨(R u86 Z1070 86),Z6416,(R u86 Z1070 86),(R u86 Z1070 86)⟩,⟨Z1943,(R (R Z7751 u41 41) u105 105),Z1943,Z1943⟩,Z2999,(R Z5414 u127 127)⟩⟩,⟨⟨⟨(R u71 Z340 71),(R Z5724 u127 127),(R u71 Z340 71),(R u71 Z340 71)⟩,⟨Z1336,Z6676,Z1336,Z1336⟩,Z2209,Z3454⟩,⟨⟨Z607,Z5855,Z607,Z607⟩,⟨Z1514,(R (R Z7265 u41 41) u105 105),Z1514,Z1514⟩,(R u48 Z2402 48),Z4854⟩,⟨⟨(R (R (R (R (R Z906 u2 2) u17 17) u22 22) u50 50) u146 146),Z6188,(R (R (R (R (R Z906 u2 2) u17 17) u22 22) u50 50) u146 146),(R (R (R (R (R Z906 u2 2) u17 17) u22 22) u50 50) u146 146)⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z7579,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,Z2795,Z5280⟩,⟨⟨(R u86 Z1139 86),Z6464,(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z1969,Z7807,Z1969,Z1969⟩,Z3075,Z5538⟩⟩⟩,⟨⟨⟨⟨Z172,Z5581,Z172,Z172⟩,⟨(R u71 Z1188 71),Z6524,(R u71 Z1188 71),(R u71 Z1188 71)⟩,(R u71 Z2019 71),Z3167⟩,⟨⟨(R u71 Z380 71),Z5757,(R u71 Z380 71),(R u71 Z380 71)⟩,⟨Z1397,Z6809,Z1397,Z1397⟩,(R u112 Z2273 112),Z3656⟩,⟨⟨Z654,Z5938,Z654,Z654⟩,⟨(R u32 Z1578 32),(R Z7348 u75 75),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u112 Z2472 112),(R Z5028 u127 127)⟩,⟨⟨Z992,(R Z6272 u75 75),Z992,Z992⟩,⟨Z1847,(R (R Z7667 u41 41) u105 105),Z1847,Z1847⟩,Z2867,Z5354⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5651 u127 127),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u96 (R u86 Z1238 86) 96),Z6572,(R u96 (R u86 Z1238 86) 96),(R u96 (R u86 Z1238 86) 96)⟩,(R u112 Z2061 112),Z3236⟩,⟨⟨(R u9 Z469 9),(R Z5788 u127 127),(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u96 Z1445 96),(R (R Z6867 u41 41) u105 105),(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2335,Z3827⟩,⟨⟨Z703,Z6014,Z703,Z703⟩,⟨(R u96 Z1644 96),Z7439,(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2645,(R Z5137 u127 127)⟩,⟨⟨Z1030,Z6328,Z1030,Z1030⟩,⟨Z1899,(R (R Z7713 u41 41) u105 105),Z1899,Z1899⟩,Z2962,Z5388⟩⟩,⟨⟨⟨Z288,Z5695,Z288,Z288⟩,⟨Z1307,Z6628,Z1307,Z1307⟩,Z2180,Z3393⟩,⟨⟨Z518,Z5832,Z518,Z518⟩,⟨Z1498,(R (R Z7020 u41 41) u105 105),Z1498,Z1498⟩,(R u48 Z2362 48),Z3878⟩,⟨⟨(R Z773 u75 75),(R (R Z6074 u41 41) u105 105),(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1723,Z7525,Z1723,Z1723⟩,(R Z2680 u114 114),Z5199⟩,⟨⟨(R u86 Z1122 86),(R (R Z6424 u41 41) u105 105),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1951,(R (R Z7776 u41 41) u105 105),Z1951,Z1951⟩,Z3018,Z5513⟩⟩,⟨⟨⟨(R u71 Z344 71),Z5730,(R u71 Z344 71),(R u71 Z344 71)⟩,⟨Z1343,Z6692,Z1343,Z1343⟩,(R (R Z2237 u75 75) u105 105),Z3460⟩,⟨⟨Z617,(R Z5861 u127 127),Z617,Z617⟩,⟨(R u32 Z1522 32),(R (R Z7275 u41 41) u105 105),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u48 Z2406 48),(R Z4875 u127 127)⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z6212,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R (R Z1814 u97 97) u115 115),Z7587,(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,(R (R (R Z2808 u51 51) u53 53) u183 183),Z5298⟩,⟨⟨(R u86 Z1143 86),(R (R Z6468 u41 41) u105 105),(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨Z1974,(R (R Z7821 u41 41) u105 105),Z1974,Z1974⟩,Z3103,Z5548⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24713 ok24713)
