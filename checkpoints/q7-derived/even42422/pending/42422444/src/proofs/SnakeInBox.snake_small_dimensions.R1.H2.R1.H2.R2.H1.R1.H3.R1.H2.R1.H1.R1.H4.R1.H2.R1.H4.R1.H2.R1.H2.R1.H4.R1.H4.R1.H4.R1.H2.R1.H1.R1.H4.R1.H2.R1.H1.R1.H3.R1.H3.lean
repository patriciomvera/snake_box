import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s42627 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3506491) (lf 1126015363751493640) (lf 1138821)) (node (lf 1053944578930204810) (lf 7526983236581629083676) (lf 1125991174495977510) (lf 1053944578930204810)) (node (lf 120410416455883) (lf 9371783754641110941742) (lf 120410416455883) (lf 120410416455883)) (node (lf 1908841) (lf 1157562553120800788) (lf 1908841) (lf 1908841))) (node (node (lf 43433863553039) (lf 3375481) (lf 9224281842053018107918) (lf 43433863553039)) (node (lf 11879653521) (lf 9298140883638609985564) (lf 11879653521) (lf 11879653521)) (node (lf 7583965263) (lf 8043681238323460374586) (lf 7583965263) (lf 7583965263)) (node (lf 62129856700463) (lf 1157552658589745188) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 101715094462613) (lf 7600761199080276983824) (lf 8560199059796312801302) (lf 101715094462613)) (node (lf 138001528610971) (lf 9371873817837565493278) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564384981) (lf 9150566957436944203852) (lf 14564384981) (lf 14564384981)) (node (lf 69827109511223) (lf 1071965573770756166) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1351717) (lf 9372080975723843518480) (lf 945840592062660634) (lf 1351717)) (node (lf 2105505) (lf 9371927866530652176424) (lf 2105505) (lf 2105505)) (node (lf 6376054863) (lf 82472029306888) (lf 6376054863) (lf 6376054863)) (node (lf 1056881) (lf 738675003700232200) (lf 1056881) (lf 1056881)))) (node (node (node (lf 581647) (lf 3490121) (lf 7453160223793056235534) (lf 581647)) (node (lf 130304812884133) (lf 8043555121041219354652) (lf 1125993373519233066) (lf 130304812884133)) (node (lf 12249052440094493458500) (lf 8043744282121173909550) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 9150666052579048063176) (lf 1044923634303172630) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 82209907429036952849072136) (lf 3359103) (lf 765693308432629780) (lf 82209907429036952849072136)) (node (lf 12685058197) (lf 9150359766565317345310) (lf 12685058197) (lf 12685058197)) (node (lf 16174948497) (lf 8855401027962940342330) (lf 16174948497) (lf 16174948497)) (node (lf 131407411798191) (lf 1157540564095877158) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 120409073868939) (lf 9371657637358869921808) (lf 9224443976037650251798) (lf 120409073868939)) (node (lf 12685107381) (lf 6420241649148895789096) (lf 12685107381) (lf 12685107381)) (node (lf 67626072694859) (lf 9150566958536455831630) (lf 67626072694859) (lf 67626072694859)) (node (lf 69827377979451) (lf 1157552661676752978) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1026915284316102788) (lf 9297870665461944008728) (lf 7305676355290286866468) (lf 1026915284316102788)) (node (lf 117111478853765) (lf 8043618180232095678508) (lf 117111478853765) (lf 117111478853765)) (node (lf 778329) (lf 141302814277640) (lf 778329) (lf 778329)) (node (lf 3383707) (lf 945846087204503560) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10403045515) (lf 3490139) (lf 8560027918612425900046) (lf 10403045515)) (node (lf 131403519221927) (lf 7379517370382741323804) (lf 7748542346939895201862) (lf 131403519221927)) (node (lf 8707854109071898132676) (lf 8855355988668131672116) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9224444023324234301610) (lf 882794047985975322) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117110136316053) (lf 918841536971112478) (lf 8560027923010472411158) (lf 117110136316053)) (node (lf 855785096552431766) (lf 8855247890182446678046) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14832804051) (lf 9298077857433082495048) (lf 14832804051) (lf 14832804051)) (node (lf 62129722695729) (lf 945849391041364010) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12684861589) (lf 6862999522521609830416) (lf 7453232287984164061210) (lf 12684861589)) (node (lf 12819325111) (lf 8855256902879259574312) (lf 12819325111) (lf 12819325111)) (node (lf 120410684874907) (lf 9298140915524447191126) (lf 120410684874907) (lf 120410684874907)) (node (lf 1144052860663316666) (lf 130852689199214) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 22542605918217) (lf 7896026202248525037592) (lf 765703204037279782) (lf 22542605918217)) (node (lf 127008023060679) (lf 8855364991469339918380) (lf 127008023060679) (lf 127008023060679)) (node (lf 2105565) (lf 747686058359308302) (lf 2105565) (lf 2105565)) (node (lf 3391773) (lf 891806189405683720) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13758603409) (lf 3244397) (lf 8560054940210190172174) (lf 13758603409)) (node (lf 3288719405) (lf 9150485866255372320796) (lf 9224434995226674561094) (lf 3288719405)) (node (lf 122609439695047) (lf 9371873831031705026614) (lf 122609439695047) (lf 122609439695047)) (node (lf 139104396091597) (lf 84671053348890) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 47832447000599) (lf 1135043458626453624) (lf 765694407944257558) (lf 47832447000599)) (node (lf 12416524441) (lf 9150422816960100646942) (lf 12416524441) (lf 12416524441)) (node (lf 122609976631495) (lf 9371927884122838220872) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980582581) (lf 1157540566109143108) (lf 16980582581) (lf 16980582581))) (node (node (lf 105014031999119) (lf 9371846788543219826704) (lf 8560172040397571784730) (lf 105014031999119)) (node (lf 1056825) (lf 9371846801737359360040) (lf 1056825) (lf 1056825)) (node (lf 6241755165) (lf 9372081028500401651824) (lf 6241755165) (lf 6241755165)) (node (lf 69827243728991) (lf 78073244532744) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 1044936280432255142) (lf 8043744270026546003992) (lf 8781559997477323096102) (lf 1044936280432255142)) (node (lf 114912455614661) (lf 9372062976718496792620) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908965) (lf 1157555955648282638) (lf 1908965) (lf 1908965)) (node (lf 3309863) (lf 945864778902454280) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1220741) (lf 3440961) (lf 1126027458379579400) (lf 1220741)) (node (lf 59927477723179) (lf 8043492070646436053020) (lf 7748524317148222898218) (lf 59927477723179)) (node (lf 120410416439435) (lf 9371846805035894243374) (lf 120410416439435) (lf 120410416439435)) (node (lf 66527500509225) (lf 747686058896179222) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 113810124972175) (lf 3473785) (lf 945833994992893966) (lf 113810124972175)) (node (lf 12483739828) (lf 9372080982320913285148) (lf 12483739828) (lf 12483739828)) (node (lf 7583965257) (lf 9371846811632964010042) (lf 7583965257) (lf 7583965257)) (node (lf 1648379043718479918) (lf 141298250989604) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 1269787) (lf 8855139796094808195088) (lf 9224281846451064619030) (lf 1269787)) (node (lf 138001260044443) (lf 8855401012569777553438) (lf 138001260044443) (lf 138001260044443)) (node (lf 14564368585) (lf 9298239989218691383372) (lf 14564368585) (lf 14564368585)) (node (lf 69826975031351) (lf 1126008769299300422) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 160531650773029) (lf 7379400274593406222360) (lf 9224416956638909235226) (lf 160531650773029)) (node (lf 1663171) (lf 9298275998224501112872) (lf 1663171) (lf 1663171)) (node (lf 6375989279) (lf 91270269943816) (lf 6375989279) (lf 6375989279)) (node (lf 2105585) (lf 891797393312530440) (lf 2105585) (lf 2105585)))) (node (node (node (lf 9666409167489918418952) (lf 3244363) (lf 9224047654872394416142) (lf 9666409167489918418952)) (node (lf 1433647) (lf 6862972507520915324956) (lf 8707755023276515573828) (lf 1433647)) (node (lf 130306155323595) (lf 9371909855430677545006) (lf 130306155323595) (lf 130306155323595)) (node (lf 9150666052579047833768) (lf 1071945232067444758) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 114910844559503) (lf 3473791) (lf 7231817313704694988822) (lf 114910844559503)) (node (lf 1482901) (lf 6862972508620426952734) (lf 1482901) (lf 1482901)) (node (lf 120410953392339) (lf 8855419042361449857082) (lf 120410953392339) (lf 120410953392339)) (node (lf 140203773255855) (lf 1071947981584711718) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 981886983818403978) (lf 6862963493724590800912) (lf 7231862351899992031258) (lf 981886983818403978)) (node (lf 12685058221) (lf 9150359772062875484200) (lf 12685058221) (lf 12685058221)) (node (lf 104576584825608357357961242) (lf 9298239990318203011150) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8523833435) (lf 1157562557281550418) (lf 8523833435) (lf 8523833435))) (node (node (lf 30239724216359) (lf 7895963151853741735960) (lf 8560181053094384680996) (lf 30239724216359)) (node (lf 125908377182341) (lf 9150485875051465343020) (lf 125908377182341) (lf 125908377182341)) (node (lf 729169) (lf 10805493768) (lf 729169) (lf 729169)) (node (lf 3457297) (lf 1125990074983677960) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13624369291) (lf 3408225) (lf 7231871352502177021966) (lf 13624369291)) (node (lf 105015105904783) (lf 7379535384781250838556) (lf 909835984299442246) (lf 105015105904783)) (node (lf 43435743043599) (lf 8043618185729653817398) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129722466349) (lf 909815645750247450) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 117110136283269) (lf 1144021519950659638) (lf 7231871356900223533078) (lf 117110136283269)) (node (lf 3825639449) (lf 8043600158137004769310) (lf 3825639449) (lf 3825639449)) (node (lf 14564368581) (lf 9150512912042392404040) (lf 14564368581) (lf 14564368581)) (node (lf 132507192107241) (lf 1062942981353209898) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 34636696870935) (lf 7379535378184181071888) (lf 8781397861293667696666) (lf 34636696870935)) (node (lf 12819292335) (lf 8043618178033072422952) (lf 12819292335) (lf 12819292335)) (node (lf 8191345281055680184474) (lf 9372026971011221946454) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 14020102025499227553884) (lf 137449758998646) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 57728185999397) (lf 9371765728147973521432) (lf 8560172046994641551398) (lf 57728185999397)) (node (lf 1035941177416278210) (lf 9298113870836938735660) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 1777825) (lf 882794047180668942) (lf 1777825) (lf 1777825)) (node (lf 3359007) (lf 1062942977795899400) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13758734469) (lf 3211631) (lf 9224137726864941989902) (lf 13758734469)) (node (lf 3288702993) (lf 8855355975473992138780) (lf 8560235117180634153034) (lf 3288702993)) (node (lf 131405532717199) (lf 8855401025763917086774) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104127590573) (lf 747687708901818404) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 118209782161559) (lf 6862873421732043227152) (lf 7748515298953851863062) (lf 118209782161559)) (node (lf 67624059232299) (lf 7822320294045380313118) (lf 67624059232299) (lf 67624059232299)) (node (lf 8191327264458147414166) (lf 9298276015816687157320) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980287669) (lf 1071964474259128388) (lf 16980287669) (lf 16980287669))) (node (node (lf 8191210140627843104918) (lf 9371864802941729341456) (lf 9224254827052323602458) (lf 8191210140627843104918)) (node (lf 1564849) (lf 9371864816135868874792) (lf 1564849) (lf 1564849)) (node (lf 16980353243) (lf 88520216551438) (lf 16980353243) (lf 16980353243)) (node (lf 115457138711704186097745982) (lf 738672804676943880) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1342104577880981547) (lf 9371927857734559154200) (lf 8707809049979369701414) (lf 1342104577880981547)) (node (lf 128107668906183) (lf 7822239238048180518958) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906676933) (lf 1157562552718147598) (lf 15906676933) (lf 15906676933)) (node (lf 3244331) (lf 108859570569224) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 13221666949) (lf 3547567) (lf 130849803452424) (lf 13221666949)) (node (lf 11879686315) (lf 9371657643955939688476) (lf 891806192627138602) (lf 11879686315)) (node (lf 8634058123378647646346) (lf 9371864819434403758126) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 136905372803303) (lf 882794047717539862) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 113811198828687) (lf 3219847) (lf 9224416950041839468558) (lf 113811198828687)) (node (lf 1523894) (lf 7895963155152276619294) (lf 1523894) (lf 1523894)) (node (lf 14027448521) (lf 9371864826031473524794) (lf 14027448521) (lf 14027448521)) (node (lf 140203907735783) (lf 1157518573862993958) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 50031738740763) (lf 6198817656675055681552) (lf 945838393039405078) (lf 50031738740763)) (node (lf 4094124061) (lf 9150566932148176764958) (lf 4094124061) (lf 4094124061)) (node (lf 14564270233) (lf 9372081008709192351820) (lf 14564270233) (lf 14564270233)) (node (lf 113643749955258445145505848) (lf 1157552661139882058) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 95119098552453) (lf 6198817661073102192664) (lf 9224443978236673507354) (lf 95119098552453)) (node (lf 1459212463857270853) (lf 7527055302971760164908) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 17114587355) (lf 107762944606216) (lf 17114587355) (lf 17114587355)) (node (lf 3318163) (lf 1062934181702746120) (lf 3318163) (lf 3318163)))) (node (node (node (lf 22541666230281) (lf 3457357) (lf 7305604285601620901902) (lf 22541666230281)) (node (lf 61026049810471) (lf 8043564128240474112028) (lf 7748542345840383574084) (lf 61026049810471)) (node (lf 13758980293) (lf 9150666020136072118318) (lf 13758980293) (lf 13758980293)) (node (lf 15906726091) (lf 1125988427595989014) (lf 15906726091) (lf 15906726091))) (node (node (lf 46731190542357) (lf 900827137522073616) (lf 8707556839604143472662) (lf 46731190542357)) (node (lf 11437260579666835849238) (lf 8043564129339985739806) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 119861130453186) (lf 9150666026733141884986) (lf 119861130453186) (lf 119861130453186)) (node (lf 9372026984762365821102) (lf 1125991177113255974) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 51129237069845) (lf 9297933711458680799248) (lf 8560027925209495666714) (lf 51129237069845)) (node (lf 4228341815) (lf 7895990182247599030312) (lf 4228341815) (lf 4228341815)) (node (lf 121510733439131) (lf 9372081009808703979598) (lf 121510733439131) (lf 121510733439131)) (node (lf 140204713140459) (lf 127554154315880) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 127005338443943) (lf 9371720692151699734552) (lf 9224263839749136498724) (lf 127005338443943)) (node (lf 8412670170696942895236) (lf 7896125292435443646508) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 106390194915959185433296928) (lf 725160913396727822) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3375385) (lf 909818389160312840) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13758505099) (lf 3514795) (lf 8707610878401625505806) (lf 13758505099)) (node (lf 131403384938639) (lf 8043618171436002656284) (lf 8781596043866528170054) (lf 131403384938639)) (node (lf 61029271330831) (lf 9150485880549023481910) (lf 61029271330831) (lf 61029271330831)) (node (lf 1639371844329504812) (lf 1044923634571608090) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 954862087250813060) (lf 1080973874818842696) (lf 8707610882799672016918) (lf 954862087250813060)) (node (lf 8120639513) (lf 9371765731446508404766) (lf 8120639513) (lf 8120639513)) (node (lf 1761367) (lf 8043744296414825070664) (lf 1761367) (lf 1761367)) (node (lf 132507057856689) (lf 93469293854762) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 52231030431771) (lf 9297996761853464100880) (lf 7305676349792728727578) (lf 52231030431771)) (node (lf 17114325167) (lf 7527172394363048755240) (lf 17114325167) (lf 17114325167)) (node (lf 9224371956382669815962) (lf 9150666044325327929434) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020102025498287898684) (lf 738668406630367240) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 101716168335525) (lf 7896107267041817853976) (lf 7453376409769309945894) (lf 101716168335525)) (node (lf 57729259987013) (lf 9298122878036193493036) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892581) (lf 909815644944941070) (lf 1892581) (lf 1892581)) (node (lf 3178789) (lf 891820483057057800) (lf 3178789) (lf 3178789)))) (node (node (node (lf 918828891648376964) (lf 3408241) (lf 9224254820455253835790) (lf 918828891648376964)) (node (lf 7583703057) (lf 8043708243428550230044) (lf 8781713144053909782610) (lf 7583703057)) (node (lf 131406606491791) (lf 9371927874227233570870) (lf 131406606491791) (lf 131406606491791)) (node (lf 9298240007368016167084) (lf 882795697723179044) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 963870386419859607) (lf 8043465042451602014224) (lf 9224254824853300346902) (lf 963870386419859607)) (node (lf 11585104751533025091610) (lf 9298059819944828796958) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 5973401673) (lf 9298086866831360507980) (lf 5973401673) (lf 5973401673)) (node (lf 138555109834932) (lf 1157562556342026308) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 270367) (lf 9371873810140984098832) (lf 8707755000186771390490) (lf 270367)) (node (lf 1548465) (lf 9371873823335123632168) (lf 1548465) (lf 1548465)) (node (lf 14832803997) (lf 141300800765985) (lf 14832803997) (lf 14832803997)) (node (lf 1153061709118554334) (lf 891795194289242120) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 102816082665643) (lf 9372080980121890029592) (lf 8707908129171172032550) (lf 102816082665643)) (node (lf 1044953874766045382) (lf 9371765740242601426990) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 15369543845) (lf 1157532866306408468) (lf 15369543845) (lf 15369543845)) (node (lf 3457325) (lf 1062960569982205960) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 319497) (lf 3293509) (lf 6124994650483552600078) (lf 319497)) (node (lf 12684992683) (lf 8043537106642709839900) (lf 8781596028473365381162) (lf 12684992683)) (node (lf 59928551710789) (lf 9150512897748741242926) (lf 59928551710789) (lf 59928551710789)) (node (lf 136905372803273) (lf 909815645481811990) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 927837191354318991) (lf 3441021) (lf 1125977980356444174) (lf 927837191354318991)) (node (lf 12416622757) (lf 6862963501421172195358) (lf 12416622757) (lf 12416622757)) (node (lf 16174948557) (lf 9298086856935755857978) (lf 16174948557) (lf 16174948557)) (node (lf 140203907735727) (lf 1157533967026012198) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 120407194837147) (lf 7895918111459421437968) (lf 9224416954439885979670) (lf 120407194837147)) (node (lf 8389107765) (lf 9298239963929923944478) (lf 8389107765) (lf 8389107765)) (node (lf 51133398278171) (lf 9150548944137946316878) (lf 51133398278171) (lf 51133398278171)) (node (lf 1153058409375531192) (lf 141300801126474) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 125905424130181) (lf 7600770210677578252312) (lf 7748380198661611896868) (lf 125905424130181)) (node (lf 178126521466949) (lf 9371729710346070769708) (lf 178126521466949) (lf 178126521466949)) (node (lf 14967038111) (lf 111061479538696) (lf 14967038111) (lf 14967038111)) (node (lf 3482023) (lf 747687700647411720) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1171595) (lf 3391829) (lf 6125057700878335901710) (lf 1171595)) (node (lf 97318524510375) (lf 7379508363183486566428) (lf 9224317900536851087428) (lf 97318524510375)) (node (lf 130306155323589) (lf 9372062977818008420398) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943787) (lf 747686059164614682) (lf 16040943787) (lf 16040943787))) (node (node (lf 99516339658901) (lf 981891931620196380) (lf 7231862349700968775702) (lf 99516339658901)) (node (lf 12819292327) (lf 9371729702649489375262) (lf 12819292327) (lf 12819292327)) (node (lf 12544200349672429617172) (lf 9372080998813587701818) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 62129856946281) (lf 891806195512819754) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10537361557) (lf 7895990169053459496976) (lf 9224110711864247484442) (lf 10537361557)) (node (lf 4228309023) (lf 9371729708147047514152) (lf 4228309023) (lf 4228309023)) (node (lf 138003676356819) (lf 9372026969911710318676) (lf 138003676356819) (lf 138003676356819)) (node (lf 140204578660539) (lf 1157555961956515948) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 126455515512999) (lf 7895990173451506008088) (lf 1071946879187402788) (lf 126455515512999)) (node (lf 5302198343) (lf 9298077842039919706156) (lf 5302198343) (lf 5302198343)) (node (lf 2105567) (lf 725164211931660302) (lf 2105567) (lf 2105567)) (node (lf 3490073) (lf 1071947978161569800) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10537279621) (lf 3309929) (lf 7231889366900686536718) (lf 10537279621)) (node (lf 8781505959783715651726) (lf 9371783744745506291740) (lf 1044943973120802886) (lf 8781505959783715651726)) (node (lf 114912858300559) (lf 9298077847537477845046) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104127639757) (lf 1071945232335880218) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 30238650343447) (lf 981897981551394894) (lf 7305676347593705472022) (lf 30238650343447)) (node (lf 16711622839) (lf 7822257243650597011486) (lf 16711622839) (lf 16711622839)) (node (lf 65426780905495) (lf 9371909869724328706120) (lf 65426780905495) (lf 65426780905495)) (node (lf 1007735) (lf 891820489163980868) (lf 1007735) (lf 1007735))) (node (node (lf 86441664369572614550765582) (lf 7896107262643771342864) (lf 8781415875692177211418) (lf 86441664369572614550765582)) (node (lf 516145) (lf 8043681228427855724584) (lf 516145) (lf 516145)) (node (lf 6241869853) (lf 9372063002007264231514) (lf 6241869853) (lf 6241869853)) (node (lf 16980353213) (lf 891790796242665480) (lf 16980353213) (lf 16980353213))) (node (node (lf 828759099802173604) (lf 9298077831044803428376) (lf 8781541983078813581350) (lf 828759099802173604)) (node (lf 57729796874249) (lf 9150666019036560490540) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892547) (lf 1044923633766301710) (lf 1892547) (lf 1892547)) (node (lf 3326245) (lf 1062957271447273480) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1171471) (lf 3506545) (lf 891790799464349710) (lf 1171471)) (node (lf 16174686383) (lf 9298122869240100470812) (lf 16174686383) (lf 16174686383)) (node (lf 8781650092566125297806) (lf 9372062982216054931510) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9298240007367613317292) (lf 909817295487451172) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 48929945346057) (lf 6641530507245635469328) (lf 8781541974282720559126) (lf 48929945346057)) (node (lf 138001394393243) (lf 7896134291938117009438) (lf 138001394393243) (lf 138001394393243)) (node (lf 5973385241) (lf 8855401037858544992332) (lf 5973385241) (lf 5973385241)) (node (lf 8523817079) (lf 1157540566243360838) (lf 8523817079) (lf 8523817079))) (node (node (lf 1319071) (lf 9371927853336512643088) (lf 909811795043631130) (lf 1319071)) (node (lf 1515681) (lf 9298122875837170237480) (lf 1515681) (lf 1515681)) (node (lf 6376087639) (lf 88520215609352) (lf 6376087639) (lf 6376087639)) (node (lf 2105473) (lf 1062931982679457800) (lf 2105473) (lf 2105473))) (node (node (lf 129205167055019) (lf 6641539521041959993372) (lf 8781713119864653971494) (lf 129205167055019)) (node (lf 1486237360290627659) (lf 8043618181331607306286) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16040911047) (lf 1044923634168954900) (lf 16040911047) (lf 16040911047)) (node (lf 3424565) (lf 1044950569250865160) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 1597573) (lf 3522875) (lf 1062977062656868360) (lf 1597573)) (node (lf 1053944579064422538) (lf 7600770212876601507868) (lf 7305793452179133595690) (lf 1053944579064422538)) (node (lf 129206509478091) (lf 7600959373956556062766) (lf 129206509478091) (lf 129206509478091)) (node (lf 66528037642313) (lf 725164212468531222) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5301854223) (lf 3408249) (lf 8560235084195285319694) (lf 5301854223)) (node (lf 16174686377) (lf 9371927859933582409756) (lf 16174686377) (lf 16174686377)) (node (lf 5436465169) (lf 8855337977568157040698) (lf 5436465169) (lf 5436465169)) (node (lf 69826438094895) (lf 1157554857613033508) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7969822190145161576596) (lf 7822122127965194256400) (lf 8707773012386257649686) (lf 7969822190145161576596)) (node (lf 12550758555) (lf 7896161313535881281566) (lf 12550758555) (lf 12550758555)) (node (lf 14564384969) (lf 9298140910026889052236) (lf 14564384969) (lf 14564384969)) (node (lf 66528440148023) (lf 1157555959406379078) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 29140078370853) (lf 5829873772398985314328) (lf 9224317877447106904090) (lf 29140078370853)) (node (lf 9445588753034933305504) (lf 9150666016837537234984) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523604055) (lf 88521021014024) (lf 8523604055) (lf 8523604055)) (node (lf 2105599) (lf 747682203089190920) (lf 2105599) (lf 2105599)))) (node (node (node (lf 319511) (lf 3539273) (lf 7748308128972945932302) (lf 319511)) (node (lf 15906218149) (lf 9297933718055750565916) (lf 7453376426261984362564) (lf 15906218149)) (node (lf 12249124504285802504266) (lf 8855401021365870575662) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 9150666052579048063144) (lf 1157552657650221078) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10035389090458612408328) (lf 3383707) (lf 6051225692985136201750) (lf 10035389090458612408328)) (node (lf 1548469) (lf 9371720695450234617886) (lf 1548469) (lf 1548469)) (node (lf 1728595) (lf 9150548933142830039098) (lf 1728595) (lf 1728595)) (node (lf 140203773452495) (lf 1044926383820439590) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 837756402579759242) (lf 7379454313390888255504) (lf 1125982378402955286) (lf 837756402579759242)) (node (lf 12685107373) (lf 7527046293573482151976) (lf 12685107373) (lf 12685107373)) (node (lf 50033349713947) (lf 9298140911126400680014) (lf 50033349713947) (lf 50033349713947)) (node (lf 8389615707) (lf 1157554860700041298) (lf 8389615707) (lf 8389615707))) (node (node (lf 1026919682362613892) (lf 9371657641756916432920) (lf 7305793448880598712356) (lf 1026919682362613892)) (node (lf 125908377247941) (lf 8855274919476792344620) (lf 125908377247941) (lf 125908377247941)) (node (lf 778321) (lf 141303082745864) (lf 778321) (lf 778321)) (node (lf 3375377) (lf 1044925280483049480) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11476787339) (lf 3539291) (lf 738668412133474318) (lf 11476787339)) (node (lf 105015105904807) (lf 7896026204447548293148) (lf 8560199086184591867974) (lf 105015105904807)) (node (lf 1695823) (lf 9298239976024551850036) (lf 1695823) (lf 1695823)) (node (lf 1941613) (lf 1157532866709061658) (lf 1941613) (lf 1941613))) (node (node (lf 99516339626117) (lf 927848736225869854) (lf 738672810179985430) (lf 99516339626117)) (node (lf 3825655833) (lf 7379517371482252951582) (lf 3825655833) (lf 3825655833)) (node (lf 14295916741) (lf 9371864833728054919240) (lf 14295916741) (lf 14295916741)) (node (lf 111225898279995991998988336) (lf 1157540564364312618) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 8117414157133615939732) (lf 7379508356586416799760) (lf 7748380193164053757978) (lf 8117414157133615939732)) (node (lf 12819325103) (lf 9150404808059149271080) (lf 12819325103) (lf 12819325103)) (node (lf 138003407855771) (lf 9371927891819419615318) (lf 138003407855771) (lf 138003407855771)) (node (lf 1135045110511911098) (lf 141303217045614) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 57727112241189) (lf 8855256894083166552088) (lf 9224137740059081523238) (lf 57727112241189)) (node (lf 127008023109831) (lf 9298086849239174463532) (lf 127008023109831) (lf 127008023109831)) (node (lf 1810593) (lf 1157516373229092878) (lf 1810593) (lf 1810593)) (node (lf 3440925) (lf 909820588183601160) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13758734481) (lf 3309933) (lf 8707628892800135020558) (lf 13758734481)) (node (lf 3288719401) (lf 7822338307344378200092) (lf 1071965570885075014) (lf 3288719401)) (node (lf 131405532717255) (lf 7896161326730020814902) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104396091565) (lf 141297579900954) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 3691241495) (lf 1144052856904466556) (lf 9224137731262988501014) (lf 3691241495)) (node (lf 16711622809) (lf 9297996769550045495326) (lf 16711622809) (lf 16711622809)) (node (lf 122609976631447) (lf 9150666034429723279432) (lf 122609976631447) (lf 122609976631447)) (node (lf 16711852213) (lf 1044942876494856260) (lf 16711852213) (lf 16711852213))) (node (node (lf 122606218043535) (lf 8043699229632225706000) (lf 8707745992987516633114) (lf 122606218043535)) (node (lf 96718788214909369626001440) (lf 8855355982071061905448) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369885) (lf 9372081032898448162936) (lf 8389369885) (lf 8389369885)) (node (lf 69826975227999) (lf 1125977980355592200) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1044936280432255140) (lf 8855401009271242670104) (lf 909818392113397798) (lf 1044936280432255140)) (node (lf 119310502125765) (lf 9372080991117006307372) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638241477) (lf 88520216461326) (lf 15638241477) (lf 15638241477)) (node (lf 3424553) (lf 1044943972181000200) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1351813) (lf 3473729) (lf 1071986461069115400) (lf 1351813)) (node (lf 11068532865974057410602) (lf 8855148809891132719132) (lf 8560181056392919564330) (lf 11068532865974057410602)) (node (lf 8634058124478226456770) (lf 7600977388355065577518) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1621361844068098120) (lf 1157516373765963798) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 113811198713999) (lf 3506553) (lf 9224317870850037137422) (lf 113811198713999)) (node (lf 12483739828) (lf 6715371534432717832222) (lf 12483739828) (lf 12483739828)) (node (lf 5436416017) (lf 8043699252721969889338) (lf 5436416017) (lf 5436416017)) (node (lf 13503584177088541343790) (lf 1125990077601628196) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 32437673631771) (lf 9150287701274697891856) (lf 8560235088593331830806) (lf 32437673631771)) (node (lf 9224227824150619963546) (lf 9298122870339612098590) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16711885013) (lf 9372026965513663807564) (lf 16711885013) (lf 16711885013)) (node (lf 13798732086666477617206) (lf 1157562556476244038) (lf 13798732086666477617206) (lf 13798732086666477617206))) (node (node (lf 160532187643941) (lf 7895909108658213191704) (lf 1062934182374506522) (lf 160532187643941)) (node (lf 1728707) (lf 9372062974519473537064) (lf 1728707) (lf 1728707)) (node (lf 8523603999) (lf 141298384551944) (lf 8523603999) (lf 8523603999)) (node (lf 3187075) (lf 909811792090447880) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1677860873) (lf 3293515) (lf 6051225688587089690638) (lf 1677860873)) (node (lf 26941189349415) (lf 7379481341585722294300) (lf 8781541999571487998020) (lf 26941189349415)) (node (lf 14027432139) (lf 8855419035764380090414) (lf 14027432139) (lf 14027432139)) (node (lf 9150666052578913616040) (lf 1157555956185153558) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 936845490254913678) (lf 3506559) (lf 7305604289999667413014) (lf 936845490254913678)) (node (lf 12148056213) (lf 7379481342685233922078) (lf 12148056213) (lf 12148056213)) (node (lf 981902380739748034) (lf 9150566947541339553850) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 9372026984762366017742) (lf 1157555957258895398) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 981886983952621706) (lf 7527046280379342618640) (lf 7305649328194964455450) (lf 981886983952621706)) (node (lf 12685058205) (lf 6862972514117985091624) (lf 12685058205) (lf 12685058205)) (node (lf 104576584825608357357895706) (lf 9372026966613175435342) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8523833403) (lf 1157554862176436328) (lf 8523833403) (lf 8523833403))) (node (node (lf 3154452519) (lf 8855193843688383250456) (lf 8707755005684329529380) (lf 3154452519)) (node (lf 8412670172896167502018) (lf 9298059827641410191404) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1056857) (lf 17247944712) (lf 1056857) (lf 1056857)) (node (lf 3490065) (lf 765703198936973320) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13624500363) (lf 3440993) (lf 7305658328797149446158) (lf 13624500363)) (node (lf 131403384971407) (lf 7527109337371195686940) (lf 9224281872839343685702) (lf 131403384971407)) (node (lf 52232104534031) (lf 8855274924974350483510) (lf 52232104534031) (lf 52232104534031)) (node (lf 68726792233005) (lf 1157536165243994138) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 810733705035423876) (lf 981891933633462330) (lf 7305658333195195957270) (lf 810733705035423876)) (node (lf 8120639541) (lf 8855256897381701435422) (lf 8120639541) (lf 8120639541)) (node (lf 14832804037) (lf 9298086864632337252424) (lf 14832804037) (lf 14832804037)) (node (lf 132507192107217) (lf 1157554858015686698) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 52228882915351) (lf 7527109330774125920272) (lf 747682208457998362) (lf 52228882915351)) (node (lf 12819292319) (lf 8855274917277769089064) (lf 12819292319) (lf 12819292319)) (node (lf 9224371956933029675162) (lf 9298276023513268551766) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14020102025499227553852) (lf 141304022384758) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 57727112224777) (lf 7379535382582227583000) (lf 8707745999584586399782) (lf 57727112224777)) (node (lf 1035945575462789314) (lf 8043744281021662281772) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 2105553) (lf 1157532865903755278) (lf 2105553) (lf 2105553)) (node (lf 3408159) (lf 1071950177184858120) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13758734493) (lf 3309935) (lf 7305793436785970806798) (lf 13758734493)) (node (lf 7583703085) (lf 9298077833243826683932) (lf 8781596046065551425610) (lf 7583703085)) (node (lf 131406606491847) (lf 9150548930943806783542) (lf 131406606491847) (lf 131406606491847)) (node (lf 130307497500845) (lf 1157516374705487908) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 118209782210711) (lf 7379382255796850196496) (lf 8560172038198548529174) (lf 118209782210711)) (node (lf 34638576050203) (lf 7896107270340352737310) (lf 34638576050203) (lf 34638576050203)) (node (lf 999917878962176150) (lf 9372062992111659581512) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 15369674933) (lf 1157555959272161348) (lf 15369674933) (lf 15369674933))) (node (node (lf 8191210140627843104910) (lf 7896134284241535614992) (lf 7453376403172240179226) (lf 8191210140627843104910)) (node (lf 1564833) (lf 7896134297435675148328) (lf 1564833) (lf 1564833)) (node (lf 14832853149) (lf 88520619204628) (lf 14832853149) (lf 14832853149)) (node (lf 140204578824415) (lf 747680004065902600) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 163830319906859) (lf 9150666008041444212760) (lf 8781596026274342125606) (lf 163830319906859)) (node (lf 128107132035269) (lf 7896026214343152943150) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676901) (lf 725162013311025172) (lf 15906676901) (lf 15906676901)) (node (lf 3309867) (lf 1126008766681628680) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 13221798021) (lf 3178821) (lf 137447141720072) (lf 13221798021)) (node (lf 130304007577771) (lf 6862945485923151052828) (lf 9224263843047671382058) (lf 130304007577771)) (node (lf 8634058124478159274122) (lf 7896134300734210031662) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132506789404873) (lf 1157532866440626198) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 783713206245908618) (lf 3375485) (lf 1062927585304739854) (lf 783713206245908618)) (node (lf 1482805) (lf 8043537107742221467678) (lf 1482805) (lf 1482805)) (node (lf 16174948559) (lf 7896134307331279798330) (lf 16174948559) (lf 16174948559)) (node (lf 132507192058063) (lf 882796797234806822) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1270064576834273307) (lf 6346391609265000529936) (lf 9224317875248083648534) (lf 1270064576834273307)) (node (lf 8389107771) (lf 9298140884738121613342) (lf 8389107771) (lf 8389107771)) (node (lf 16711884953) (lf 7896161339924160348238) (lf 16711884953) (lf 16711884953)) (node (lf 13872528070709319761976) (lf 1157554860163170378) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 125905692598437) (lf 6420178589958019465240) (lf 1125984577426210842) (lf 125905692598437)) (node (lf 1459212463857270853) (lf 7600842279266732589100) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967070879) (lf 141300398063624) (lf 14967070879) (lf 14967070879)) (node (lf 3350935) (lf 1071941381091704840) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40133852274697) (lf 3490125) (lf 7748326143371455447054) (lf 40133852274697)) (node (lf 61026049810447) (lf 8855220867485170778140) (lf 8707809066472044118084) (lf 61026049810447)) (node (lf 130306960629963) (lf 9298239972726016966702) (lf 130306960629963) (lf 130306960629963)) (node (lf 15906726059) (lf 1157562553255018518) (lf 15906726059) (lf 15906726059))) (node (node (lf 46732801155093) (lf 981891930814890000) (lf 693636813906198550) (lf 46732801155093)) (node (lf 12416639143) (lf 8855220868584682405918) (lf 12416639143) (lf 12416639143)) (node (lf 1744981) (lf 9298239979323086733370) (lf 1744981) (lf 1744981)) (node (lf 9372026984762097385646) (lf 1157562554328760358) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10478164982626875818004) (lf 9371720687753653223440) (lf 8707601877799440515098) (lf 10478164982626875818004)) (node (lf 4228341807) (lf 8855220874082240544808) (lf 4228341807) (lf 4228341807)) (node (lf 138003542139083) (lf 9298122900026426048596) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067163867) (lf 141302814392424) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 127005875314855) (lf 6715398552731947221016) (lf 8781596025174830497828) (lf 127005875314855)) (node (lf 8412670172895966150788) (lf 8043699245025388494892) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1827037) (lf 1157506477624295438) (lf 1827037) (lf 1827037)) (node (lf 3408153) (lf 945847186716147720) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11611119755) (lf 3539297) (lf 8781397854696597929998) (lf 11611119755)) (node (lf 7010555477762724118670) (lf 8855274910680699322396) (lf 945864781318471750) (lf 7010555477762724118670)) (node (lf 100949364644900102929432590) (lf 9298059833138968330294) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1639378441399271468) (lf 1157552657918656538) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 954862087519248516) (lf 1117004870861127756) (lf 747680009434742806) (lf 954862087519248516)) (node (lf 12416639157) (lf 7379535385880762466334) (lf 12416639157) (lf 12416639157)) (node (lf 65426781003847) (lf 8855401035659521736776) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445818464107209818288) (lf 141298653642794) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 86441664234464075638292494) (lf 9371783738148436525072) (lf 7748398207562563272730) (lf 86441664234464075638292494)) (node (lf 17114325151) (lf 7600959370658021179432) (lf 17114325151) (lf 17114325151)) (node (lf 6241869909) (lf 9298239996915272777818) (lf 6241869909) (lf 6241869909)) (node (lf 16980599021) (lf 747675606019325960) (lf 16980599021) (lf 16980599021))) (node (node (lf 128104447402149) (lf 8043681219631762702360) (lf 7748524314949199642662) (lf 128104447402149)) (node (lf 40136939708425) (lf 9371909854331165917228) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925349) (lf 1157536164438687758) (lf 1925349) (lf 1925349)) (node (lf 3195173) (lf 909834881834975240) (lf 3195173) (lf 3195173)))) (node (node (node (lf 918828892453732490) (lf 3441009) (lf 7453376396575170412558) (lf 918828892453732490)) (node (lf 11879702701) (lf 7896161312436369653788) (lf 8781713156148537688168) (lf 11879702701)) (node (lf 8781650092566125297862) (lf 9150666024534118629430) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8855504637150434525356) (lf 1157532867380150308) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 117659959230615) (lf 9371630615761105649680) (lf 7453376400973216923670) (lf 117659959230615)) (node (lf 12685107371) (lf 8043699237328807100446) (lf 12685107371) (lf 12685107371)) (node (lf 8120901719) (lf 9371873843126332932172) (lf 8120901719) (lf 8120901719)) (node (lf 136354744402100) (lf 909835987185123398) (lf 136354744402100) (lf 136354744402100))) (node (node (lf 270365) (lf 9371909838938003128336) (lf 891797396534116378) (lf 270365)) (node (lf 1548449) (lf 7896161319033439420456) (lf 1548449) (lf 1548449)) (node (lf 16980353229) (lf 141303216980001) (lf 16980353229) (lf 16980353229)) (node (lf 1153061709118423230) (lf 909809593067159560) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 129204361732267) (lf 6198817663272125448220) (lf 8781695105466144456742) (lf 129204361732267)) (node (lf 1044953874766045380) (lf 7527109347266800336942) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 16040927463) (lf 891801246838079508) (lf 16040927463) (lf 16040927463)) (node (lf 3506477) (lf 1071967769371164680) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 581641) (lf 3342661) (lf 6272568603073497448462) (lf 581641)) (node (lf 15906218155) (lf 6862963500321660567580) (lf 945849388155682858) (lf 15906218155)) (node (lf 59929625469003) (lf 9298086850338686091310) (lf 59929625469003) (lf 59929625469003)) (node (lf 136905372803241) (lf 1157536164975558678) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 927837191354310794) (lf 3473789) (lf 7748308132271480815636) (lf 927837191354310794)) (node (lf 12416622741) (lf 7379472335485979164702) (lf 12416622741) (lf 12416622741)) (node (lf 14027432081) (lf 9371873833230728282170) (lf 14027432081) (lf 14027432081)) (node (lf 132507191861423) (lf 909818394999078950) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 102814874558603) (lf 8043492064049366286352) (lf 1062931983351250966) (lf 102814874558603)) (node (lf 4094009373) (lf 9372026940224896368670) (lf 4094009373) (lf 4094009373)) (node (lf 51133398212635) (lf 9298122896727891165262) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056315) (lf 1126010968322555978) (lf 2056315) (lf 2056315))) (node (node (lf 99517413499013) (lf 7895918115857467949080) (lf 8781397866791225835556) (lf 99517413499013)) (node (lf 117111747322053) (lf 9371765739143089799212) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587343) (lf 141300800765960) (lf 17114587343) (lf 17114587343)) (node (lf 3514795) (lf 882795691481792520) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1269899) (lf 3424597) (lf 7305649321597894688782) (lf 1269899)) (node (lf 97318524510351) (lf 7527082315773431414812) (lf 8781695121958818873412) (lf 97318524510351)) (node (lf 15906513101) (lf 9372080992216517935150) (lf 15906513101) (lf 15906513101)) (node (lf 16846250187) (lf 1157516374034399258) (lf 16846250187) (lf 16846250187))) (node (node (lf 117108525703317) (lf 878297595452440606) (lf 7305649325995941199894) (lf 117108525703317)) (node (lf 12819292311) (lf 6862999530218191224862) (lf 12819292311) (lf 12819292311)) (node (lf 119311307530437) (lf 7600977402648716738632) (lf 119311307530437) (lf 119311307530437)) (node (lf 62129856946257) (lf 1157533967294447658) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 103914386186389) (lf 8043564121643404345360) (lf 6272640667264605274138) (lf 103914386186389)) (node (lf 4228243487) (lf 7379508369780556333096) (lf 4228243487) (lf 4228243487)) (node (lf 122610245066907) (lf 9372081013107238862932) (lf 122610245066907) (lf 122610245066907)) (node (lf 138004481663163) (lf 141303082827884) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 126456052383911) (lf 7379508360984463310872) (lf 1125990074984349732) (lf 126456052383911)) (node (lf 1468220762757857351) (lf 9371864818334892130348) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1826977) (lf 1157509776159227918) (lf 1826977) (lf 1826977)) (node (lf 3522841) (lf 91267384262664) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11611021445) (lf 3342697) (lf 7305676343195658960910) (lf 11611021445)) (node (lf 8781505959783715618958) (lf 7822320292945868685340) (lf 9224416980828165046342) (lf 8781505959783715618958)) (node (lf 131405666967751) (lf 9371864823832450269238) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104127639725) (lf 1157555956453589018) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 47830836387863) (lf 981902379597906006) (lf 7453250300183650320406) (lf 47830836387863)) (node (lf 12416622761) (lf 7896044219945569435678) (lf 12416622761) (lf 12416622761)) (node (lf 119311441748167) (lf 8855419050058031251528) (lf 119311441748167) (lf 119311441748167)) (node (lf 974931) (lf 1157533969039278148) (lf 974931) (lf 974931))) (node (node (lf 87421577519247) (lf 8043681215233716191248) (lf 765696606967513114) (lf 87421577519247)) (node (lf 499769) (lf 8855337967672552390696) (lf 499769) (lf 499769)) (node (lf 8389369941) (lf 9372081016405773746266) (lf 8389369941) (lf 8389369941)) (node (lf 9445872513899808129212) (lf 909805195020582920) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8560118009301034123428) (lf 9371864807339775852568) (lf 891803993603883046) (lf 8560118009301034123428)) (node (lf 99135754527527676485877828) (lf 9298239971626505338924) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925315) (lf 1157552657113350158) (lf 1925315) (lf 1925315)) (node (lf 3162407) (lf 1071964470836232200) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2080514063) (lf 3539313) (lf 9224263827654508593166) (lf 2080514063)) (node (lf 11879686313) (lf 9371909845535072895004) (lf 11879686313) (lf 11879686313)) (node (lf 8781650092566125265038) (lf 9372080996614564446262) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1957999) (lf 1157536165915082788) (lf 1957999) (lf 1957999))) (node (node (lf 84628054252200188107210772) (lf 6862891436130552741904) (lf 891795197510860822) (lf 84628054252200188107210772)) (node (lf 12819325099) (lf 8043708244528061857822) (lf 12819325099) (lf 12819325099)) (node (lf 8120901705) (lf 9150548943038434689100) (lf 8120901705) (lf 8120901705)) (node (lf 8121147479) (lf 1044943976006484038) (lf 8121147479) (lf 8121147479))) (node (node (lf 1319069) (lf 9372026932528314974224) (lf 8560235090792355086362) (lf 1319069)) (node (lf 2105529) (lf 9371909852132142661672) (lf 2105529) (lf 2105529)) (node (lf 6376087631) (lf 88520618311688) (lf 6376087631) (lf 6376087631)) (node (lf 1056895) (lf 1071939182068416520) (lf 1056895) (lf 1056895))) (node (node (lf 837765199746654346) (lf 6715326497336932417564) (lf 1062940779444273190) (lf 837765199746654346)) (node (lf 181424653697099) (lf 8855274920576303972398) (lf 181424653697099) (lf 181424653697099)) (node (lf 16040911015) (lf 1157552657516003348) (lf 16040911015) (lf 16040911015)) (node (lf 3359031) (lf 1062964968028782600) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 1597579) (lf 3375425) (lf 1071984262045827080) (lf 1597579)) (node (lf 1417261) (lf 7822131141761518780444) (lf 882798993372381226) (lf 1417261)) (node (lf 113813212455051) (lf 8855337970971087274030) (lf 113813212455051) (lf 113813212455051)) (node (lf 66528037642281) (lf 1157509776696098838) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5301985295) (lf 3424633) (lf 8707809036785230168078) (lf 5301985295)) (node (lf 16174686353) (lf 9372026939125384740892) (lf 16174686353) (lf 16174686353)) (node (lf 7583965261) (lf 9150485882748046737466) (lf 7583965261) (lf 7583965261)) (node (lf 1648386740367253582) (lf 1071946882073083940) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 972878685320454294) (lf 7895909104260166680592) (lf 8781559988681230073878) (lf 972878685320454294)) (node (lf 16845856939) (lf 8043735266125826129950) (lf 16845856939) (lf 16845856939)) (node (lf 16711885015) (lf 9371927886321861476428) (lf 16711885015) (lf 16711885015)) (node (lf 8523800663) (lf 108862456643654) (lf 8523800663) (lf 8523800663))) (node (node (lf 1315079681447624741) (lf 6715317487938654404632) (lf 8707908122574102265882) (lf 1315079681447624741)) (node (lf 1614019) (lf 9298239969427482083368) (lf 1614019) (lf 1614019)) (node (lf 6376054815) (lf 90170758299656) (lf 6376054815) (lf 6376054815)) (node (lf 2105597) (lf 765696601867108360) (lf 2105597) (lf 2105597)))) (node (node (node (lf 581655) (lf 3162443) (lf 8707538820807587446798) (lf 581655)) (node (lf 15906349229) (lf 9371720694350722990108) (lf 7748524331441874059332) (lf 15906349229)) (node (lf 12249124504285802504260) (lf 9150548926545760272430) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 8855486620552901755048) (lf 1062938032812687382) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11879456911) (lf 3408255) (lf 6125012669280108625942) (lf 11879456911)) (node (lf 12148056213) (lf 6641611579735509680158) (lf 12148056213) (lf 12148056213)) (node (lf 5839167571) (lf 9298122885732774887482) (lf 5839167571) (lf 5839167571)) (node (lf 140203773452463) (lf 1157552658723962918) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 981871590655615114) (lf 8855193839290336739344) (lf 6125057707475405668378) (lf 981871590655615114)) (node (lf 12685107357) (lf 8043555127638289121320) (lf 12685107357) (lf 12685107357)) (node (lf 67626072694811) (lf 9371927887421373104206) (lf 67626072694811) (lf 67626072694811)) (node (lf 8389615675) (lf 1157555960211685458) (lf 8389615675) (lf 8389615675))) (node (node (lf 1026919682631049348) (lf 6715371531134182948888) (lf 7453376408669798318116) (lf 1026919682631049348)) (node (lf 117111747289221) (lf 7527172396562072010796) (lf 117111747289221) (lf 117111747289221)) (node (lf 761945) (lf 130852689133576) (lf 761945) (lf 761945)) (node (lf 3408145) (lf 1071946878649925640) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13624270987) (lf 3318163) (lf 9224110705267177717774) (lf 13624270987)) (node (lf 96218744414351) (lf 8043600157037493141532) (lf 8707773038774536716358) (lf 96218744414351)) (node (lf 44535523139655) (lf 9372026952319524274228) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727060930637) (lf 891801247240732698) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 117108525670533) (lf 981891931754414110) (lf 9224110709665224228886) (lf 117108525670533)) (node (lf 8120639543) (lf 7600878300367170224158) (lf 8120639543) (lf 8120639543)) (node (lf 117112149942421) (lf 7896134315027861192776) (lf 117112149942421) (lf 117112149942421)) (node (lf 111225898279995991730552880) (lf 1044928582843695146) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1302559) (lf 9150404794865009737744) (lf 8560036932408750424090) (lf 1302559)) (node (lf 12819325087) (lf 9371765736944066543656) (lf 12819325087) (lf 12819325087)) (node (lf 138003407790235) (lf 9150666042126304673878) (lf 138003407790235) (lf 138003407790235)) (node (lf 1144052309766652090) (lf 1126030759531855982) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 57727112241161) (lf 9150404799263056248856) (lf 7305793449980110340134) (lf 57727112241161)) (node (lf 8486466157489772093634) (lf 9371873825534146887724) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1777873) (lf 765700456868823054) (lf 1777873) (lf 1777873)) (node (lf 3473693) (lf 945849385739436040) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11611119749) (lf 3342701) (lf 8781415869095107444750) (lf 11611119749)) (node (lf 3288719377) (lf 7896125283639350624284) (lf 9224444002425929318470) (lf 3288719377)) (node (lf 113813078204559) (lf 9371900852629469298742) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507057627309) (lf 1125988427864424474) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5838725143) (lf 5756068777307456864272) (lf 7305793441184017317910) (lf 5838725143)) (node (lf 1531963) (lf 9371783745845017919518) (lf 1531963) (lf 1531963)) (node (lf 118211661586583) (lf 9298239987019668127816) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980418773) (lf 1157552660737228868) (lf 16980418773) (lf 16980418773))) (node (node (lf 7010483411371519295630) (lf 8855355968876922372112) (lf 8781532969282489057306) (lf 7010483411371519295630)) (node (lf 1564861) (lf 9150503887250951602216) (lf 1564861) (lf 1564861)) (node (lf 14832853205) (lf 17247248392) (lf 14832853205) (lf 14832853205)) (node (lf 69826975227967) (lf 675621309442588680) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1400875) (lf 9298122867041077215256) (lf 9224281855247157641254) (lf 1400875)) (node (lf 128106595147973) (lf 7379508373079091216430) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241445) (lf 141296774594574) (lf 15638241445) (lf 15638241445)) (node (lf 3162411) (lf 1062958370958917640) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1613957) (lf 3506497) (lf 129750291808264) (lf 1613957)) (node (lf 11068532865974057410596) (lf 9150296715071022415900) (lf 8707755008982864412714) (lf 11068532865974057410596)) (node (lf 8043708269824413548682) (lf 8855355985369596788782) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1621357445551554600) (lf 765700457405693974) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 113810124955787) (lf 3539321) (lf 8707908115977032499214) (lf 113810124955787)) (node (lf 1491124) (lf 6862945487022662680606) (lf 1491124) (lf 1491124)) (node (lf 7583965201) (lf 8855355991966666555450) (lf 7583965201) (lf 7583965201)) (node (lf 1648386740299874350) (lf 1157562554194542628) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 50029859676187) (lf 9297861653864642740240) (lf 8707809041183276679190) (lf 50029859676187)) (node (lf 4094124085) (lf 9371909846634584522782) (lf 4094124085) (lf 4094124085)) (node (lf 14564368537) (lf 9298276018015710412876) (lf 14564368537) (lf 14564368537)) (node (lf 2039929) (lf 1157540566511796298) (lf 2039929) (lf 2039929))) (node (node (lf 160532187676709) (lf 8043483061248158040088) (lf 9224434971037418749978) (lf 160532187676709)) (node (lf 1613893) (lf 9372080988917983051816) (lf 1613893) (lf 1613893)) (node (lf 14967070935) (lf 93469293232136) (lf 14967070935) (lf 14967070935)) (node (lf 3219847) (lf 945840589646282760) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2751602697) (lf 3342667) (lf 6272586617472006963214) (lf 2751602697)) (node (lf 34637770743847) (lf 7600842270470639566876) (lf 891820486278299716) (lf 34637770743847)) (node (lf 121509793849541) (lf 9298140893534214635566) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040960235) (lf 88520753332246) (lf 16040960235) (lf 16040960235))) (node (node (lf 1220629) (lf 3539327) (lf 7453178242589612261398) (lf 1220629)) (node (lf 1499191) (lf 7600842271570151194654) (lf 1499191) (lf 1499191)) (node (lf 117661972979906) (lf 9298140900131284402234) (lf 117661972979906) (lf 117661972979906)) (node (lf 9372026984762366017710) (lf 91270270599206) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1286173) (lf 7895981161854204739600) (lf 7453223280784909303834) (lf 1286173)) (node (lf 16980091061) (lf 7379481348182792060968) (lf 16980091061) (lf 16980091061)) (node (lf 121510733439179) (lf 9298276019115222040654) (lf 121510733439179) (lf 121510733439179)) (node (lf 69827243499579) (lf 1071984265468428392) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1324087980348211239) (lf 7379472332187444281368) (lf 8781541981979301953572) (lf 1324087980348211239)) (node (lf 7822338331541218279556) (lf 9371846803936382615596) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 729121) (lf 137449758998536) (lf 729121) (lf 729121)) (node (lf 3522833) (lf 882796790993436680) (lf 3522833) (lf 3522833)))) (node (node (node (lf 10537279627) (lf 3473761) (lf 7453232281387094294542) (lf 10537279627)) (node (lf 105015105872015) (lf 7600896313666168111132) (lf 8560235114981610897478) (lf 105015105872015)) (node (lf 61028197556239) (lf 9371783759039157452854) (lf 61028197556239) (lf 61028197556239)) (node (lf 1639378441600868428) (lf 945844442769276954) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 954848893111279748) (lf 927851487487967304) (lf 7453232285785140805654) (lf 954848893111279748)) (node (lf 3825541145) (lf 9150404802561591132190) (lf 3825541145) (lf 3825541145)) (node (lf 14295802005) (lf 9371873840927309676616) (lf 14295802005) (lf 14295802005)) (node (lf 132507192107185) (lf 1071950180607967274) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 34636696870927) (lf 7600896307069098344464) (lf 9224119719063502241818) (lf 34636696870927)) (node (lf 17114325175) (lf 9150422822457658785832) (lf 17114325175) (lf 17114325175)) (node (lf 9224371956933029609626) (lf 9372062999808240975958) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14020102025499227422780) (lf 675618010907656200) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 89464347826477860678582280) (lf 8043618169236979400728) (lf 882796794349125670) (lf 89464347826477860678582280)) (node (lf 1035945575865442498) (lf 8855401020266358947884) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1712289) (lf 891801246435426318) (lf 1712289) (lf 1712289)) (node (lf 3440927) (lf 93466407550984) (lf 3440927) (lf 3440927)))) (node (node (node (lf 774704907479498884) (lf 3342703) (lf 7748515294555805351950) (lf 774704907479498884)) (node (lf 3288670225) (lf 9371864809538799108124) (lf 8707908153360427843666) (lf 3288670225)) (node (lf 122609439662223) (lf 9298122883533751631926) (lf 122609439662223) (lf 122609439662223)) (node (lf 139104127393965) (lf 765702107411333156) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 100066162573463) (lf 7600743184681767469072) (lf 8781532967083465801750) (lf 100066162573463)) (node (lf 67624193450011) (lf 8043681222930297585694) (lf 67624193450011) (lf 67624193450011)) (node (lf 999917878962077846) (lf 9372081006510169096264) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 138555109966036) (lf 141300398473284) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 8191210140627843072142) (lf 8043708236831480463376) (lf 7748524308352129875994) (lf 8191210140627843072142)) (node (lf 2105535) (lf 8855364989270316662824) (lf 2105535) (lf 2105535)) (node (lf 14832804045) (lf 88521021857818) (lf 14832804045) (lf 14832804045)) (node (lf 140204578824383) (lf 765694402843820040) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 163831125213227) (lf 9372026936926361485336) (lf 945847189132427302) (lf 163831125213227)) (node (lf 8560262142083443769540) (lf 8855256906177794457646) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1876165) (lf 725164212334313492) (lf 1876165) (lf 1876165)) (node (lf 3326251) (lf 945866977925742600) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 122889) (lf 3195205) (lf 5682272792713718054926) (lf 122889)) (node (lf 11611234469) (lf 7379454319987958022172) (lf 909820591136653354) (lf 11611234469)) (node (lf 1679437) (lf 8043708253324154880046) (lf 1679437) (lf 1679437)) (node (lf 128108608430249) (lf 891801246972297238) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 927828394321764490) (lf 3391869) (lf 1071934784559497230) (lf 927828394321764490)) (node (lf 1387141674337476628) (lf 8855193846986918133790) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 14027448465) (lf 8043708259921224646714) (lf 14027448465) (lf 14027448465)) (node (lf 132507192058031) (lf 1157532867514368038) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1270064576834289691) (lf 6862900443329807499280) (lf 8707908120375079010326) (lf 1270064576834289691)) (node (lf 4094074925) (lf 9371927861033094037534) (lf 4094074925) (lf 4094074925)) (node (lf 1794139) (lf 8043744299713359953998) (lf 1794139) (lf 1794139)) (node (lf 16712016089) (lf 1071967772794011722) (lf 16712016089) (lf 16712016089))) (node (node (lf 99517145063557) (lf 6862900447727854010392) (lf 7231871364596804927524) (lf 99517145063557)) (node (lf 178125984563269) (lf 8855220876281263800364) (lf 178125984563269) (lf 178125984563269)) (node (lf 14967038159) (lf 108862456250376) (lf 14967038159) (lf 14967038159)) (node (lf 3416479) (lf 84670314397704) (lf 3416479) (lf 3416479)))) (node (node (node (lf 40134926016521) (lf 3359055) (lf 8707556835206096961550) (lf 40134926016521)) (node (lf 61026049777679) (lf 9371729701549977747484) (lf 8781596042767016542276) (lf 61026049777679)) (node (lf 14832738507) (lf 9372026949020989390894) (lf 14832738507) (lf 14832738507)) (node (lf 16846282987) (lf 738678859909857306) (lf 16846282987) (lf 16846282987))) (node (node (lf 46732801187861) (lf 878288799225069596) (lf 9224065673668950442006) (lf 46732801187861)) (node (lf 12416639127) (lf 9150368773764572102686) (lf 12416639127) (lf 12416639127)) (node (lf 46734814781461) (lf 9372026955618059157562) (lf 46734814781461) (lf 46734814781461)) (node (lf 9372022478413690945710) (lf 882798996258062378) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10478164998020239958042) (lf 7379481334988652527632) (lf 8781388854094412939290) (lf 10478164998020239958042)) (node (lf 4228341791) (lf 9150368779262130241576) (lf 4228341791) (lf 4228341791)) (node (lf 138003542139035) (lf 9371909876321398472788) (lf 138003542139035) (lf 138003542139035)) (node (lf 139105067163835) (lf 1126027460996972648) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 127005875364007) (lf 7379481339386699038744) (lf 945846089620799524) (lf 127005875364007)) (node (lf 1630279) (lf 8855355984270085161004) (lf 1630279) (lf 1630279)) (node (lf 1827033) (lf 725162012908371982) (lf 1827033) (lf 1827033)) (node (lf 3424537) (lf 1044926379994693640) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13758603403) (lf 3178857) (lf 747675611388231694) (lf 13758603403)) (node (lf 8781505959783715651750) (lf 9150422815860589019164) (lf 9224317901636362715206) (lf 8781505959783715651750)) (node (lf 114912858300615) (lf 9371846809433940754486) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507057873101) (lf 1062938033081122842) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1237015) (lf 1144026468625399884) (lf 9224119716864478986262) (lf 1237015)) (node (lf 12416639145) (lf 7527109338470707314718) (lf 12416639145) (lf 12416639145)) (node (lf 47834326425623) (lf 9150548940839411433544) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445818464106941382832) (lf 1125993376136511530) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 86441664369572614550798358) (lf 7600959357463881646096) (lf 8560054946807259938842) (lf 86441664369572614550798358)) (node (lf 516157) (lf 7822320299542938452008) (lf 516157) (lf 516157)) (node (lf 6241869901) (lf 9372026973210245202010) (lf 6241869901) (lf 6241869901)) (node (lf 16980484317) (lf 765690004797243400) (lf 16980484317) (lf 16980484317))) (node (node (lf 128104984289447) (lf 9298059816646293913624) (lf 8560181054193896308774) (lf 128104984289447)) (node (lf 57729259986953) (lf 8855419034664868462636) (lf 57729259986953) (lf 57729259986953)) (node (lf 1876163) (lf 945844441963970574) (lf 1876163) (lf 1876163)) (node (lf 3227941) (lf 945863679390810120) (lf 3227941) (lf 3227941)))) (node (node (node (lf 918828892453683332) (lf 3457393) (lf 7748524301755060109326) (lf 918828892453683332)) (node (lf 11879702697) (lf 8043735265026314502172) (lf 1062977063327989864) (lf 11879702697)) (node (lf 8191291231262545068174) (lf 9298239977124063477814) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9298240007368015970476) (lf 891802896977936420) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 117659959279767) (lf 5829873768000938803216) (lf 7748524306153106620438) (lf 117659959279767)) (node (lf 12685107355) (lf 8855355976573503766558) (lf 12685107355) (lf 12685107355)) (node (lf 5973401625) (lf 8855392030659290234956) (lf 5973401625) (lf 5973401625)) (node (lf 138553767657652) (lf 1157536168196784198) (lf 138553767657652) (lf 138553767657652))) (node (node (lf 270361) (lf 8855419019271705673744) (lf 9224263834251578359834) (lf 270361)) (node (lf 2105533) (lf 8855401018067335692328) (lf 2105533) (lf 2105533)) (node (lf 14832738461) (lf 17247944737) (lf 14832738461) (lf 14832738461)) (node (lf 9445881521099197104318) (lf 945838390622994440) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 129205167038635) (lf 6346391615862070296604) (lf 1044926380934758438) (lf 129205167038635)) (node (lf 1663051) (lf 7600896323561772761134) (lf 1663051) (lf 1663051)) (node (lf 15638257863) (lf 909815645347594260) (lf 15638257863) (lf 15638257863)) (node (lf 3522861) (lf 111058593857544) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 188431) (lf 3211591) (lf 7231799294908138962958) (lf 188431)) (node (lf 130304007577765) (lf 7527046286976412385308) (lf 9224317886243199926314) (lf 130304007577765)) (node (lf 59928820162629) (lf 9371873826633658515502) (lf 59928820162629) (lf 59928820162629)) (node (lf 132506789159081) (lf 945844442500841494) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10035244966473436872712) (lf 3506557) (lf 7748380189865518874644) (lf 10035244966473436872712)) (node (lf 1515701) (lf 7527046288075924013086) (lf 1515701) (lf 1515701)) (node (lf 16174948553) (lf 8043735281518988918842) (lf 16174948553) (lf 16174948553)) (node (lf 140203773485263) (lf 1157536166049300518) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 120409073885339) (lf 8855148803294062952464) (lf 9224434968838395494422) (lf 120409073885339)) (node (lf 8389107757) (lf 9298275992726942973982) (lf 8389107757) (lf 8389107757)) (node (lf 52232909905995) (lf 9371909873022863589454) (lf 52232909905995) (lf 52232909905995)) (node (lf 8523849851) (lf 1157562556744679498) (lf 8523849851) (lf 8523849851))) (node (node (lf 125906229502117) (lf 8043492068447412797464) (lf 747687706016137252) (lf 125906229502117)) (node (lf 125907840344261) (lf 7379535393577343860780) (lf 125907840344261) (lf 125907840344261)) (node (lf 14966972575) (lf 115459526115336) (lf 14966972575) (lf 14966972575)) (node (lf 3547567) (lf 891802890870751240) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1400971) (lf 3490133) (lf 7453223274187839537166) (lf 1400971)) (node (lf 131403519221931) (lf 8043591149838238384156) (lf 1062957272118689860) (lf 131403519221931)) (node (lf 15906480325) (lf 9371765743541136310324) (lf 15906480325) (lf 15906480325)) (node (lf 16846250155) (lf 765700457674129434) (lf 16846250155) (lf 16846250155))) (node (node (lf 99516071190661) (lf 878304192522305566) (lf 7453223278585886048278) (lf 99516071190661)) (node (lf 12282290327) (lf 7379508364282998194206) (lf 12282290327) (lf 12282290327)) (node (lf 14564368595) (lf 8855355999663247949896) (lf 14564368595) (lf 14564368595)) (node (lf 62129856946225) (lf 909820594022334506) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14832345243) (lf 8855220860888101011472) (lf 7231871359099246788634) (lf 14832345243)) (node (lf 8523341871) (lf 7379517376979811090472) (lf 8523341871) (lf 8523341871)) (node (lf 138003676356811) (lf 8855419057754612645974) (lf 138003676356811) (lf 138003676356811)) (node (lf 1144052860663447770) (lf 1126029660020228204) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 126456052433063) (lf 7379517368183718068248) (lf 7305676356389798494246) (lf 126456052433063)) (node (lf 118211393167559) (lf 7896134299634698403884) (lf 118211393167559) (lf 118211393167559)) (node (lf 1810649) (lf 738678859104550926) (lf 1810649) (lf 1810649)) (node (lf 3293467) (lf 1125991174495322120) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13758505093) (lf 3178861) (lf 7453250295785603809294) (lf 13758505093)) (node (lf 8781505959233624260750) (lf 7896107269240841109532) (lf 8781713137456840015942) (lf 8781505959233624260750)) (node (lf 114912858267791) (lf 7896134305132256542774) (lf 114912858267791) (lf 114912858267791)) (node (lf 130307900154029) (lf 84670314455066) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3691192343) (lf 1144034165206794330) (lf 7748398205363540017174) (lf 3691192343)) (node (lf 12416622745) (lf 8043618172535514284062) (lf 12416622745) (lf 12416622745)) (node (lf 119311441748119) (lf 9150566955237920948296) (lf 119311441748119) (lf 119311441748119)) (node (lf 1007699) (lf 909834887673495620) (lf 1007699) (lf 1007699))) (node (node (lf 105014032031887) (lf 9150485859658302554128) (lf 7305793443383040573466) (lf 105014032031887)) (node (lf 499761) (lf 9150485872852442087464) (lf 499761) (lf 499761)) (node (lf 6241820701) (lf 9298276037806919712880) (lf 6241820701) (lf 6241820701)) (node (lf 2089087) (lf 945833992576417800) (lf 2089087) (lf 2089087))) (node (node (lf 1044931881915957412) (lf 7896134288639582126104) (lf 9224263840848648126502) (lf 1044931881915957412)) (node (lf 99135754527527676485877768) (lf 9372026947921477763116) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 128658297356482) (lf 1157554856136638478) (lf 128658297356482) (lf 128658297356482)) (node (lf 3211559) (lf 107760058925064) (lf 3211559) (lf 3211559)))) (node (node (node (lf 25840603766799) (lf 3211639) (lf 7748542316153569624078) (lf 25840603766799)) (node (lf 11879686289) (lf 8855419025868775440412) (lf 11879686289) (lf 11879686289)) (node (lf 8781650092016033906830) (lf 7527172404258653405242) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826572574799) (lf 1157540563961659428) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 84628054252200188107210760) (lf 7379400270195359711248) (lf 9224263832052555104278) (lf 84628054252200188107210760)) (node (lf 12819325083) (lf 8855364983772758523934) (lf 12819325083) (lf 12819325083)) (node (lf 5973286937) (lf 9298122895628379537484) (lf 5973286937) (lf 5973286937)) (node (lf 8121147447) (lf 1157552660871446598) (lf 8121147447) (lf 8121147447))) (node (node (lf 1319065) (lf 9298275985030361579536) (lf 8707809043382299934746) (lf 1319065)) (node (lf 1450145) (lf 8855419032465845207080) (lf 1450145) (lf 1450145)) (node (lf 8523604059) (lf 82465586855944) (lf 8523604059) (lf 8523604059)) (node (lf 1056893) (lf 82471291109384) (lf 1056893) (lf 1056893))) (node (node (lf 1053944579064430763) (lf 6862900449926877265948) (lf 9224434977634488516646) (lf 1053944579064430763)) (node (lf 181425459003467) (lf 9150422825756193669166) (lf 181425459003467) (lf 181425459003467)) (node (lf 15503777959) (lf 1157554856539291668) (lf 15503777959) (lf 15503777959)) (node (lf 3359035) (lf 1071972167417741320) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 13020250244) (lf 3408193) (lf 127551268519944) (lf 13020250244)) (node (lf 59926403964965) (lf 7895918118056491204636) (lf 7453376411968333201450) (lf 59926403964965)) (node (lf 129207314800843) (lf 9150485876150976970798) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129453998121) (lf 738678859641421846) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 43433863667727) (lf 3449251) (lf 8781596013080202592270) (lf 43433863667727)) (node (lf 12550856885) (lf 9372062967922403770396) (lf 12550856885) (lf 12550856885)) (node (lf 5436448785) (lf 9298059835337991585850) (lf 5436448785) (lf 5436448785)) (node (lf 1648386740367253550) (lf 1157555957124677668) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 972878685320454292) (lf 8043483056850111528976) (lf 909809596020375574) (lf 972878685320454292)) (node (lf 16845856923) (lf 8043744273325080887326) (lf 16845856923) (lf 16845856923)) (node (lf 14564384921) (lf 9150666036628746534988) (lf 14564384921) (lf 14564384921)) (node (lf 8523800631) (lf 141300532691014) (lf 8523800631) (lf 8523800631))) (node (node (lf 1315079681447624741) (lf 6862891440528599253016) (lf 1044919783864991770) (lf 1315079681447624741)) (node (lf 1630403) (lf 9372026945722454507560) (lf 1630403) (lf 1630403)) (node (lf 8523604047) (lf 141298250317832) (lf 8523604047) (lf 8523604047)) (node (lf 2105593) (lf 882790193923571720) (lf 2105593) (lf 2105593)))) (node (node (node (lf 581671) (lf 3195211) (lf 675618017350172686) (lf 581671)) (node (lf 8707709976289488486564) (lf 6715398554930970476572) (lf 8560181070686570725444) (lf 8707709976289488486564)) (node (lf 114912724082885) (lf 9298122879135705120814) (lf 114912724082885) (lf 114912724082885)) (node (lf 9150634525732254580904) (lf 1157554856673509398) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 14026940559) (lf 3441023) (lf 6272586621870053474326) (lf 14026940559)) (node (lf 1482917) (lf 6715398556030482104350) (lf 1482917) (lf 1482917)) (node (lf 6107603027) (lf 9371909862027747311674) (lf 6107603027) (lf 6107603027)) (node (lf 131407143362735) (lf 1157554857747251238) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 981886983952629915) (lf 9150341744470226436112) (lf 6272631660065350516762) (lf 981886983952629915)) (node (lf 16980091067) (lf 8855211866882985787432) (lf 16980091067) (lf 16980091067)) (node (lf 67626072629275) (lf 9150666037728258162766) (lf 67626072629275) (lf 67626072629275)) (node (lf 68727731871803) (lf 141301337997394) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1368103) (lf 7379454317788934766616) (lf 7748524313849688014884) (lf 1368103)) (node (lf 125907840311429) (lf 8855337969871575646252) (lf 125907840311429) (lf 125907840311429)) (node (lf 761937) (lf 141303216979976) (lf 761937) (lf 761937)) (node (lf 3440913) (lf 90167872618504) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11476885643) (lf 3375457) (lf 6272640660667535507470) (lf 11476885643)) (node (lf 131403384971431) (lf 9371765730346996776988) (lf 8781560015069509140550) (lf 131403384971431)) (node (lf 61028197556295) (lf 9372080995515052818484) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727060930605) (lf 1157533966220705818) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 117110136348821) (lf 1080971123556745246) (lf 6272640665065582018582) (lf 117110136348821)) (node (lf 3825639465) (lf 7896026205547059920926) (lf 3825639465) (lf 3825639465)) (node (lf 14295916693) (lf 8855365006862502707272) (lf 14295916693) (lf 14295916693)) (node (lf 111225898279994892218925104) (lf 1157552658992398378) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 17044242358287) (lf 9371765723749927010320) (lf 8707610884998695272474) (lf 17044242358287)) (node (lf 17114325179) (lf 7379535391378320605224) (lf 17114325179) (lf 17114325179)) (node (lf 9224371956933029675210) (lf 9298239994716249522262) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2072701) (lf 1157562559160598638) (lf 2072701) (lf 2072701))) (node (node (lf 57727649128485) (lf 9297978751853001097240) (lf 7748515307749944885286) (lf 57727649128485)) (node (lf 963883583378350274) (lf 7896161321232462676012) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 2105561) (lf 1157518572252381198) (lf 2105561) (lf 2105561)) (node (lf 3490077) (lf 1044928579017981960) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13758603397) (lf 3162479) (lf 765690009897746446) (lf 13758603397)) (node (lf 7583703087) (lf 8043699236229295472668) (lf 1126008766682021958) (lf 7583703087)) (node (lf 122609439694991) (lf 8043744286519220420662) (lf 122609439694991) (lf 122609439694991)) (node (lf 139104127590605) (lf 1157562553523453978) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 47832447049751) (lf 6346364587667236257808) (lf 7453367393773962166294) (lf 47832447049751)) (node (lf 33539064422427) (lf 7600959365160463040542) (lf 33539064422427) (lf 33539064422427)) (node (lf 999917878962176198) (lf 9372026963314640552008) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 16980418741) (lf 1157554859760517188) (lf 16980418741) (lf 16980418741))) (node (node (lf 8191075032088930599054) (lf 9298077826646756917264) (lf 882790197279359002) (lf 8191075032088930599054)) (node (lf 1564857) (lf 9298077839840896450600) (lf 1564857) (lf 1564857)) (node (lf 14832853197) (lf 10805583880) (lf 14832853197) (lf 14832853197)) (node (lf 115457138711704186634616894) (lf 81371779465224) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 32438747504683) (lf 9371909843336049639448) (lf 8560235097389424853030) (lf 32438747504683)) (node (lf 128107132035271) (lf 7600878309163263246382) (lf 128107132035271) (lf 128107132035271)) (node (lf 1941733) (lf 1125988427059118094) (lf 1941733) (lf 1941733)) (node (lf 3195179) (lf 1071965570347876360) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 11074183301) (lf 3522881) (lf 1126029657402867720) (lf 11074183301)) (node (lf 97318390292645) (lf 9297870667660967264284) (lf 8781541985277836836906) (lf 97318390292645)) (node (lf 8634004080183119200394) (lf 9298077843139431333934) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1621361843598065704) (lf 1157518572789252118) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 113811198697611) (lf 3187075) (lf 1044913186795225102) (lf 113811198697611)) (node (lf 1523892) (lf 7379454321087469649950) (lf 1523892) (lf 1523892)) (node (lf 14027448525) (lf 9298077849736501100602) (lf 14027448525) (lf 14027448525)) (node (lf 132507192090799) (lf 765703206922960934) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 50031738724379) (lf 9371648630159615164432) (lf 8781596017478249103382) (lf 50031738724379)) (node (lf 4094124077) (lf 8855419026968287068190) (lf 4094124077) (lf 4094124077)) (node (lf 16711885001) (lf 9372062994310682837068) (lf 16711885001) (lf 16711885001)) (node (lf 13872528070710259286072) (lf 1044946175029739594) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 99517413531813) (lf 9371648634557661675544) (lf 1071941381629263898) (lf 99517413531813)) (node (lf 46734412161093) (lf 6862972516317008347180) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967070927) (lf 141298653020168) (lf 14967070927) (lf 14967070927)) (node (lf 3252619) (lf 1044919782924828680) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4899151881) (lf 3391821) (lf 7231817309306648477710) (lf 4899151881)) (node (lf 25841409253391) (lf 7895990175650529263644) (lf 9224263857341322543172) (lf 25841409253391)) (node (lf 130305886871749) (lf 9371927869829187059758) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846266603) (lf 141297311465494) (lf 16846266603) (lf 16846266603))) (node (node (lf 29139004497941) (lf 878288798419763216) (lf 7748326147769501958166) (lf 29139004497941)) (node (lf 65424633159703) (lf 7895990176750040891422) (lf 65424633159703) (lf 65424633159703)) (node (lf 119860996235458) (lf 9371927876426256826426) (lf 119860996235458) (lf 119860996235458)) (node (lf 8855513644349823500462) (lf 141298385207334) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 33537051025429) (lf 8043555114444149587984) (lf 7748371185964799000602) (lf 33537051025429)) (node (lf 16980091037) (lf 7600842277067709333544) (lf 16980091037) (lf 16980091037)) (node (lf 138003542139091) (lf 9372062995410194464846) (lf 138003542139091) (lf 138003542139091)) (node (lf 8255135803) (lf 1157555961688080488) (lf 8255135803) (lf 8255135803))) (node (node (lf 100617059377319) (lf 7527046284777389129752) (lf 891802894092255268) (lf 100617059377319)) (node (lf 8412634141899923931268) (lf 7600977387255553949740) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1056849) (lf 141304022384648) (lf 1056849) (lf 1056849)) (node (lf 3293461) (lf 891803990382395400) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11611021451) (lf 3490145) (lf 7748380186566983991310) (lf 11611021451)) (node (lf 131404458746023) (lf 7822257242551085383708) (lf 8707809067571555745862) (lf 131404458746023)) (node (lf 61028197523471) (lf 8855337975369133785142) (lf 61028197523471) (lf 61028197523471)) (node (lf 1639378441600868396) (lf 1157540563290570778) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 954862087519273109) (lf 981894683016511560) (lf 8560036930209727168534) (lf 954862087519273109)) (node (lf 8120639529) (lf 9297978755151535980574) (lf 8120639529) (lf 8120639529)) (node (lf 8117540287063797563540) (lf 7896161336625625464904) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507057856721) (lf 1157555957527330858) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 52228882915343) (lf 8043618164838932889616) (lf 7231889373497756303386) (lf 52228882915343)) (node (lf 12819226783) (lf 9371783751342576058408) (lf 12819226783) (lf 12819226783)) (node (lf 9224362949183415074970) (lf 9372081014206750490710) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 114852675792889672121417788) (lf 693632409685573640) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 97318121824421) (lf 7822320290746845429784) (lf 9224254833649393369126) (lf 97318121824421)) (node (lf 1646665) (lf 9150548925446248644652) (lf 1646665) (lf 1646665)) (node (lf 9445732885817342951584) (lf 1157533965415399438) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3490079) (lf 1125993373518610440) (lf 3490079) (lf 3490079)))) (node (node (node (lf 918820095555354756) (lf 3375473) (lf 882783600209592334) (lf 918820095555354756)) (node (lf 7583703081) (lf 7896134290838605381660) (lf 8781695129655400267858) (lf 7583703081)) (node (lf 131405532684431) (lf 9371909859828724056118) (lf 131405532684431) (lf 131405532684431)) (node (lf 9298240007368016167116) (lf 1157518573728776228) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 117658348617879) (lf 7895891089861657165840) (lf 882787998256103446) (lf 117658348617879)) (node (lf 67623924883483) (lf 9150485867354883948574) (lf 67623924883483) (lf 67623924883483)) (node (lf 1777753) (lf 8855365009061525962828) (lf 1777753) (lf 1777753)) (node (lf 138555109966004) (lf 1126007669787672644) (lf 138555109966004) (lf 138555109966004))) (node (node (lf 1318945) (lf 8855364976076177129488) (lf 8560181047596826542106) (lf 1318945)) (node (lf 1548473) (lf 9150512894450206359592) (lf 1548473) (lf 1548473)) (node (lf 16980353237) (lf 141298653020193) (lf 16980353237) (lf 16980353237)) (node (lf 140204578693311) (lf 882787994900283400) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 163831125229611) (lf 9298275989428408090648) (lf 9224317884044176670758) (lf 163831125229611)) (node (lf 972891882211819716) (lf 9150404811357684154414) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1876133) (lf 1157509776561881108) (lf 1876133) (lf 1876133)) (node (lf 3391789) (lf 1044946171204288520) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 188425) (lf 3227973) (lf 6051207674188580175886) (lf 188425)) (node (lf 130303739125925) (lf 7895963154052764991516) (lf 8560235099588448108586) (lf 130303739125925)) (node (lf 59928820162635) (lf 8855364992568851546158) (lf 59928820162635) (lf 59928820162635)) (node (lf 128108474212521) (lf 1157533965952270358) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 927837190414786698) (lf 3416479) (lf 9224443971639603740686) (lf 927837190414786698)) (node (lf 11363464596172608667668) (lf 9150341752166807830558) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 14027432137) (lf 8855364999165921312826) (lf 14027432137) (lf 14027432137)) (node (lf 140203907735759) (lf 891803996489564198) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 102815008792731) (lf 7379409277394614468624) (lf 1044917584841736214) (lf 102815008792731)) (node (lf 4094074909) (lf 9150666011339979096094) (lf 4094074909) (lf 4094074909)) (node (lf 51133398278219) (lf 8855401038958056620110) (lf 51133398278219) (lf 51133398278219)) (node (lf 136904835801273) (lf 1157555959674814538) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 125906229469349) (lf 7379409281792660979736) (lf 7305658340891777351716) (lf 125906229469349)) (node (lf 178126521434181) (lf 9297942734051098345516) (lf 178126521434181) (lf 178126521434181)) (node (lf 17114587351) (lf 141300532297736) (lf 17114587351) (lf 17114587351)) (node (lf 3449251) (lf 1125984577425457160) (lf 3449251) (lf 3449251)))) (node (node (node (lf 40134926082057) (lf 3375445) (lf 8781343811501069385742) (lf 40134926082057)) (node (lf 91277957943850287122137102) (lf 6862999529118679597084) (lf 945863681806843972) (lf 91277957943850287122137102)) (node (lf 15906480331) (lf 9298276001523035996206) (lf 15906480331) (lf 15906480331)) (node (lf 16040943819) (lf 1157515274522755098) (lf 16040943819) (lf 16040943819))) (node (node (lf 1243039680132481045) (lf 878304192388087836) (lf 6125057705276382412822) (lf 1243039680132481045)) (node (lf 101717107859607) (lf 9297942726354516951070) (lf 101717107859607) (lf 101717107859607)) (node (lf 12544200349672429731860) (lf 9372062984415078187066) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1974385) (lf 1157532867782803498) (lf 1974385) (lf 1974385))) (node (node (lf 10478164998020239958036) (lf 7600842263873569800208) (lf 738675009203240986) (lf 10478164998020239958036)) (node (lf 8523341883) (lf 9297942731852075089960) (lf 8523341883) (lf 8523341883)) (node (lf 122610245066955) (lf 9298239993616737894484) (lf 122610245066955) (lf 122610245066955)) (node (lf 139105067032763) (lf 1157562558757945448) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 100067236446375) (lf 7600842268271616311320) (lf 9224317882944665042980) (lf 100067236446375)) (node (lf 47834058006599) (lf 9150503889449974857772) (lf 47834058006599) (lf 47834058006599)) (node (lf 1827025) (lf 1157507577135939598) (lf 1827025) (lf 1827025)) (node (lf 3473689) (lf 1062940778772611080) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13758734475) (lf 3211625) (lf 9224119712466432475150) (lf 13758734475)) (node (lf 8781442908838841073806) (lf 9297996768450533867548) (lf 8707908146763358076998) (lf 8781442908838841073806)) (node (lf 131405666967755) (lf 8855355989767643299894) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507057873069) (lf 1157554856941944858) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 2080579607) (lf 963883583041880142) (lf 7231889371298733047830) (lf 2080579607)) (node (lf 12416639129) (lf 7600896314765679738910) (lf 12416639129) (lf 12416639129)) (node (lf 65426781003799) (lf 9298122893429356281928) (lf 65426781003799) (lf 65426781003799)) (node (lf 9445818463007429755056) (lf 1157562554597195818) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 86441664369572614550798350) (lf 7822320286348798918672) (lf 8707628899397204787226) (lf 86441664369572614550798350)) (node (lf 516153) (lf 7896107275837910876200) (lf 516153) (lf 516153)) (node (lf 8389369947) (lf 9298276025712291807322) (lf 8389369947) (lf 8389369947)) (node (lf 16980484285) (lf 882783596853706760) (lf 16980484285) (lf 16980484285))) (node (node (lf 128105521160359) (lf 8855355973274968883224) (lf 8707755006783841157158) (lf 128105521160359)) (node (lf 57729259970569) (lf 9298140892434703007788) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925351) (lf 1157540562485264398) (lf 1925351) (lf 1925351)) (node (lf 3309861) (lf 1044942872669356040) (lf 3309861) (lf 3309861)))) (node (node (node (lf 918828892453732484) (lf 3482023) (lf 8707754993589701623822) (lf 918828892453732484)) (node (lf 11879702673) (lf 8043744272225569259548) (lf 11879702673) (lf 11879702673)) (node (lf 8781587041621250719886) (lf 9372026953419035902006) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 9298226494919463764140) (lf 1157533966891794468) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 13745439023113) (lf 6346382602065745772560) (lf 8707754997987748134934) (lf 13745439023113)) (node (lf 16845873339) (lf 9298077834343338311710) (lf 16845873339) (lf 16845873339)) (node (lf 8120901717) (lf 9371900864724097204300) (lf 8120901717) (lf 8120901717)) (node (lf 1135043460841767092) (lf 945864784204152902) (lf 1135043460841767092) (lf 1135043460841767092))) (node (node (lf 270353) (lf 9298140877041540218896) (lf 7748542322750639390746) (lf 270353)) (node (lf 1515697) (lf 9150548923247225389096) (lf 1515697) (lf 1515697)) (node (lf 16980353181) (lf 137449759055994) (lf 16980353181) (lf 16980353181)) (node (lf 1153061708313116862) (lf 1044917583901540360) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 102816082649227) (lf 6420178592157042720796) (lf 9224416963235979001894) (lf 102816082649227)) (node (lf 50033081294923) (lf 7896044228741662457902) (lf 50033081294923) (lf 50033081294923)) (node (lf 15638257831) (lf 945844442366623764) (lf 15638257831) (lf 15638257831)) (node (lf 3359023) (lf 1126010965704917000) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 319503) (lf 3293511) (lf 7305586271203111387150) (lf 319503)) (node (lf 15906250925) (lf 7895981168451274506268) (lf 1062942978467528746) (lf 15906250925)) (node (lf 59929625468997) (lf 7896161322331974303790) (lf 59929625468997) (lf 59929625468997)) (node (lf 136904835670185) (lf 1157540563022135318) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10035389090458612408334) (lf 3539325) (lf 747678909923115028) (lf 10035389090458612408334)) (node (lf 12685058213) (lf 8043555122140730982430) (lf 12685058213) (lf 12685058213)) (node (lf 14027399313) (lf 8043744288718243676218) (lf 14027399313) (lf 14027399313)) (node (lf 140203773485231) (lf 945847192018108454) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 120409073901723) (lf 9297870661063897497616) (lf 1071939182606008342) (lf 120409073901723)) (node (lf 8389107741) (lf 9372080983420424912926) (lf 8389107741) (lf 8389107741)) (node (lf 52232909840411) (lf 8855419053356566134862) (lf 52232909840411) (lf 52232909840411)) (node (lf 69827377979483) (lf 1044950573076250706) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1026919682631073957) (lf 8855148807692109463576) (lf 9224119724561060380708) (lf 1026919682631073957)) (node (lf 112713432342661) (lf 7527109346167288709164) (lf 112713432342661) (lf 112713432342661)) (node (lf 778333) (lf 127554154201096) (lf 778333) (lf 778333)) (node (lf 3358983) (lf 909817289648668680) (lf 3358983) (lf 3358983)))) (node (node (node (lf 1663115) (lf 3359067) (lf 7748371179367729233934) (lf 1663115)) (node (lf 97318524477583) (lf 6863008536317934354460) (lf 1126007667170394180) (lf 97318524477583)) (node (lf 15906611405) (lf 8043618184630142189620) (lf 15906611405) (lf 15906611405)) (node (lf 15772246187) (lf 1157518573057687578) (lf 15772246187) (lf 15772246187))) (node (node (lf 117108257235077) (lf 900827138461597726) (lf 7748371183765775745046) (lf 117108257235077)) (node (lf 105015642742935) (lf 8043591150937750011934) (lf 105015642742935) (lf 105015642742935)) (node (lf 121510330785989) (lf 9150503904843137646664) (lf 121510330785989) (lf 121510330785989)) (node (lf 62129722695761) (lf 1157536166317735978) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 121508719730843) (lf 9371729694952907980816) (lf 7305658335394219212826) (lf 121508719730843)) (node (lf 8523341855) (lf 7896026211044618059816) (lf 8523341855) (lf 8523341855)) (node (lf 138003407855819) (lf 9150566962934502342742) (lf 138003407855819) (lf 138003407855819)) (node (lf 1144052860663447738) (lf 1157562559026380908) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 1384489) (lf 7600878297068635340824) (lf 7748398214159633039398) (lf 1384489)) (node (lf 127007486189767) (lf 8043708252224643252268) (lf 127007486189767) (lf 127007486189767)) (node (lf 1810641) (lf 1157515273717448718) (lf 1810641) (lf 1810641)) (node (lf 3375389) (lf 882798990016725000) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11611119761) (lf 3195245) (lf 7748398200965493506062) (lf 11611119761)) (node (lf 1450033) (lf 8043681221830785957916) (lf 1062958371630317638) (lf 1450033)) (node (lf 131405666967695) (lf 9150512902146787754038) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057823917) (lf 88521021767706) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5838675991) (lf 1144046259834699888) (lf 8560054944608236683286) (lf 5838675991)) (node (lf 16711622837) (lf 8855274911780210950174) (lf 16711622837) (lf 16711622837)) (node (lf 119311441649815) (lf 9298140907827865796680) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980582613) (lf 1157536168062566468) (lf 16980582613) (lf 16980582613))) (node (node (lf 122606218076303) (lf 9298059812248247402512) (lf 7748515301152875118618) (lf 122606218076303)) (node (lf 466993) (lf 9298059825442386935848) (lf 466993) (lf 466993)) (node (lf 8389369933) (lf 9372063014101892137072) (lf 8389369933) (lf 8389369933)) (node (lf 69827243729007) (lf 1062927584632881160) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1044936279962468516) (lf 7896161310237346398232) (lf 7748542329347709157414) (lf 1044936279962468516)) (node (lf 99135754527527676485861384) (lf 9298276000423524368428) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906709733) (lf 1071945231530573838) (lf 15906709733) (lf 15906709733)) (node (lf 3227943) (lf 909835981346619400) (lf 3227943) (lf 3227943)))) (node (node (node (lf 43432789811215) (lf 3252619) (lf 909805197973864462) (lf 43432789811215)) (node (lf 16174686381) (lf 9150566931048665137180) (lf 16174686381) (lf 16174686381)) (node (lf 5436465225) (lf 7896107285733515526202) (lf 5436465225) (lf 5436465225)) (node (lf 69826572574767) (lf 1044925284308811812) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 84628054252200188107194376) (lf 7526974222785304559632) (lf 7748542320551616135190) (lf 84628054252200188107194376)) (node (lf 16845889723) (lf 9298086841542593069086) (lf 16845889723) (lf 16845889723)) (node (lf 8120901657) (lf 8855419052257054507084) (lf 8120901657) (lf 8120901657)) (node (lf 69827109511255) (lf 1157554859894734918) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1319057) (lf 9372062961325334003728) (lf 8781596019677272358938) (lf 1319057)) (node (lf 2105521) (lf 9150566937645734903848) (lf 2105521) (lf 2105521)) (node (lf 6376087583) (lf 88520752545800) (lf 6376087583) (lf 6376087583)) (node (lf 1056889) (lf 1125982378402168840) (lf 1056889) (lf 1056889))) (node (node (lf 1053937981860438154) (lf 7379409283991684235292) (lf 1071947978699030566) (lf 1053937981860438154)) (node (lf 181425459019851) (lf 9297996778346138517550) (lf 181425459019851) (lf 181425459019851)) (node (lf 1071984270166769830) (lf 1125988427461771284) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3391803) (lf 115456640434184) (lf 3391803) (lf 3391803)))))))
set_option maxRecDepth 524288 in
private def p42627 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c8659086350f0a1e0c39f830505ca1cf428a8789003e009c97485d10bf217cc6e78ebb1dfa4bac11486b1088611a477a83ff10561e443f581ed040a4a943388e77040e3bfa975c7870f0a07bc3f2878b0fa24a943778e7705264b32974c027164218d43c287830e7e0c14172873d0a2a069c3c4837f06da1aac35684430452094c234846f1dea3aec973c3ff25cb4aec0f752e38b9616e429f847509ca03d296ec1c51b554a861ea8daa984f1e243c386070c1231ca5c8c6070c123512414c87f10512c863c28783184e1cf461387850f062c8496e873f05ca0c145c88ecf0bce3ce42f085ef1e5e3a1c95081c3040e1e3e3f481890f1e1f5293cc7930fb12e465c885e71d86069c93c836d06fe09543c4837b1e4617842f78f2103b639f435c81c316652e462e085b90a9217842f385ef0db60dd41bf8227034e0db412a8f3b0f121e0c9718e811d8e081c1188b99252a2e5433e8b9108022e4a971c37b06fe069c0ed86b925c6070c74452e38f121e143c18b33170a2e1c59386830c962db42008b62a5bb4b742e085b9164215241c48c270bb94b862f685dca59f1e243c292cea5bf0e24006843107654b7661387850f061cfc18285d10b8216e459085490f0e171c1c083750dda1bbc95282a90286133c3c4878506fe0dd401f800d086219bc1138074a5b71b6c76952d9831a4b5e93d87e4a5a71e243c292d2a5ab032400352d3842e19c2968c23103d54b3e217866ea59b070c0c54b21984e1e143c1853f0e7e0c1459052cb9e86111c78352c9801a001a963c5d10f121e1c2e585c70bea0fbc315527d89861bb293dc88f0fa12cde3c38785098e1bb2590c2e50a2a069c3c4878506fe0dd41b68255166e17445908ecf1e2e49ec3378f3924fa4af69528226a55300e404b527d871617041c0837524fa07b43f5879110560ff420c92951dd608bc00683b31bc2131401c814300e949f62e0838106ea081c743800b034a0a940a180750072007c6f0527b9e2e17443c48785082a0ff441587910fd607b410286711e724a949504b21966e174417285150f121e14590866f0ce2081420a851505ca4aa43c787d524f6145420a927d0fd61e4441583fd040a17443c38785258a17d437792a5052639ec95e8186a58b009c77a52c38e1230e293dc2e525521e3c3ea927b004e3aea95bc7031a5d49ee2e885f5254a39bc93d8188a5531fa4414927d07fa3afa590c5d116424a963c38785054e1bba590c5d116423afc95b8ecaa5334a9c1ff4b218ba2069c1b6837f04aa0e2c11892a524fa1fac3c8882b04620dd41bf8227034e0db412a83fd07fe111c94a8eff0bea3a0c59081c31e554a563c4878525524a6259bc2e50716177494a85e1166d4b0620c83fd257f4ac41ca52bb8fd64a9e422882a966f179c0d3836d06fe095428a8b370bde49ec93e87eb0f2220ac95e92a70bda4aea95ece7b03863c42953c23107160ff41ff8419254d4aee73981c31dc94ae620c83fc966f179c1c585ef1643069c1b6837f04aa1e243c2878306f60dd411381db257208c493e8b33166e2ce459087eb0cfa191c3c88f1310560ffa95cc37b06fe069c0ed8375044e0db412a87890f0a172c2e08ecb1d8e1ae45c28b271666192c11a8b631b8e110494ec00d25351f763c687dd03592e0e3c487870f062e2c5c1867f16694a561c585dd0bce3c5c17285151e723b3c94a83fd083217b4775529590561e443f585ef2541309e3c287830c5e18ec31e92950e82309c94e52a7834e1e243c1837b06da110c2238eff079a3cec2728e2705820abc5f6867d17e1309e95385c10b72152428a85d3184e4ade3c387850dda12cc2618eb7256b1064959c3fd07324ac64128813911e204a613d2a70b8216e42a48515034e0db41bf82550bb6174c3c38785184e4ac41fe88250f16204c37684b309860e6477552b1882a1064775800d09860eca613c5c10b72152428a8c2705214abe25486eca55b0e6c220408d8b96171c2dc838106f6139425683cd01e603d423c808d2557001c05f8106984f08c4955878d10d21f742ed85d70ba6069c3c4878706f60db415681ad0032009c0df86230582309c0f587eb0f2220ac1ff84431b2e13941e64c278bb6175c3c387851b2e13941e684430d1a1a2435c86471e66309c37f8c36a5571f9c41381eb07fa4aa63c487850c92192c61952a78b8216e42a481a706da0dfc12a85d31d7e3c5c11892a59e263afc3c487870f0a172c2e0837f06ea1bb437784c308820a9c73d8227040e2e4494ccb970c8a2e5294ac63d0c7618bc2e987870f0a0b9494c8ebf1e2e3c4c93e87e50f161f443778293054e4a5473d52a3888e1a2294fc7890f0630ac617867d07fd4a662e982e50f0e1e1437782a725321e3c3f4929f254200646c752a1a4fa07b41038e86a53f3b2c93e8f38a5334a6494ec0191b454a6e01c8006a5331f542e987850f0e1bbc14986ed25323b4c94a8e88a533205c3ea84b30db64a6494a8ec309864a5c75b5299896639f42618e73252f10641cc5295840e0632949c7870f0a1bba948c2870ddd2076448881ca51f21fc3f4528d9cb63c5c2918f24a517349433f8d1ea513176c943c4e509614a16324864b1aa54a0e01180271c2d4a0644887dca4ff1e243c182470d5949f611881eea4f73b1c0e18e6ea4f33c941188ea0a4ef172c2e383bd07d9) (q (ReplayFast.packedGroup 6 0x1e5c43986c7091a018c4a353cb89ee156c38984b726a2220a9e4d3c507314f1e14986eea78b206c93c818ca7871e243c28bf10cde1054338820526a61e0c4648787037e1bb437785dd0966130c149818f0fb217dc2fa93c306fe0dec1ba836d1cd63a249c886d91d154f0e0c287d70f2220641cc8e95004e3b6a3ecce811dca1f640c253c18fae4ba642288188fb31f649748398a6a72fc43c1878718f21e2463b88c90f0a172c2e386010c0a180c5a28c550bce19c433786ed189a31c61cd83ec8f771e743dd4c4d8f0e1e141bf837b0bba1bbc2fe818f03b52fc63c1878718f21e2463b837f06f64e6c5f886010c0a078c5a24bf1a73631342e987870f0a18cc31786ed0bae1e0c31886430f12171c2e093530c4231c4267843d0cf22fc462d4c7186ea0db42618291061604243c1878718f21e1463d87790b96171c1c0837b020e0fbc4e4817505a213fc3898883110a1e543cb87c1112a21cc638811d148e4efe2b1831f026931c63c1878918ee1e1463d88c90ef231c42588557077a1d44630835d09021b1a9a9c37b0ba61e1c3c286ed0f06172c2e3838106fe4efc261810703c60fcc6d0935313914efe7888f370f0617042dc85471e42148463853bd9e6e3c442908f20a777388c26c8efca7670aac3774c4d8f0e1e1462685d30ddd31362e987870f0a1bb4004862f0c6218cc3c2878318f617042dc837506da031c52393b3061615346268c712773043c9dbc7271ccd4ece3c188c9271f00ec003535398aa00dc5a24bf18f061e2463b84850f0a31ec2af878718f21de42e0838106ea4d4c9c78a4700be050c4a3817704e20a4408e8117276631c456889c90afe13fc2d8884d0f321ea443a809f0d8601e45f8538f8abe1de41ba836d02e60c7c3a8889d0f361f1c09a810906160a429a9c7870f0a1bbc376878318f231ec3bc85c70b8216e40568b370182031c2a389c9148e31c40ba84ff063e4d4c9c7857b18de31841de84e68d670e6c37646b18d66175c3584bf18f061e2463b85cb0b720dfc1b6867b04b211e45f8868118c14ed61818290a767171c1c0837b020d4ec61838290a75f3b2c79c82311d4d4eb678584471e8d4e6e2f792a49a031e243c38d010c8a35429c9c04102551e2e9c9878b27564e6c78953ab8f121e14316866ea7374e4c3c5939b27533c8c9d3c6db1e754e963c287830c6a1cfa9d1c30702454e7e2fc9386a73b056c092539b8f121e0c9ce86ab0d6618b49cd8ea704a237742248eff0fa24e7c71353a18b96171c00683f2a73f00746ee539b8046389c3e8939aa73b1e243c285d70bf617e43378ea72737009c77f53958002016409253918f0a1e0c39e854316411e2e9c893930f163ce23e8c4e5270d1e2e3c487851d9e19e410281eb0fca1e2c3e89394a733010400353978dba3c929cac7890f0a19e410287870dde0a4c952818d1d0d4e4e3c487830ba2174c35585e71e714e469c985e727214e4e3c487831e263ce431c86ab0d6217e41258eff089237729c8c7890f0a18cc337538f8ab215e49a9538d84f6063c9b6538b84f6063c0ec4a23a7160c4c1878a22a717286c18e8a56a7134d544045387870e0f329b9c49726e54d4e9a98136a6b716e43c1935aa70b1244003935d070a0fba9c1c36d0b7205aa08dc11b000d4e0616a82db0519199e33385dca6ff1dec2a9872d26fb16c43b388a1108d4dee0d782c0a6f317c40d1537387360fba9afc3850922163c9b9935f0b9e100428483b28daf1e2424e86d6a6ef185430b85dca6eb1e2436b53738aca159c1d94807900e0d8a9b8c34306920a429b7c6b90d114d7e248935f0b9d2aae9b7808100fe2aaa9b7cae700fa300a9b6c1d903c64dae2fb81bca6d30e141d853678ece4d369a68362a6cb063c0f15363827a173a9b0c7c705e21e6c400535f87c611d29aec387000d4d6e23a847b0c6e1ab29acc03b00d94d5e3ce8852a6ab1e5c44253538b621f0444b88488fdf225c3f75351912e20e2427c79b109e16c29a7c31d0abe192c10684250fe620ce4288832a69b2014450c8a311414d2e2008548a693143c38c534789ee157425c883910761e543cb88830f861c4c1ad8136a68b39cc7388382a687178c1d853418486080a99fc5fd0bb94cf63178676a6770bfc99cc2b905214cde191828e9d173a2c7468382a66b05f498c85c707054cce30f86ec8ff3221c3fc53318c7a1772997c3270de94cb62ef85dca6570ca413d8382a65317ac2f88440a64f142424b839b07e526460bc817d13213a3e7478e9107054c9631a9314a6470e2c26184aea5eb0c14990478d8f1a4bd2990c2a9051d4c7e1ce85dca63b0a9406552bb87f64aec0f6531b854e0a32082c17d0a22041298cc17d02094c5e1a1830a82cb05e41a28164a62b17e42ee53138c721772988c2d305814c3e2f885dca61b0e2431f8412a617131c25753098c7a4c223fec8a30ff94bfe1c592fea6130c1410153078c6a17721e2c38707894c1644b87c0a6071e04362930186c621d443b880aa5ff131425752fd807a085403652fb8bde177241ac8a310694be63f2885d911e217297bd2bb07f94bd63f381eaa5e71e2c42e864ca5e30b9414852ef8f121e143c18d310cfe34a2976c231046a371a975c7890f0e2d345a386031695207e422881e972308bc0f747ed8f121e1c5c847938f261fb2974c7931035) (ReplayFast.packedGroup 6 0x1e2433a86430f0e1e0c6878d111a161de4167826f0c0a19e402f8a6d0ac60c7c9ea87510b52226c36388758f3221d233cc7870f06343c3c48d0b0c0a09bc16786790c861de42e3838106f625a4037848d0d8e21cc3cb88850e2613dc27f8cf71192276a3ecc71b0f061e1468885c10b720dd41b6830b0a9a32443938d048cf31e143c486750c861e1c3c18d0f1a221de42e3838106f601940048a6d0cf2041c4ed84ff05a24f5233cc7870f06343c3c48d0b0c02180c9d08cc28ceb19e42e986748c570dfc1ba803d044d18a631585d10c5112263c487850bae17f43388f3b055e3a9a201cd971b260f446d043b18026078a165c37f06f60782135c3b10f061e2463b878718f2100c62a860309f612243c28c7b0ef2171c1c0837b0596178437787d9173609ac323831d0d8e21c443987950f2e225444287510e26158c1688a471392232606381068fb30b2c2f087870f0a1e2420186210dde17dc31586f786f64e2a165c3b109661e0c3c48c770f0e31e42018c550c0613ec5f8878518f63cac32386451736316c37b806300d6251c52393e1059e0b2c5a28c3d031e1f6237bc7830f1231dc3c28c7b17e21e1c63c840318aa180c795864518b6191c5cd83b109f6171c1c0837b099a018c0358947148e4f4c9f043b18f06100c46486f7001a17b41d846f78f06319437b8bf10f061e1463d878918ee100c62a8dfd18b61e1c63c860306fe0dec79586471736018c0358947148e4f9416782cb168a4d9461e4dfd8c8a0e3c77344038f0e1e142e585c7080620e49f183f290731e1c3c285ed0dd9100e2e585c710720fc43008dfd071a1e0c3c48c770806316c242878518f619142af8779084a20bc41887950f3221c444d86c706ba1d4241ccdfd074220e49f34dfd9bfa171c2e583ef10724faa6fed3530b8e172c1f787830f1231dc3c28c7b0806316c3228bf10b820e041bd8dfd020e133c4e480f71c4e318627280f290731e0c3c48c770f0a31ec2018c5b0c8a2fc42e5838106fe00ec01c93831cae02ac6ee8ad1128e051c03f8e2718c20ef407a44038f121e1c2e585c7080620e41cd83f3258f4b1c9ecc5e10c4520e63c1878918ee1e1c63c8403168a1814167935317e21e1463d88c90ef2172c2e385c107020dec63284f70ab61c4c441879510724f643238b9b00c6251c01889c9020e02b425c838d088200fc9efc069000d4f663c1878718f21e2463b8403168a18145f88f2b0def178430a440397e21e0c46487870f0a172c2e3838106fe0dec9ec84030c020fcc0f1839b073a0e7c63286f7055637f408389c901624f7a201d3d917e23cac30b84030c2b1e1c3c286ec88072fc49ec8f2b0c2e18549a987831192172c2e385c107020dec1cd9373088200fc9f58dfd020e133c4e480f70bba389c20187d0a7d71e0c46493e98012001a9eccbf10f061e2463b878518f6172c2e0864717364f64220803f00d24f9e3c188c9000d4f863c2878318f60c7c2b1878918ee123413881770f0e31e43bc838127c14f963c2878318f60c7c2b1878918ee123413881770f0e31e43bc838109ee4f863898883110a1e543cb87c10f4e212c09a809f0b6204240a7807927062b429ecc7830f1231dc3c28c7b0c8e2e6c9f3878718f21de42e3838106f60e341cd8c6509ee156c9f086010e26220c3ca8839097202b408389c901624f629f0c7850f0631ec1cd8787073a1e2463b864717360dfc1bd93e103c54d4e5f887830f0e31e43c48c770f0a31ec2e585c706fe0dec9a986010c0a2d146d183f303c6191c32285f11736316c0c7839b0ded4f860c786f6a7bf291c9e1c055000d4d4e3c1878718f21e2463b878518f64f8432386451736316c9f393e500c601ac4a38a4702ee09c42b1831f26a61e943ca87c1026a04dc9e184ff27be27229f3c7830f1231dc3c28c7b0c8a316c3238b9b0f0e31e446485c707020dec16882cb139230f408380bd279d4f963c387851b424f8e2f086eca6a7018c4a3817726a54f865f88da2a7bf2fc43c1878918ee1e1463d88c90b8e0e041bd81071b4602fc3238645000e2e6c02b8c5aa78704243c1878718f21e2463b878518f61de42e0838106ea02b40a18a470e264f5444286470c8a1e5c5cd8c5b0f4e018c4a3827126a712340514bf18bce2fc43c1878718f21e243c285c70b8219bc9e1935309ee13ec27f8c6518aa27241cd84cf01821bba9ebc5271e194d4e9eb80ad0c861e0c3c28c7b0ef24d4c52381730ac60c7c9edc751113a1e6c3e38136a6a74f5c3c4878517e219bc33893530c861e0c3c38c7918ee1de49ed8713110a1e5c4398063128e4f76138848d0d8d4f6e16882cb139202e461e53d78f121e145f8866f0ce21e0c9eb93d980d6291a9ebd3530c861e0c3c38c790f0a31ec3bc85c707020dec9ea93d385a24f4a9eac31f0ac61c4c3a893cd91064f2e44b8894a7871e243c28bf10cde19c49a986430f061e1c63c8c770ef24f0c5a282cf04de4f2c9e68712a7974f2c05687830f0e31e42e3838106f613fc9e9c10713914f3e02b8006a7971e0c3c38c7927862d1416793530ef24f3c9e58712a7a3030408353cb8ef21e143c18c7b0f0e31e49a984a327862d1416793cb18ca1e245f8866f1192172c2e384f309f631bc62a839b0bba0f041f753cf8f061e2463b826f0f0a2fc4337867126a6190c3bc93cd910a))) (q (ReplayFast.packedGroup 6 0xec01f93f527062a1458d82c504d603a46a485850f9204340858d55196a15341438b210e760af437782531b863a3c2e88c350d5a4fe61198eaa8f931e143c187891ac20c7c2b181730ef20dd41b681350f7e1f1c3d0879b0f9222740aa874d066a1c6c1858cb4858b1e143c187891ac20c7c2b181730ef217042dc8339058a04d43df87c70f421e6c3e4889d02aa1d342bf871b0a9a3552162c3390f061e1c3c48d5f058a1e146b0831f0ac61de42e085b9021a35542a6871b16421d34158889311461fea9fbc5c707020dec0048106a66b0dfc1bd837506da4cd29fac5c107020dd401d80550176050a9f9c88b0f7321443dc4ee187a23bb42698ee0a7e3099c36353ef9d323aec1188f02a7db01140034d058c0e34129f5c7890f0617ec12886aca7cf3bf478884471e5d4f4e3c487870f06357c6758d2f1a9a30e41db86811e05316e18f81368807316c2018edb07aa3b92685c7890f06342c30193d29a171e243c18d0b19cd4f961bf837b26c930f63028c3ca7831e243c293bd8bce19c23d4c5b10f6a221c42547998f321ea29d9c7a10f92055a9a9c8a30f9137f600883b29acb03fc33c813691ab1e243c28783163e191458d487d912221f205dc8d50175330e01d938298f34f845dd4c77809e001a05dc05f0f121e1c3c287830b96171c2e085b906fe0dec05d83ef1986359462d8ce719d631dc2f387d90cde18bc31882ab03c62cdc5b085470c0a4ef46704c778b8e172c1f78c7919861e1c3c2837f06f631dc6fe4c5b88060f5c62d52c79dfe3c8c2698f3a9acb02ec66185c70b960fbc02f87890f0e1e0c1bf837b1b263b6c77283d519ce33ac63c86051dce2d846b287d89987171c2e583ef0f121e1c3c285e10c524ecc5cd4c798f121e143c18ced0c8a339a05dc0bb258e0e1c6614bbb8f121e143c18bbb18f23582661c5e10f0e1e1437786ed19860aac06480070c5601d240cc7870f0a0aa437747918c2a12cc1cb88190f221f5c9a3d3c703154b1e15487d8a4ff06141c7d3c1072d02ee1c380ad00be1e1c3c287830ef2172c2e383f324fe4b1c05d93531bfa4f9415580bd01824f8c3228d6319da2a2469d860302e60e3c9a353e58f0e1e143c186f1017e068c9f186450c924f845f153e38f121e143c18d6117764f8631580069bfb172c2e383f30f121e1c3c18dfd1e56357c67393d38c122e1a9a9c37f06f61e1c3c28c76a58f1e1c3c2837f06f64b1c63bcc7703c54b1e2e585c707e61e1c3c2878318aa37f43228d6319da27c4608cb8d0c06304293fc3870f121e142e585b90bce19bc9d586310bae0f24004929b08f137f62e585c707e61e1c3c18f2b1dce368c1eb8d0b19d5359615581e29a1f3bb420c8f189a1718145b040bb8f0e1e1405d80b90de1341601a8da099ef1e143c187871ac61e246b085cb0b8e0fcc676860300663682679c7870f0a1e0c6b187031a9d330e3c387850dde031c3764c918b621c4c9aa884a98f319245f14c77855631962f786ee97771e243c18bba98b70f4c77e4c558f121e1c31487831abe27b45c38ce70c12304601b8da0977719143258bdc97371e243c385cb0b8e0dfc1bd81d907de17dc31048d5899a20e20f9c25b0405017e9cd805f0f061e2468587851a2223543238bbb0c5607cc62a4b6992d20e52536c5e10ddd276e1cc8969a782062a46ac1f32736017c3c188d50b820e041ba89db12d20af4003862b007600e403a8143270603b405c828c92d307cc3c188d5253625a24edc05f1b464e6c741878306fe0dec5364969973618043c487831a16172c1bf8381015625a41388779091a1b1c4398797110a1e1c687837b06ea0db499a89db09fe0b443894a6d83b23a9c0e08b6883e707cc5cd860100be1e1c3c18d0f0f0a34443c48d0b0ef2171c1c0837b0012368c6b281070c8e276c5dd84ff05a2016c3898969111a09c424680a30f3b1e743d641f3973618043c387831a1e1e1468887891a161de42e3838106f6002408389db09fe0b440f9896900b601645dd8a6d0c8e4f520f9c7870f06343c1c0837b0b8e002408389db05a213fc0ba8b9b06fe4e6c62d8b6903b217dc30087851a221e246858271091a00cc661861718ca2eec0328a6d063e0dd402f837f2736089c5cd86010f0623543c38d0f0ef21c4c2ee888503e607d43cb8c1119222024199836298cb1de432386c710e61e5c442871298b71e1c0df8b9b0f1200349634b9b8f0e1e0c68787891a162e6c5f88b690c0a316c9d0805b1986368401a896898b71e0c9cd805f173618ac62ac8d5000d30f60188da097e34e6c1bf837b03c52e6e9cd805f0f061e1c68787851a221e24685837f06f62eec3238f2b0c0a078c5b441a38bde068a03ac5cb07020dfc03b8075007202aa5a2c63924fd291e39f894786122c82464c5e50f121e1c2fb81d30c4522561ca93c103111f663c387850bce1bba33cc7c1112e1eca02fc7850f1219d410d82230f0e1e0c6878d0b06fe0dec02f81e316d218142f3866f0c5e18c43778f370cf200ec3ec405f8f0a1e2433a821b0c861e0c68587790b9616e41bf836d0c02177c33793ab0c5e18c444a8a6d00be25a40bb8271091a1b1c43c879b0f56027c03c825908f230440408cf2912b1e0c3c28d110ef217042dc837506da05cc2b1831f0ea222743cd87c7026a0424185854d1922043c68246798f0a) (q (ReplayFast.packedGroup 6 0x41c4f8800d255601d49f28b8d187a31dc4c052ab8c5637ee3c387850d65304631587870f0a4f1a315c7850f0617bc2f385e11bf62f8c3158c110f0a1e0c47180069bf71e0c3c28dfb0dd6311c2f785e10bda1e143c187871ac6172c2e3837f06f6078c1f98b8d1a164aaa6fdc5ef0bc230446fd52ab83063a02608c7850f061e1c6b1804d06fe0dec9d093f719da27c40f18c109bf717bc3c287870bc2179c2f687831ac6238c02685cb0b8e4f840038be31bf60fb467686031d023cac103803d1d8d37ee6fd87850f06238c05d837b0f0e1bc425684af0bce17b42e983810b8e17042dc84e5007e330c01d8103280a2c7c2a689f101b21cfc1438c7a9bf717842f680bb0f0a1e0c3c38d63009a172c2e385c1099e34ec6fd860307e633b26fdcdfb1dca12d479040bb8f0a1e0c47185cb0b8202ec40c85ed0bce11040049287807e001a6f7c0bd000d36ce1038e809acb158c9ed4d6180764fa26afc4e501dd33ce2f687870f0a1bb41d28006986b17b461a4cb58f0a1e0c6798cb51a9d355625986ec9a9305d416884ff01f64fcc38947c790a21f1a1e6c3870b96171c1e683c71a7317d41f94ce78f121e1c2fa8622996b03847174c558c7e1772622c2c102b6096a52cc7890f0a17442eb85fd0bea17e43388eab1d4a1ae47534a35946a2a0c52c8111142128d651a8ae5021a32ba5eece5b0d72394a5ddc387250d2e1e0888e66969f1e143c185c10b721534317873e966f1e243c285e70c6619c2542d3010d8d29b602687870f0632dc3028b4e946b043c0858b1492f71e0c4bd8a3493db3acc71d8e9105de07b24bdc7850f0630ec61793b91801237e0878e668f930bbc60040c583523a92061c7870f0a030c06286f08f831e1c3c285cb0b8e17041d083f3099e032453647b588ca13b23cbc4a909d51e5618f85630e9a4f3438742c5850e1bc2158c4a9099d04b6025800681971de41bf837b2802078a063c5c707020dec95540ad8e0609aa026c7850f061e246b087871abe1f244f6817509fe0b440268c45015a50242e0838106ea031c0658142818f1e0c3c482b111be031a065c7830f120ac446f938e818f001c02a80ba815b1e243c187c913da315458d80db1a9203540268c450562237c2e385c10b720e041ba84eb000e00e401d803f015a2a1459b8142815b04b405780cb1bde051c6d9404d85621e0c3c48c5516361e1c6af87c913da0b4427f87851ac2237c2e385c10b720e041ba8ce7009a4e6c003803900762e1c0a18a850ac60c7c63080b11a7202b406a80db01b2352413584eb09520a1c6aa8741196a04349db40ad8f061e241ba804d0b820e0415888df1776001c01d8143150a00fc62a8b1b058a09ac15e82871c0a042c65a404d99ce0ac43c187870f12357c3e489ed05a213fc0ba87851ac2237c05682a5018e001c01c8b8701fe1ecc3da87950f2e1f043d38c5b150a014c026805517ba25ec02f8269090e028a5c3c7890f06172c1c0837f06f6078c0558b87006225ea673cbbb0bee232430087830f0e1e246af87c913da0b4427f87850ef20aa42f087130dda18844418795105e35941f2839b0f0a1e0c3c48d6100be157c1c682b111be172c2e0838106fe0dd4003929d007a00ec0558ce7028601dc2128643044d35965dd88c90c020ac43c187870f12357c3e489ed05a213fc3c28d6111be1de42e585c107020dd4003803b007e050c54293d50c864f8c220805e98c305d46b240c78f0a1e0c3c48d610ac6156c54280c71a7130d63c3878524f922061b180fd10121fee44387b48f43172c1c0837f011602aa158c7830f0e1e246af87c913da002c16884ff0ef20dfc1bd93d903c6180438988850f2e202444087a10ff617849498c5516362eec0d38c3504d6036419c82b098ab1e243c188df1986001c0048cc30f061e2446f800718aa4e6c3c187870f12357c3e489ed05a213fc3c287790b8e17042dc838106fe0dec1b6800d27b2078c30085e10e261bb45cd8883110a133c3ca87970f82202461a8291277e31840b453bf8f061e243e489ed02ea1e146b08109022e4efc5424c3597761e0c3c387891abe1f244f682d102ea1e146b08779050e06bc65a8c3506260ccc1b1826504c225ec02d8bdca7b300343e487890f0e172c2e393d898ab4e6c66187c90f121e0c46f87870f0a0dfc1bd86ef0bc2001c9d081e318a9502e26786f0a8132a142b180af18b619e407d540390120d8a661c3810072330a5ddc7890f06237ca0580070f121e143c1838106fe0db401e8039007650241299383186a2c6c03e897b00a2013c02f867517763b2ca018ea6a8171e243e487870b96171c1bf837b001600340ec93d998aa4e841f785f527b150263c287830f1235842e085b906ea0db401e8039007600fc6e18b21061615346f48cb50e4e3552a03c5e30c41501670d8e270b96170470984410832017aa01c7890f060dfc1b68079045e094c61a54018c021c4a9c4c71327120d8a9ffc5cb07020dfc05553fd8bc218829adc7890f06172c9ad86b0a7f74e6c0ec53f582ea03fc0518d2b8f6a221c3d34b378b96170405d8b370bce20f62f684408f371e6c41e4ce78f061e242e5837f070202ac4bd85c70b72120c24584871a56339c02f847508620fba3e4d3f7266a03543c4878311be1e1c3c285c10b720e041bf837b06ea0db4003803d0072) (ReplayFast.packedGroup 6 0xffc41588450fd607b40f78205046619c479c80510c8e3d0c03a86f91a59503e22684491d5617f4781540d86fe01e41b6825907ea17042dc837506161534a06940f17ea325411993d8a81f0fd42e085b90a9a0e0403c9383089a4f6456e808717f150361fa85c10b7215341c0807927061e143c193bf046611346a48c1d183630543908b869ab700e46ad54098b9616e42fd85fd08e5501e78c86db27cb30d47864d5b9ab64f94a02c03d07ea00e4a00c5cb0b7233cc23c4d5b8072356a9f9c6b927e3013437c8bd88d03392c78e82ef0b8216e42a692c30d0125ee5fc871f17fd1a063c1804d12f61a0464d4d5b9ab64f9601f8dd2a7c70f441ca4d5b8072356a95ecb9f0e5a2eca6adc5d10bae1e243c292bd0ce20fd401e896f19e637846ee803b1ab62c846e185f70bfa376c6e786b9088e2f04103939b1b7d356e01e896f07ea33cc1b6803b1b7617042dc83751ab54af601e85d70ba21e243c2837f06ea015c33792bca7b71ae42238d269ab70c2c2a68de91ab60bbc2938c9491bf0fd42e085b90a9a0ff41fd93d911be28ce34186810099237e3c4897b0cfa2fec519872d11bd4f6672d85271e8d4efe72d82ef1e8d4ee62e892a4a76f399c2908c351c9d4c2e182873ea6033c74969c6d91e314b0e3af8f1892774aac48d808712754aae03f80811561356e3c1837f06da37846dd8de9088e149c6e785fd04b637943af804d0d0230ba6a4c7890f062c0457e867f155934ee36e8ec299ff175c3c287830e7e048439e4cef9c7e3afc3c185c10b723b5c2a68cb98a4e1d7c6924cb59a0633fc3238bb298f732e476b4baf80be1e243c28cef0cfa2ebc3238cf092df32d42e585b906fe0dec1ba836d007e00e475f8dc719e63b3c23c8259089a34c476580510d723b1c2fb8c7a80a3330c3c48785182e2bf4694807d12de01440278cef0c962f02698c5d70ba21e243c2843d0cdd33ce2eb85cb0b7233ca65ac5d70b9616e401f8039196a33ce63c85f908e932d601c8dc7007e3afc65a8ec71d6e1e243c185cb0b8e16e41bf836d1d9e11e412c844d19e63aec1f683d11a23300c67bcccd0cfe331a679c37f00720db412c837b06ea17f463d4ced8bfa095265cc75f1da525565558954996b0dfc1bd837506da17cc2fb825518f73a3c7698ecf0f06172c2dc803f007200ec75f84791b8e4bb4590844d183a1d7c76b4c798f121e0c1bf836d0d621aac2fd825298ef05cc05882cd01fd1b9637285dc988f1a241fd8c3da54e21aa61dc5910eed2fbe5f792c3184930461c5812b096216640b64be385760a441a280ec9513125c2b385ce93e31e0436248e3863e1d3a442c5e9075d21ce28185950922173a41cc5fd0bf2096a417c173063604da411c38b2615202601f840c8f833cbc1188ea48f5b091410147ab8f121e1c2fa83e5280d18ae01e80068a3b17ac96944e9886200fc03743df89fe123413881770c0600cc05183df0f5a204441144858a82139a210c87904cf21443d540bb84e2123404f407580ea180431580bb0f0a1e0c3c38d630ef20e042e585c70b820dfc1bd810713e2304413380d51a9210841f78ce7090a002c0ec82bd0dda03cc27284ce890b1e0c3c289f111c60e042e385c106ea4e3c0a18a89016234ec26784e5000e330c07744218f0a1e0c3c38d6307020dec05d85c7020e27c427f82d100ea18043bc871302ea304444288871096220c44b882f071a30d43e084e90736344402684850f0a1e0c4718779070217042dc8375271e050c54485610b6210841fa85491ab6147428f8e4e89d31e143c188e318221f043bc80750c020e041bd80bb0b8e041c4f887871ac6099c06a8d490c5634ec1d980b11512015467942679822172c2e384e904ce0fbc3e0c3a11071099e2748c110f0a1e0c3c38d6307020dec05d85c7020e27c416880750c021de427f8713110a221c404884b02ea18ac026837f19ce002c94981d90dda1f044398cb518f60a1c0d78cb91876099c199836306220c3c544806517c521ce02687850f061de41de84a91a62356c240857b0b6215642aa8a8900ce3442274cc110f0a1e0c3c38d6307020dec05d85c7020e27c416880750c021de427f8713110a221c42581750c56238c02685c106ea13a41f28873077a34c424086ed099e12a46ad80070af600ec2d881430ab22a22439c07509d217d460883e50f061e1405d85c70c56238c3c385cb0b8216e41e686ed0bba133c00384b1007e00ec01c854d0c6a11e2274cc110f0a1e0c3c38d6307020dec05d85c7020e27c416880750c021de427f8713110a221c439862b11c601343c485cb0b720db41f78c3509d24a94376839b1a22121465a8c7b058217dc31181af18764fc43218c7898231e1c1bd80750c561e241bf86290c4217dc95281d880eb02ec3c287830f0e358c471804d0702171c2e0837b06ea01d40a1803b020e27c46088ced0c063684019898100b2001a608c7850f060e0405d83750b8201d40a1803b11c62e369d0800680eb1e0c3c28c11188e02ec3c38d6311c601341c085cb0b8e0dfc1bd8075020e0fcc4f88ced19ee180c4c08da1015600dc01c8b8d03c6065400340758f061e1405d807519da01343c287830f0e358c30188e30702172c2e3837f06f6041c6d089f10066260494e80aa80eb1e0c3c28c11188e02ec3c38d6311c601341c085c706f6)))) (q (q (ReplayFast.packedGroup 6 0x32641bf836d04aa1fa436c8c9906fe0db412a87e9285617fc2ec8f431d5e507468082e503de1fac422882b253e148479384b109ca008c717541da83a50be41588450fd62fb40f7542d912221a2a15cc9906fe0db412a87e928531b64966541d8a2a509c22183fea59b3d0c1188eae8fd33acc3f48e438bea390a3f4cf471d6608c42e887870f0a0dfc1bd837506da3cdca0e8d0105ca07bc3f4887f0faa1bbc9cd8293259a3a2aa0ecf371d6608c42eb85d10f121e1428a942708860ffc413882b1122211443487eb0d1207ac35c941ca84f014c04d811f283531c62eb85d10f121e1c3c287830b96171c1bf836d1bd250046f08de504b21d7c026942725da28cc6e18d2f0bee17f46ed86b90c061bb46ee8ccd18e219baa13c04d0bb2175c2e887890f0e1e143c18c39183a111c6e785f51bb61ae43028ddd1672313433854258c062ddaa11cf27284330d4776541f9a821c846a1541d840a19c479f541b80a617641bd836d05220b040ad8007282e0252a0cc5d909a2134c2588f0ca82f01640914c998bf217ec64c8cf2a80b35745c2860919c94f662e585c707e14b1636c8f3aa587175c2e887890f0a19bc3388415040a4aea6abc72d0e4e01d2680c05306f60db4148812b02b60b0264cc5f90bf61b6478380271d5d2fb6395872500e92c9636c8f3293db27b43c58b9c92f74af469287211a45237e6808d568f1717042dc854d06ea0db418587850f16237c78e8e4b05de2c947888bed12f624f25f6cf1706fe0db412a81b1258629b2592cf1706fe0db42fb825517da3c6246fc78b06ea0db418585d70ba21e243c2837f164a32643378671082a01ac10281eb0fd6211441583fb07fa237c9ec852704aa111c2fe8e4699332c943c585c10b7215341ba836d06161e241bf8c990bea17f412a893d282a1d7c79d8f331cc61ae4177940499332c943c585c10b7215341ba836d0616172c2398c99258a4af29dccf39088e3bfa962c6d9259532661ba836d06160dfc9df82ef1cae391c223878d17ba17dc12a8e6317db1d7c49e4b258f160dd41b6830b0bae17443c4878506fe2c9479f866f0ce21054035820503d61fac422882b07f6237c67693ac964b1e2c7a3837506da0c2c3c4837f164a07bc3f5884510562fb42fa85fd1e6e095435c8bfa97db1e243c285cb0b7211cc9d68c99192e19141fd4b258f163d1c73385c10b7215343c4878707020dfc1b68b250bea17f479b82551e961ae4615804d1862044437f87011566308c5f680eb02d12c967a387870f06172c2e385b906fe0db423993ad0f1a1ae479b85f704aa3d2c60c8c1d182a1bfc380811118262f9c55680eb09d91e363c487850d12311c69488690c961e323c5c5fb0bf21e2c9628e9c8f1717042dc854d277219ec1ba836d06161e243c2941703de1fac422882b164a149c5fc92e707fa32a465686a7082a19143c5541785de2c929dcc5f90bf633ca721c0271e1527b64f68b9d9dae296636c8ed293db0dd41b6830b00a617642eb85d10f121e144f68b9d14b22fce33793df0ce12e762e085b90a9a3c747258f1705de08c45198e9d28124af252cc9ed0b8216e42a6837506da0c2c3c485cb1c862e745f993b9046228cc95e84732812296471d94058a4e32a29dcc7890f0a3ce49ec8ba11952191c65653b78bb2174400683aea57b1e143c18c9519361c7c64c4bf38f124efc0f382ef0462395c71d85f70bfa50245ee8e47088e2f025cece4313da08a41ba836d0616014c6f48f4717e608c475985f70bfa50249d6809700ba2e72721c37506fe356e9cd822693db175c2e887890f0a27b4337867100d22fce02985d9000d27b611487890f061ac422185f90be60dd41b6830b0b9617045f98b9d0882501c2e0837506da0c2c2fc87830bf616e42a6878519e627b45928527195e33fe38e8cac964b1b6473149ed8be617ec2fc82290f121e0c35884430b82172c1ba836d06162fcc5ce8441082a0fec679882b108a1fac2dc854d06fe0dec0f393b905de27b40ed8e371ca64edc0e18b2499e73c2c63ec0271d652e762e085b90a9a1e142e585c719fe0fb46ad8c7d252a33cc7888ef51e263b7c1e88b9d0c96321a679ce4319e54a563c2805f191e1c7c6454e438f121e1c7218527195232ac64086490c063caa721cc2f1cad31f62e385cb07da3c7479b8f0b1e7e3bc420c83d118f9356e2e085b90a9a079c6ad82ef1c96395c7218419257a017a6adc5c70b960fb478e8f371e163cfc778841907a22e9267fc5d90ba2172c2e3800d07e20eba679d2bb03da1fac422882b07fe149c72b93b7185f10647214bf386ea0dfc9dc822680a700fc0294b959e4a25be36d8f4280a7014c67f8b211ab6501474e85fd00423bd2029c03b00a524f63c18075185e1c9c6004053807e014a340c67d127a01fc5594055972a19f45c940538ba2175c3c4878500a619c41ba803d06da0c2c1bf8d5b00f233cc12c940512de392ca008f171e3a3c4c119868105de4a5402a8bf280a7356c03c803d00a600fca004053807e014aa0ac7851e8e4efc4bd54139e8e504636c8f4280a70dd401e836d06160dfc6ad807919e60964a02896f1e2e014c340540f807e1532679cd5b00f200f401f8cf2a80b00ec1bf8d5b00f20db401e83f519e60964a02896f0bae17443c487870f0a1e0ca068b210e7e1cf41728515281e) (q (ReplayFast.packedGroup 6 0x2d0c11580530bb2175c3c185cb0b8e16e41bf836d1bd2378412c8de508f6373c3af84130a82375c27384d3088a28cc68e44858f822d0c115837f06da09542428bf300a617642eb8465284e104a650c6dd1df12cc63c48787166131c63028607180d2dee77e80271d491d866188b330c123012242c37f06da2d0c12a87c10456014c2ec85c70b720dec24282c10ec2056c049800716f6139c613d3f701dd2dee2a093948ec3014c2ec85d70f06172c2e385b91bd237846e18de508f6373c118875f082615046eb84e709a630a2242c37f06da2d0c12a87c10456171c2dc8761090a2dec2769429088a309c5fec5d90a8212c2242c0530bb2175c2e585c70b7237846e18de508f608c4222848508251d862e385b91bd21d847a5844509da2dee0ad8c709697056c07a4b2b8f0e1e0c0268d4d0c0a2dea536c5d70ba21e243c286b927663cfa3e0cb4304560dd41b6830b0f82390c6508ca327760bbc3c4878714da0a440da81b317fa2fec3028b2a94db17f430087890f0e0a440d98a6d0cfe32c45a5860927b2320a9ddc5d70ba21e243c28e630ebe013435c8e57276710dc3374ca38bfa18043c385c70b723c0c7a193bf27b20a4415e81b309da38ac53692eb09b2312c3028ca2a59b1b6c7924ca19c860dd41b6830b2599312e3c487870b8e16e465887010dfe312c65082bd09d92cc66128b310c0a308a966c5fd1e160a4415e8e47804a38ca64dca330f121e0c64b867f1935390e1bf836d168609543e0860106ea0c2c11587830bfe2fdc6f48de1276636ea5fbc0530bb2175c3e4c46528551f063e085f71ae51f061bf836d168609549dd8375061608ac3c18e430f8217d4a1892cd17ee3aac71d87c91d5d2fde3c387830b8216e49e98e4718022ff43af94150dfe152ca198bf69c8f0bbc0138e46a7a7009c78352cd86ea0db418580530bb21e0c1c085c70b8216e496693ef004e3aac71d875f05de4f4c2008caf0a4a3a8425884af05220a3c27680eb25aa050c51a54338ba21e1c3c292ae8f831e0c7978e530f823ccc3e4c75f0f91390e7598e431e6d50c602985d90bae50ae2078097282f017400353d3809a01d42eb85d10f121e14337805f0c8a4eba9ddc37506da0c2c5a1878306fe37a46f082591bb636ec2fb93b385de370c6f292ed0ebe30025a1cb9d0456014c2ec85d717e611a42098b430a82314294fc0530bb203bc9fb800698a3382c627c6d9184f1b747934b3d8f121e1c59e8c27189e18146284e0b9e96365e36d8f289ae72c9479b4b438be617e49ec85fb05962d0c7598cd18db23aba5a1c37506da0c2c2fc85f31686009c7858e4705de4bac0e28d969687009c77e4b3d8f121e1c5a08b430c062cf264cc5f90be64f62636c5fb0be60b2a5f9cde913db1b646f2422b8bae17443c487870f0a1e0c2e585c713da08ac6e38ed71d7e31b47678bf30bee17f4a048ec71d763b4c223875f009a34bc35c86031d96333433786b307d92fce76780530bb2175c2e887890f0a3b4c3af804d193217d476386b917e63b2a64cced306fe0db412a837b06ea3a3c7678ebf0b96171c2dc8ebb08e6111ca0e8e0f09da0b0415784d918b931b62e887870f0a17cc2fd85f91d8e3264353941b059631b40ad929118e132662fd85f90be63b1c02985d90ba21e1c3c282cb18da056c049800718e24a44029941698e317640298007017b0e042e3837b051a03b405e810698db3aec769837f06da0dec1ba8e8f0f121e1c2e385b91c1e13b416082af09b231a4633cb3f0c0a31aa115c22b26012e2e5fd872118652db63c28783183a306c434c7210e3e4b9a3f4cb6d16de180c5a9478d8f0e1e0c6858b8a8ec33d1c1188eb2845727b464c8c71045617dc2fe94090ec21e343f481b505220b9436c8868958f1d7c346486983de1f9c44888691e8e3cdc9d692c30d121ae479f47e9a81217f42fb80530f06171c2dc941d013613b422281b327b2319c563875f183a1fa49f34c679e6e4eb460144458f0e1e0c222478d8ec217f42fb8f3325963d0c9ec8c03036a0a4417292c31e761ae43c64c038f121e1c60c8c170c06300a3b0c5fd0bee014c3c387830b8e16e4114941d013613b4362876127b22b1c519875f1a5e013468e8ccd0c064eea5f7c4d91c452b1e2fe85f70bb21e243c38f2f1e0638ac26c8ac7023e12c4792852119a234f43018d3e958f17f43c48787052206cc3f4886f0e423284651860525d521be3c28b790fda335a3f4cd0b27a51d862fe80530452507436285b90b8e13b404d85f70bb21e2479992cb1e864f643b082e5023e4b0c2588f3b1e4e1ae42908d1e8ec34bbc3c4829103661c0c33f8721192d1c0e3c387831a1634ba362c5b90b8e13b43c487831e8e3d2c78593ad1c661364116cd1d0cfe345a115c9ed193231c402987870f06172c2e385b906fe0dec1b682550fd24a7c30085f508e6507427682c1045608b4222cbef088a1c0437f8bea888b1e0c3c38bef04d61c0c614422d86f60db4029941d058216e42e384ed0f0a1e0c9658e2f17ce307460d8c130e3e039ca0d8c15023e2ab2115c37b06da014c1bf8255283a0b042dc85c709da1e0c96693ef283608ac1188a330ebe382c26c8d1c845704243c487850ef235cc7558e2b045608b415784d904d631a46368c5d0ec21c7c2228c670d8a047c43793b3158d50760ad809aa53f) (ReplayFast.packedGroup 6 0x176402980070bea3ccc2eb85d10f121e141c085b906da0a4414681f10ce24b7479d8d010d7205a47178b41152a03649fb89aa83e717e402985d706fe0db41818c5103e54f460a28e1709122df42fc80530bb2175c2e085b906f60db46f0800718a21534232840f27a20b0427284ad074a0f329e8c5d900a6385c00385f5051a34049d0941e9a0317641c085c706f6139407993d1095931462ec8053000e175c1bd836d0606080c148941b05820f0c0488c2696fb17e402985d70b8216e41bf836d0a96151c181820304b61194a0d44899c2e17d42fc814500a617641bd836d1a02314425883c109ca001c1608291051a509c2448eb31e6e3d2c9eb8e328913385c2ec84b107821394a0f837b06da0b042eb80530786104c2fa81450ba250a46f28f331cc63c6471793d3167a149c0f88b7d0d721222a14c75f04d61e3475282af1c45509e1bf837b032a076aa0fce1706f60db416085f50bf23aac7a18f2f1c560b2c9ebc2af1679340602985d706fe0db418182031a02096a6accd5927ae393a6acc5250a42392a5c0c7870f0601346ac860517014a7e3c48785009a354c3908ca89c2f051470b8e538f06175c3c2930a9a471b747904ca199423c2a68ac6b91a3d3446394871d1a452efe3c48785251a3ce46918d1f0c8e2efa610c7890f064a7c7298f210a4a30846a1867f1a79329e3c487831a2132963c287831a36347438f8d14990b1e143c18c851aae329c38f8ca4a833148c68a4b438f062d0c7554c9f8f121e0c7a18f191e4e111c2908c9ea82b070c5ac54098f0e50642698f211c9e1e3429386ff280b2df466e860716fd4e56322805e9c2f385c945cf0b1c3f1b647834e1798fa009c6684d0b8a4e0ffa67bc6091a4d327e9458c14990b1e143c1941f193d2d7637f8b5c96fb1e243c38cdb1aa218245be47618f121e1c3b04c838c0a32125a1cea11c761d7c26985251a8520ae7a184d91c551f263e48e171e0d1f2670f8d0a8e0734bc60c822d8cfe349a115c7890f0608b46094145845605146e38ed30e061b6c761470390561e0c2eb87850f9217f475d8ed30bf63b3c2fb8ec70e7a14fca048ebf27b2320c22381b503622d0c381482b8f923b4c2fe8ebb0bf63b3c2fb8ec70f06175c3c2873d0e7e014c2e385b90a8a047c2a194091d86139c04d84d3036a33da3e4c7830bae1e1439f837f06f60dd41b6886f1d1d051611587c90bee17ec2fe8145105535363c38783009a35343018cd899ef014c3c3809b03622cac536867d16ef31743808d1894db1e243c38d450e0231a20a2c5fd0b8e16e453684e70bf617dc3c393d9172a051467b9395036a06c43c68b3d0e122dda9cac5fd27760af40d9929f2587387c70bcef909ae385a94fc78d166219fc5ba4e1f89a6136470f4b758f122dd267bc5f709ab1b6c79041458f06175c3c2873f0e7a17ec2fe830714da17640298007172a17dc9ec85c70b72139c2e085490ba21e247998f071e4e0514200866f25423cec35c8cd309aa38bc15e93f701e505163c185d70f0a1cfc1838e6314da17f478382e50e7a14542e385b909ce320c11481ef0fd621143de8115004a051494f8e2e99630af407a4a6d8f06175c3c2873f060e17f42fd85f70e7a145417285cb0b7214fc23993d914da320c11481b50362328c5a1878c99473c449f392e6990717640298007070216e41bf837b06da026c0b482bd272a0a32536c5cb0b721e0c2eb87850e7a14fc23985150e7e0b943c48f191e664b2c7a18f07254233dc973482b8f06175c3c2873d0b9616e46f28ddb1bc211ec6e7882b1ba614fc36d8dd690571e0c2eb87850e7e0b943c48787088e4b0c6ee86b9009a1be469347c98f06175c3c2822b0e7a1cfc02985d90b8216e41bf836d14da320c12a8cb110560c1c5908eaf19461f242a44ca38f06175c3c2873f060e2c842fa8ea50e7a17443c3853f1d3a0b2c9e9929119454f4e2ec8053000e17d41c085cb0b8e16e41b6809b02d2139425683c707420fca651c7830bae1e1439e85150e7e0b943c4878708860efc1e192e7167a1e3433f8709282920ae2eb87830f0a1cfc39e8515190632c4172830716423abc74c882b19463a72415c44725ce4b0c1ff93af105621143f581ed040e4e6c7354cb190de3aaa641c7830bae1e1439f83071642320c7574ca38a7e1b6c7504c838be61e0c2eb87850e7e0c1c5908ea50bf217443c393d905961e34377828716871c1c59e4a6d8f06175c3c2822b0e7e370c437c307164108ae1158b9c8f831e343c48787090a1c849758cb10c12320a242c7890f0e1e14a02422b968608ac2e385b90f8212142fb85fd19460af40d984ed17fa4f64536886f2821342e79384d51c5d29b62dc85c709da1e247a38f0b1e6e3d2c71984d914da2dd65ba87ed19a533ae2dc85c709da37a46f08ddb1bca373c6db875f09b22caa651c4850bfa17dc3e08b430456014c2ec8ca327b2001c9dd81b127a62ff45a59427285221be592886f0f1a1d7c7938e2f09aa3c1a3c6c7870f060134685878d0c0e33aa437cb2b0e3a21baa14c7871e063cbc7a18f25167a134c5958b778e022ddc3f68cd4a84f17f42fb87890f0e3d1c7858f371e962cf479484d3165629b4a0ac7011a894f4e2e385b909da056c05e53bb8bb2014c003828d06fe0dec9cac1b7032a4db2721c4cf0dd9328e24285fd0f82))) (q (ReplayFast.packedGroup 6 0xdfc2fc825b0bea17644b583c115f228cc22687611e22104c5b5c0c50bfa394c5be4af9818a17e45ca496b928e051403c80c50bfa0db41bf85f904b61e243c1896b1466308c33e8c2892d7251c0a28079018a17f41b6837f0bf2096c2fa8f2f1662021c06285f91e4a014c2eb814500f217f41b6837f04b6080c1c085c10b72394c1818f470a964e0c72d8525160d251e02985d7028a01e406285fd06da0dfc2fc825b03fe17d42ec85d1189a014c2eb814500f203142fe836d06fe17e412d82030bea1e0c2448af907822dac4b58ea51e6608d460e875f128e3cda4b5cca70f121e1c4b5878c96d717f42fc85f51d563cbc61287e895f31e243c38b6b1a2e346411586051e5d12260a280790bfa0db41bf85f904b617d43c183bf07861fb47528f2f1e6608d4614875f1ca63cda062c14500f2171c2dc837f06da03142fb85fb09ce122412c8af91a7e2d745ba8233177e113c7838445036631769ec8760977f051406285fb15f22dd42448b5d046617dc69f837f06da01e412c85b90b9611ec3c485c7182e300c35c83ed1a624b1a57cc145018a17ec2dc80790b8e139c1bf836d0912096457c81b327752be62dc85cb028a01e42fd847b15f217dc49c85c707e21fb257cc5fb0bee1e243c387831a2e347468c822b1e863cbc380860518ba06cc5b5493f927e01fc55c496b8fd233dc60149399dfa113c7974919828a014c2eb81ff1272018c48c8af900fa25aa5dec7890f0e1e143c18c931a2e347468c8d1b16d618143908f3696ef2ddc68e4b7596ea3d0a48cc081010e2462244c0c500a6175c2448e530b8e16e406284e70b96051403c85fb08f617dc02985d70ba21e243c285c10606152c98681f31a3e34840f88671177e2ef469f8c51258e356468a4bbd96822ef479f4d218b8e16e427387850f064a9460e8c1b182a1c7c6284d1f8b7217042a585c709ce1e243c3878304524a946288d591a42347c69286ff0cfe3d0a952c22b16823d1a3b0c7870ec133de33f8cf68fd31e243c387e896bb2d747694e178a8a1cf2641c78719064baa628cf0b18a23d2a5fbcbf71d5d2ef63c487851a2e346c3238bbc9a7f3bf479984d31e41334e74c844f1d5531c636e8f46984b07146d34c0786ea0db4590830a927301e41c085cb06fe304c557807f015624e20f9ca6d03e63c0a5bfc5b90b82152c3c48787182e306460a8b2f1ab2181479b40c58bae1e143c180c51d5e3c9c5bf8b3590de1cfa3b0c76118e22cd43018b2c96ff1b747a54b5996fe180c5ac4b418f0a1e0c2e085b91a3a346c65287210a960c0c64940c58b8e16e4273814500f20dfc1b680c504a62d046338c07184933163c4878518ff305c3238c1a984b1e1c3c18c290df23092633cc67045e08d47674c67a7f23a425a0c1450b8e16e427385f319320b2c5a08c07803e2fde74c84d31d412d7676184d31d752d065bd87ed8f0e1fb45a04b578bae17443c4878506fe0dd49d98226818b174495280c494db11342278ef484df1e143c1930a818b16e40a2807900a6175c2e887870f0a17041bf836d018a096c353826f04020c14181854b261a4a441c0814500f24e0c2dc837f06f617cc0ed85c709ce03d49618b7b0f0e2cac5368c670b7217042a5878717ee1c046ac8d3e84df0dfc1bd814500f20db4062825b0be6076c353867b0b8e16e427380530bb2175c3c387850b8207c49d28c99180e151c207806304de2d5c5ae8e991dfa3c2c73b878d03861bfc9758b6f8e422e225aec37f06f6076c3c383b709a63ca47908ea11cfa1f040e1860316dd2d5e1bf837b03b61fb4240c6d91e6d09be1bf837b03b61e1c1378b5709a63a6477e84811ced2d5e1bf837b03b61e1c7908ea11cfa12063c681c316b909be3c487870f0a1e0c6628cd919a6335c66a8b5718fe25642408605059e09bc19b831302ee4c0a603c0530bb24c346038d01825201940034c0786fe0dec0ed8787180e385c6808e991dfa3c2c73b878d1ab2070c37f8b7e9c2f32143f68f36980f0dfc1bd81db028a301c6808e991dfa3c2c73b8d5928293406a048c5189a63ca2603cc85198a3c2c2248f1c97ef3acc1578e32818b014c2eb8203018a2d0e1438b4297e716e42e5807908f63d1c7818f1716ea11246524b759e06134c7924b438f0a17443c386ee8fdb1e1c5ba87ed28492a565778c0700fa2572062c5b90b82014c98485d704060c0c2a585c709ce051422280c50cf608d474c8b431d65031602993090bae080c18181ff018a17cc96641f388923c5a062c5c70b72139c222814500f217042a580530bb2175c3c487830b9617fc3588475082201a402985d90bae16e42e0854b08222a54035806306fe0dec0ed84e9018a2cf426a40c588061e1c3c181f30f1a03145b04a958b96171c1f6839b152907ce380870919a905162eb87850f06051498581f2952b174496f41f397e607cc0a280530bae17443c38785048a07fc101929115292d065ba8cd50c0a2d5a54ac37b051a4e340db4489840606d414841f3828a175c3c287832616385c2fa814500a617642eb85c10b720dec1b6848916fa07cc2a68a950db237a42328007081e2d042ec8053000e0e042dc836d051a34040b4805d01292a5624485c10b72051470b81f30a9a4f445be85f500a617641bd836d1bca3abc165846517ee001c54a8b41858213949d083c6952b) (q (ReplayFast.packedGroup 6 0xc2c54b8b43828a007c6694af99d76113c7674a978f0a1e0c60e8c1b17ea1c84679478b828a02b43e08c67018a175c3c2878303e61e2c39f873d27222a5617285151d224b9c74e478b828a1f040f980ad18ce16e42e5807908f61e2c7678cef1da51f0629285f316f51496300837f06da02b40a2807904a6014c2ec85250bf21f02292c5250c020dfc1b680ad028a01e41298ed31d5e08bc62e45258c020dfc1b680ad028a01e412980530bb2175c2928c790f83319c57c452586fe0db4056814500f2094ca0085250bf20efc63387608a4b2dac062860106fe0db4056814500f2094c02985d90bae171c2dc852517fa1504276841127b21d843e08a9501d604940338006952b031430093d90f1a150459e8701152a014c2ec85d7018a1504208843108052a563c3878519d21c7c66e45258c020dfc1b680ad028a01e412983810b960dd49c1830b27b21d843e080ab0a491f0676b822f1d6514963b087870f822a5430186070a492a563e0878d0f0e1e1454b8a9495df0c2439f496b9e061ae477f47e99056136435c8e26815b02b42fe85b90b96051403c85fb08f617dc24487e91e663c1c7a1844f09011fa605685fd028a17dc3f480211df91fa605680c5091217f42dc85cb028a01e42fd847b00a617642eb83810b8e0dec3c6848103e624649c187e9036a0a3459e87090fda13b407689119bde041a3f4c381028a01e42eb85d900a6031405685fd0b72172c2fd847b090207cc48c9383081e1e240ff876100c60204043891d122e181c48844898bfa17dc9ec40ad828a01e41b6837f015a096c2f984891d4a17e474c86a7018a014c2ec85d70f0e1e141c08e5319323acc3c6848108923a74207891927062bbc59e8b4304021f0403187e90c0e180c4b547e98f821e343c387850fd12bbe0a280790bae176402980c506da0dfc056825b0d4e12242fc8e990be63a9464c848108923a742098eaf0f1a1c24a1987ec8fd31fa454bcc830c0a1c845af496b96de2d324a2c6d91e151fa6577807f12b912063c487e9090218243028cc689031e243c38d270c0e33221e6c9450fd902b605684891d5d02b606285d7015a12042fa83cd088a2a5c1e093910ec23a921e6c37b06da0b0406284e500a6175c10185d912d60f3254bc5f50bf2031422283c109ca1d8479794291e6d25ae2e887870f0a0f0c4b54947986a0fb248cc541082512062eb80ad00a6080c2e887870f0a24642f992910b72172c0a2807908f603142eb80530bb217443c38785088a249c24081f2924f2f9c3c38783183a1c0460c4919815a17fc54b8c990ec102b605685f50b72172c0a280790be611ec02985d704061e0c1c0837f1ca60c0c9c184891d56334c7598d490ebe01f405589708913007c0a24481a55e104a056c4810bf2051472980ad1d563a9475989470ebe0efc3c640ad8702051403c80530bae080c1819383018a12042fc81ff0bb20dec1b682351e5e122405682c109ca0f3600383c7095a0e841e640ad80a6175c0ff80c50702051403c820306064e0c2fc82351e5e122472985d90f0e17042dc8b7d096224642a6840f00c6249c37f80ac96fb17e406283c109ca2cf41578e2a92330e040a2807900a6175c10183032706031472985d90b8216e42588919081e1532244c145046a17e402985d90f0e0efc244878d000e1bfc02d8c250a492dae06285d7166b1e143c1853f0e791206729848109ab1b6475944819ca613542404a979ca6120226ac381028a01e402985d704060c0c9c184d4817f001c05f80ee928b1c2459e49278a4a06a4566807d1289149654b807d124d13562ff85d10f0e1e1464c92910f1a051403c87870702172c1bf8b3d03521c0454b807d0156249a062c4d5018a17f42fa82ca89ab051406285fd0bf21494633807906da0dfc12d85f500a6176426a8f3315f32e343b046fb8f121e1c5978c190c0a305a26acb3515f2051406285fd0bf2149463384d500f20db41bf825b0f0e1e0c5b58b7d0df630e25bec7890f0e1bfc33e8c3096d71e1c3c18c1d0dfe306259ac145018a17f42fc852518ce01e41b6837f04b617d41df8761003e3a92292c14500f203142fe836d06fe17e412d85f500a617642eb85d103fe313429249478f0e1e0c51982351d4a3abc759875f009a34bc3028b708a4b251c29280530bae051403c80c50bfa0db41bf85f904b6080c2fa85c10b72394c181854b261a2cd411a8b7f089a3c4478e8f190ebe35645c04b359d4a3abc7508e9d1d6614843af8b80928f03142fc84d51e863c9426b8e2b00a6175c0a280790bfa0db41bf825b040613442e887870f0a0e041819383252203d2292c0530bae051403c80c50bfa0db41bf85f904b607fc2fa85d90ba20efc62680530bae051403c80c50bfa0db41bf85f904b6080c26a84d10bea17443c387850a4a251c11a87611e6625ae9488444928f3a94757878d0ebe4c24759452580a6175c0a28079018a17f41b6837f0bf2096c10184d50bea1e1c7a18f251e5e1e3437f8e5306062dac7a38e5b0a4a501226ac0c50bfa0dfc2fa837b03c2051406285fd0bf2251c633807906da0dfc12d85f512d60f043b084d51e6525ae0a280790bfa0db41bf85f904b617d42eb87850f0630a45988ea51e5e3ccc3af8b351e6d251e06285fd06fe17d41bd81e1128e110c02985d7028a01e406285fd06da) (ReplayFast.packedGroup 6 0xe8e1e687e90a3a18fc02584890716135402985cb0b8e16e41bf837b0bba251c23d840f12320e8c27682bd000e06ec0ccc19903c50e8e2dc836d070205ac062838b095a0e8c658878316822b9c2278de51b962e043af83d119b12d067998e230ebe13645a04ae78b720db41c0816b16e21d7c6f28e631c5e3bb40a383d115cd2dc63c38783009a34bc3018ccc928f014c1228b7b0371147631f83b70b96171c1bf837b1d4a3abc3af804d0d723a9c28e81db0f1a0fb42f492ce8fd30edc24483cd0b9613542dc8473128e0e2c38d85c70b822dbc14882bd09da12c42a6804716e22dfc46e8b7d17261fa45f78f328fd31ae43f48f3a972718cc10d82009703379426c8db696ff07cc2238dd296fb1e143c18d1b19261c8468e49478f0e1e0c2e585c71d4a3abc74e875f088e01346978603128e33325bdc37f06f609140ff819303c52dc6122809703f6016c0034b6f8716014c1c085c70b8216e41bd836d0606153425784b109da0af45ab81bd051a05ac0fb92d5020e03b25a0c7830b96171c0268d1d089e376c6a686b907da03149678ddc922317042dc871b0a8e171c2738bf71d3a111c6524489922218fc5a08b2b09112d062e085b90e3618fc2a386330b8e139c26a87890f0a3c945ba8f391e2e321429081f51a7a35043238bca9223171c2dc84e707020dec4bd848916560e240258b410f920af4079891105192d06029897b09122cac1c485dd0096171c2dc84e70e3613542e58b6f04060914148847b035e0af45a0844f19d52dbe02583890e3613542e585c10b720c0c2a5930d082211ec0628245184207fc0c9866b16d701a49f04b57848a06f2595c5c70b72139c26a80530702172c2398a470f920af40de80f5048a4ed49c14a478b8216e438d85470f063294642844706063c646ac875f1a8512262e385b909ce0edc1bf837b1d4a3abc5fb875f09122caa222c3030a950ede3c28783076e174c2228027148e3c2a5a6c3d51b5d2d0e2f683ec960350a47994445804e3bf426a8f030e360edc2e981a70b96171c1bf837b1e0e11143af851d0bd2076c1f6878c95f334446924a958712315246dd2bd1aae236a4bdc4d5272d237602687890f0a2c0246dc7850f0625ea1dbc5cb09aa16e446e863f08e618f43198445076e236c1c581a70f121e1c3c28303119e2be478e8f471e963cdc79f93ad152a1ae469386ff255e345a57cc5cb09aa16e423987890f0a504457c8f331e323cec22386b9009a2c0664b87211a512be62e585b908e6069c3af8b25152b01343c3878306fe0dec35c8f13088e34bc302848916e123761db838b12e1236e02983b70716177459084d50c66009c22243cd89aa50421dbc1a709aa17042dc83b70bb618f431f8547079a233e023837f06f60db41818291025604a4160815b000e096c03281fa879b13541db863d0c660f34222cf031e0e3bf4785896b0ebe01321e6c5c10b720edc31f863d0a8e18cc2e384e709aa382c6ac83cd190a4a7c5ba8d3f0d724b1a1e6c3b70c7e069c31e87870f0a07e494885cb09aa16e42398e0b0b82151c64f85c709ce0dfc1bd84452736347c0ed93e727b20f321dbc1a70b96171c4b8838507da00141c484d50b8216e41bf837b06da09bc2a383b7060604ac1018c4505210ede2e085b90712151c3c183b71e063c1c785875f1ab223721dbc5c10b720e242a385cb08e6171c2738e0b1ab2233c46c83b711b525c602985dc928b0dfc1bd81d892731e143c18e16924f17842ee44d580a61e0c3c486390d5a092c5a284d51bca007c75744d580a618e41378b4509aa18e4137802712891f06375828c8a4b0dfc1bd819703b50f361e6878c89134e6c0ed40c58b96171c1ce83ec815b063c3774053815a014c2ec837f06f603142fb81b3000e0a340ca81e2828b3aec76383d11d6d0316056837f06f603142fa81e0818b12245a18145091214942dc85cb00f211ec06280530bb2175c3e08919124e175c3c28783060e1cfa3e0c1450912149463385b90b9601e423d878506da0dfc12d8c1b0f0630742eb85d10f120dd43e0830b17ea24e439086711726331479f493986ea14941b681450912319c3e0830b051e02b4493818f16ad1f0606285d70f0a1e0c39f873d27222dac54a478b960201f44b845258912014c2eb814500f20db41bf825b040617443c387852522051403c80530bae12241b6837f04b607fc056837b27160a32244cc6d015909ae3c3878309124adc13544898dfe1c2462f40ad8a4a17f42dc85cb028a01e42fd847b0bee02b42eb87850f0612243c5873f0e7a2dac172851503e612047638f2f0466328a3c5c52509120dfc056836d028a01e42fd82590bfa16e42e5847b0bee1e0c3c587611e5e24e47998f370ebe30723c5c5250bf617dc05681450f163b1c1198f2e8f17149406284890bfa16e42e5814500f217ec23d80ad00a617642eb838106ea0db43c6848103e6021c57c8a3312324efc7a193830616312c975860715a5149629280c50bae1e2c2fa8ea5272235ca3c5c0ad018a051403c80530bb2175c3c287830b9616e43e0847b0f16246449385430e79249e2dc85cb028a01e423d837f06da094c63381f3124e2a5e78c8f4b16da3b4a493c5b90b96051403c847b0f0e17443c2892725222a5a3c5c145015a1f0463385b90b9601e423d837f06da094c1ba878b16d6))))) (q (q (q (ReplayFast.packedGroup 6 0x8cc0f54c238bea308a614c01b1ed5309622383ba98470f941e54c21a5ae07aa60cc3850bc61772609d2b107f5300e28a83fc97fb08bc0f54bf785ee0a3a17cc2f906020e0a5f9c79317df0b940f6488391062f9e9e5874c977f10641ca4bbd840e2e025cdc2930de52e4e154891895cf2b9c1e44b81839606225bfc1ed031a228e17288a296fb00ec9644b7b84a206e25bbc1bd037608a40df878f03d52dc615e829096df0af49d84b5d83d606fc11481b8968b00ec0068385000d2d061c292e0965718d41c385f925f52be642788aa95df17c400983b291c70e1c4714ae788860fea48cc307051d238e005938e91470a4c14748978d8621d4424408d87160232448c33726fd1a063418680911f0794a0647958efa1e52443c1731ac921fe3be93d4828b03140a2487780922462430c0c516b9215e27c8c7690ab1df44714851818a4fba422c17318b5204616d932a8e271dfc38947118efe1c4209ac173026904ce0b98132826f05cc09b47678ef61d9a3b4c77b0ed102760bb809c8e1f1dfc387474b8efa1d2a051c1770145027e0bb809e8d8f1e0436340ff82ea03fa07dc17501f503f60ba80fc8e9b1df43a647518efa1d423a4c77d0e911d3e3be874e8d871e0436148039022200a3fac8110fe9210642888409043214441047cf90a21f3a3dec8450f791ebe42287ae906321dc41847f190ee1fc241dc88710751ffe44b87fe8053228c014483f914620fa429c87f10c1213644888569097223c42a45b190a616c2424c84d0b61211e42585b0901b21242d8480b908e16c21b1c80d06c51e7e405836280531e7c0144a478f12014c3c186aa92f71e1c3c4805327f9251e1c2929c82a705c40a9415582e205520abc17102ad02860bb80a082b305c40ac49118f0630ea46bc787269113a600684e8910b0e1444248098712202205dc1770175233e3c093dc901f0e146fe480580a64d6a3fec50926e51fde16d938a8fd3002c97e47e3870a4d0a3d6ca3325dd02ae0bf80aa828705ec0a143af870a0eba207c389081d05b60bc816c82d305e40b446d58f121b52369c7890da50eb61c283ac87670e141d944ad871612b2255c38b09550eae1c283aa87970e1c1e543c7870e0f1a1e4c387079112be1c584ae89630e2c258440b8712102a209c3890825041e0be8106820705f4081440d87121032208c38908211dde3c187768e331e1c38c416782f2059a0b5c17902d51dd63c187748ee71e0c3b947718f061dc23adc7850eb51bde01e8b928d8b012c98645db818a3aea28ec5fb1689136644387e289ab1adc22186ae89130d8c2d89357101d11f61b182f10ffa201223bc80506c511161b18811101d0f360ad8094876f17e423793868747056c9c943a18082507212ec47d0b6e11da12bc25706d209720fbc4b3072d0316062863d03ed04ae46480530f121e1c5cd8622818b03141d088c90256014c3c4878703ee174c3118c3517350e86095838b018a135402987830b9616e41bf836d07463c0c7858f071d321d7c2f085dd0c7e0e842398dcf04b607cc11a8c1c87470e8c31f81f68747014c3c380c50f1207dc2e9862309aa17042dc837f06da0e8412d83a30a9a011c181828f0dee07ea1d1c1f7074204ac2e584d50b7211cc1c58783119e009c7578eb31d563a7471d8dc319a632e21d0c12b00a61e1c06287890ba6188c1c585c10b720dfc1bd804307421534181828f000e06540ec43a18086014c3c380c50f12174c310812b0716172c2e384af000e0e841f7426b91461fda115c75f1e3907de095838b079904ae0fb8389025618f41e641f78b7204ac31e87850f0617040fb8aef0a9107de095863d0f0a1e0c39e412b994209ac115863f025607da135c22b00a61e1c06287890ba6188c2ed81f711924a745cd41f78b721704115863f0a8e172c26a84730bb6233c0fb8489004e2442115c22b0b72172c26a83b708f6170409583890096103c209854b06064f7c100412b8b72172c26a847b0b8e139c1c085c106da151c1d18b2b16fe3d2c244826b008e0c0c15e816d02550e8e2e085b90a8e171c2738f4317e63782115c3b709aa0db41bf825b0b72172c23d85c104560e240258413088a080a115c3b709aa0db41bf825b0b72172c23d85c709ce0e8c7a38c5116fe08aa1d1c3a303ed0ede1db8389079b03140298926876f17042dc85470b96135423980430b8e139c0fb83a318a23c7424493ad0606235c6808200874717042dc85470b96135423985c709ce1e143c18a47045a111c46d83031ab22be2116cf1909a63c320fbc4d512f63d1a062c26f018a4a2a0ccc0430f5903161e6863f00960e241d183b709aa014c2e585c70b7209bc7a58f471e6e3acc2ee894708f637a4207844f018a08b427682bd0522014c1bf837b037a06ec0fb8199000d08b613587890f0e12045b881af0456300c37f822c8913172c2dc84731e3a4eb43f443cd876e0e8c1e685cb09aa16e423985c704de3d2c78e8489275a2dbc14882bd09da38cc36284d9182606bc5de4489874609bc7a58489076e0f342e584d50b7211cc2e384e70a3a2dfc62892a50fd209ac0d7830317791fa62dc85c10a92171c2738f1d1e523144a0c8e668a3b171c2dc84e70b9613542398043048a4c2478e8c51275a4a92244c3a309aa09bc7a343cd9d6609be31e826e84d709ac3c3878316ed) (q (ReplayFast.packedGroup 6 0x4bbc1ba836d01960c2c17488f31a92243c279c7890f0a13ca487c71b06da0dd4065830b14da4bbc17488f30082024c04b815b023e12c41de87d900a60a1c0de939b12f64e0c3c68b0091e7014c2e585b908f21f442dc836d02da172c1bf89ed01561e0c479893f183923ce3c18a330f150ba638d836d06ea032c18582e9050e17049cb8a6d070e1e1c3c285c71ac2502a46dd3cb10190ba638d85b906da0dd4065830b14da0e1c97780530b96171c0de88db09d602f423c82e9079102f60ad80bd2731236e38d836d06ea032c185805314da06f41e582e9870e0dfc1bd803b000e4e8400585df03b2339a065c29114b21c6c536838725de014c3c487850b96171c2e085b9184e0af4065854709d64e1c23c88db0082001c174812891b7170438d85b90a8e171c2758c850f06356465782ef1cc6393c26b8e048197309c15e8a6d14b20e1c97787890f0a172c2dc836d051e032c5a78169127a28cc46d84790072024c00384f380b6017433a40cb8f121e146b280cb05d301940338674819700ec2dc836d0252048c0b685c10e3616e42a6810900a629b40dc804d0c861e1c3c2878306fe0dec03c8d49032a4fdc0f185e70dda1804254938719a2022408c82e9019625cc467842101750ba603a804d0f0e1e0c65b8a8712fe0ba448740cb86f60dfc0f1860100ea01343c184f301960d6c168898f11e6243e2b18135119e21d43e240cb86f60dfc0f1860100ea01343c1887f0196243c4448875119d3346020812300b2024a613ca590e3629b497780530b9617042dc837b06da0b046688231127a15342a387d109ca11e40ad8c271a912b2e33f8aca98734a643f5470398721e243c387830e054e5e53683870bd2014c2ee862f269a365e7a58c351b2d4d361c68c2d8db21b74a114c018db23c72565c7211859270e4e180db15952fd65fa87890f064d34600538386fe0dec9b652ed86fe0dec1ba836d25da4e3474753578606080a9a6c67d17f54b769c18f369b9f4b747974a6da69a177c53687870f12014c31193570c4129b653692ef2686373c0f98de1269a177c9c7c9470255373e9778a6d269a177c09593431e2e1e242e585b908e603143c2843d001a19bc1d989470c5e4e3a5b6c44d088e373a428c0c506fe0dec1ba836d10a22db463ec0271d1d2db69c68b6d18f94e3611982311b8521462ed885116da3c2a536c7870f12014c9a685df0c46188453693578f121e142e585c706fe0dec1f781d9087a4d5a536d38d0f124d342ef85cb25de16e49a184730f0a04ac21e800d0cde0ecc3178947272e176c6e78f0b14da08cc5b653978b9616e423980c5088e4e3e5a285b906ea0db4966830b11b6223e76b888f1bd14e369a1930d9dea006c6cd40558f121e0c02a4c83882a19d2603cf2f1d9e014c3c481b91d564c345908c0716b64efc64148a990ea22a29a6d34d0bd2172c2e3800d087a0fc41d7538b8c5e2d029c1c75f1e654dce3c487850c5e19bc3388415040a4dcc0f54c3994661e243c38783186219f461c537f9e223bd41e88edea6e71e143c187eb254e0ff428a873ca69b171c2e583ed25de16e49a18473269a4d6e2018c04a69b4d0c9778eeb1e2e3c0c79783d1269a3a1c9ad83950f0a1e0c40b882907fa14549b18f470c5e1cf29b1c7230e5201d29adc7890f0a10549abc2230ce94d369778eeb1e060f443c387850bce4d143c853478f0e1e149a353458396369a02ad34900aa2e62740c37f06f60dd41b68e81268a0f4473b534994661e243c18bc10cfe2f12653c3d111293026318803f086e103a602c7890f06329c5198c050cfa30229a1c5e7071218c44b8532b8bd61772986cda71e5e07147554d8b80a606e46c5930b9cd63a047438e6f04621d8297ec0530372362c6c38e6b038a3a026c5d2fd1b42070c6c552fd8382072c75252ef80a61e243c1862d0d594bae31686aaa5c318c420752dd8bbe339a96ac89d0ea14b3e16c8718a59b15942a652c380260eba57bc5d30bae0fa41e585050c4129ae57b810b14d54afe12b825904ea06ea95ec34f02d54ade00693689b9737246e585cea54b008c7b7529d8a8612ba948c0191fc14a2e00c80231ee13aee22383fa9d43388c71083829d33141c0834e918e9a394e9e588069c9b10641cc8e3b87fa12cc28a84ae908312cc256480185e214a442088009c2f17cc2ee43918c060e426fec543096137be153828e9acb0e2c9c74d4987164e626a1c32904e60e0a6a0c5f9079134fe7278e4d070534f637487429a6312649ba4d2f853e2fda692c27f0da534762fb8d1c82bb05749c94d21a6aa1c4a0aec15d0581347e24983c89a3b074c0dc4d1ba69a1da25dfc3d7177d345e41483fc9a2b002c94d4c5198a220b2688c5d1079134063c9886c99ef13943e883cb09220f2c25883e9194101de03b800100e533ce25784ad09b63282677c45b189933ae3a1873f069a244266cc1af16ed334e22d83e707913326149818699731f5494781ec994b0f9c1f48ca1096212bc27084c10b9d2b9e1e78ae6994314bc29c85ce993f00341d74c99a38e08bc83642b7898612b20ebc5f703ae0adc0dd4c9789321b4a649c4930da531e62e284ea98ef18d45a04c6d8d72183262fc5f7048231760ea81b898b704940bd936298ab4afc1fd4c518f2607aa626c3e10791312e2fa83e5079131160e081889877) (ReplayFast.packedGroup 6 0x4d3422043b1882a106447083b1075d23864708eea91e70dfc1bd82150a3a076a470c7850f0e2f7c47080cb00a60dfc1ba85dd0dde18e4442c18f044d1d863b08edf07ae366a1d8c37f06f60ec23b0c6dd27c9032e9a180cb0f0a1e0c44287611e3922169a180cb25a50ba63c28783190d032e44280cb0c5a23ca065c2e9079e2d6406547d9a5ca0fea065cb37110a032c54385cb268616e423c808f070e001c44280cb0fb22c0454385cb268616e423c809127ee31ee15e80ec8fb30ba43ec837f06f64e6c0f18c8318f631444428a8708860ba406582290f0a1e0c6428daf0c5e321e39e873f0a2a0b949734c8587ae005c7094c839b42005c7114c7b910a2a1c22182e9079e032c114878d184e21a4628ceb707ae363a613c3cf0f0e1e1424286070c062e22543c2e9079e237602983c8910b1f6417488850bd2100a442c0cb045222142ed88dd26e63c2a46ece1f110b23745438c270fb20ba49a1888527ce111c1e88eeb070a25c43178c2d2759221606582290f121e1463d8c510fb20ba41e78c830cba22142014c838f121e1433a87d905d210f42014c7b8fb20ba41e7814516b310f44424a87a686172c2dc847308ea18b49f548dd818a1f6417480cb04521e243c2837f06da09543168c27275619c42218415040a2a5c21e81448fb30ba41e780530f121e1c2ef862085d30ba43ec87ab018a17a4065837f06da10f49d5894704b11f661748a87186a3c843ec862f0dba3cda3ecc2e900a62d02174c053166e1f6446e838705d2110c61383c92742001c065837f06da2d62174d343150e1f647888b371d8e0ba440b8ee50f0e1e142f381f783ee1bb2174c0cb04521e243c2928f105207ac17483fa91bb2a1c3ec8c7b0bce237263dd3430886309c9f348dd950e2cdc3ec8ec726863c4406582290f121e1446e8c518ce219bc1028415152d23762e385cb0fb20fb45438b371d8e4d0c78880cb04521e143c185b90c5a18bc2398f37199a21a466547d980a61e243c385cb0b8e177c31083ef0fb210543c3878900a6177c31180cb166e2c040d788c90f0a237475b8e7316ee0814338862f185a3bc246ec7870f12014c2ef8623160223240df878518a20814338862f18f623741ca4c7b86fe0dec1ba836d1d161b647444c51819608a45c581eb072a204c3f24b8b912a39ba3eccb370196177c3c287890cea08143c380530c462c040d788c9037e1f64376829309660a441728b37019608a40298b8b1d6e2ddc7394b8ba4fe0e5c7378817251e07a259bc21b166d2cc62e085b90952151a543c0cb0f0a1e0c5c58b31150e18bc62893c10e7e07c496d4c51819608a42f39372950f2cc45438c338db63d2a598ca870f0e1e145988f290bce30d477886ed09660e5c40d927927363a349a381cb1b5d309e02987890f064baa60ece0f057a4b8a598c7830f0a1d86317873d0e7e4d0c2e085b9166218bc1c5876097172a1c9a180531e323c7431786db1e1a0e2c2794b8385260a325bec73f0e7a2cc61838548950f4d345434a9798a20fea543ca97150e07942e385cb0c020fb406593a1070e0dfc1b68007166218b45acc03904b12cc62e385cb0c020fb41c381e501964e84003871b2686014c3c487830b8216e41bf836d007200ec12c854d0d560ef42588c4e9603032c02987890f060dfc1b6825504a618b423786aa952f2a1c3008a590dee18cc06587890f0a172c2e381f10cea19c41ce83f2910b00344424a87950e0e1c30080cb00a61e1c3c2837f06f60db42f38b010dde1774316825516622a5c143939b03c606ea598ca871662179c02983cb0f0e1e1437684a90f06338438e8cde969f31ec7674b31950e0e1c38d860126861e243c385c10b720dfc1bd85471662337466d860516b22ce69cd81e29663179c9a187870f0a171c2e08d5910321bb45be84ce952f355c3c28783152d2c062f38053159718cc2ee4a9799121c7c643422d845a3bd2543c6d9018a4d0c06582291e323b4c5438bed26c64b9a543d3431e32014c3c4878308864bac96548a991521b0a536c0530f121e0c1bf836d04aa094c23486aa93db38cc4c7c01d1bd125fe9e2839492f71194604497380a61e243c184630d55032e2f380cb0c6229b41c38970819729b41c38053019618cc279493f8c66086c01e81fe8df7113437d490f8c5e13ca065c0cb0c5e29b4479c3870ec3014c279c5e70bb9032e9cd80cb14da0dfc1bd84f30bbe339c6d781d900a606f415e80171c6513ce9cd80cb1d1a3b5c2798a6d0f121e0c1bf837b1e6e23cc75981db0462070c3b08b3317062ce433e86fb077a2cc437f8f4a91e74e6c029837f06f6078c0dc48dd903649e49a344f3819629b41c392ef00a61e143c18ecf1e8e18bc39f82e509e64cac74344f389e64f0410286818f1e07b2279ca6d25de06fc9a28dce8197032c97794108197243c02984f301964bb40de82bd11e5032e06585cb25de16e448784f308f223749ff875f0f121e1449f867d18661c7c615811f0d02379249fc5cb25de16e448784f308f2032c3af871b152d23763af871b11ba24f433e8a96927b1e243c28b8a91bb28cc33f88dc921f032c38d87890f0a0dd41b6830b169e243c6ab871f196619fc5ff490f8f0a4a7c33f8acb17f113ce53683870082001c279809302b623ce065875f1c5e005c6d542e9840a320a065c71b14da))) (q (ReplayFast.packedGroup 6 0x1b0606580530b96170422083850bba2ccc7a546bf8f121e1c3c28ce3175233a435f86c10e3a191465f806b00c629844ae8563063e1d3444d87990042027a415c0cb0f121e1c3c285cb0b8e17042dc87050df233546718ce909ce191461a8441197d1fb6065878306fe0dd43c68885175908b606280bd0c02032c3c487870f0a172c2e3837f06ea3c4c75f8f190db63c3461a939b0dde1bb476f83ed044e39ec14984b3040e49fc5d38605175107d632581ea817b234c2e581450b7207d4029822d0716177431a8473017a1fb426884b10e76150c1488b2112d63c0c75582bd105525ae06283cf06fe0db43818255035e1e3459e848091a7051477a83d51b351fb60a285cb0b7207d4029822d0716177431a8473017a1e243c385c711a6351469384ed259625ac78183d50fd925ae3c38789009a03141bf836d0e062ce412a48d3828a07d4029822d0716177431a80cb12d60f546d386b91b451fb62238da6845b07d40a280bd079e032c3c487870f0a172c2e385b909ce2d3431a8473045a35146a58d4d1a3219f479c8f170c8a234a116c5cb0b7211cc3f6822c969b1e143c185c10b722df259ec7052595234e2dc81450b8e139c0fa80bd0196014c3c487870b96170459e844111a6341c67d85dd1dc218d44b54b3d8b7205142e384e703ea02f41e780530f121e1c2e583850bba18d423987ed1a9a34646a2867d17291fb606592c70fda3be4580c6db1e0d1fb63c4878727b62e520fac14503ea2d347854145879e23740fa8145070e014c61385dd079e0b2c0658f3f017a1e243c385cb0b821fb431c8f470d7230d458047ed83ea05141e782cb08862cf4412927b070e014c61385dd1e96032c3c3878506fe0dec1ba836d0c821a843f6939b037e3a2c5f88cc90ddd309e0fa81451c152cf61fd8f1c9603110468342cb81963cfc20a8c9f150d051649282cb172a05141658387017a0f3c02987890f0e171c2dc86b9009a0f2c4d58b3d160213ac7938b39857a1c1c6394b01879e02f40a282cb070e2c044d58b3d00a60f2c35c86db0f121e1c2e385c10b7213ac5b785491672398a59ec6b90f121e1c1bf836d04aa30c461382311d861b6c59e4c2781961e243c3837f06f60dd41b68e8f2736089c735820717b12cf61188ed29673148c6a84b0185963c3436d8f18924b014c1c393068597014c1c39331028a02f406587890f0e1e142e585c106fe0dd41658ebf186a4e6c2208eb7044e10645db8d0d0c8e341a165c2cb1e32128c0a28387017a0f3c06580530f121e1c2e585c12846249461a84191602110402f8d070bba19fc599c6351e850b2e02983872662051405e80cb0f121e1c3c285cb0b820dfc1ba82cb273630d41138e7b0882081c5db8bd90c8a2f7a165c145079e24943f683cf00a60514492860107960b2c0de87870f0a1e0c37686ef09520a1c3a047ed80a60dec1b6878d0e0e1c1459e87ed09ca06e41604b2798ce3782580c7890f0e1e1461b8c310c8a191c46e8443152d249602983870f0e1e143c1822907960f242ee84430c6a24940f782e5255e1d02492c7e70fd650b495383fb08324dbc61a8eea828b032c0638c351dce0f5c6d140c781964ea205ed39b16020e1c0fa80c7017a24944a381449357014c99849258196014c9988f3e817b02f459c860106fe0dec0ed8c270aae2c04301804d0afa07d44924145818e079459c860106fe0dec0ed86090c06032c3c485cb0b8211040a28b62924b309c301804d09f618241e780530f121de42e585b906fe02ac49281770916203442793cb11560f2423c867b0ed20d543a643d98df21d9a063cb01079e014c1e481f50c062ce4300837f06f6076c304878906ea032c1138b2717e2309c18e8b01009a0f3c2e585b906da30bc23c825500722ccc98593af067a09841038d6f017a309c2ab8b01070e180c026857d0c1213ec1e787890ef2363c62883d9256e122406382d1135530be02987890f060dfc1b6846f0c6a094c3564bf181960dfc1bd837506da3cfc74582071dad2ce65808603009a02f42be84fb0c1207d41e786010196014c3c4877906fe0dec1ba83c916724e6c0f18227184e06e45938557063a1e84492817709162f865f3880c96732c041e78053079218041bf837b17c22ce40dc4be18b9616e428e824508f12cde37c8f4a9603180c02686f9160102f6301804d0df202f4580d2a11e0d02f6301804d0df23c641c38603009a1be40fa80bd0ec3014c7a593311da502f61c380530c06177402686f90ec207d41e78f4b0c2a18d446e844307fe20b43c987850f0602f43a082e503da081c9cd8e88817b3d0c1c380530b96171c2e085b9088611e41ff8827079650b4254868909d615241188eaf057a02f23b0c0cb1e7505160fa8a870c0205141c38760950f3c7420c8ef08ec3014c3b0841926623ada3b0c05326623afa0fac1f5009a1c743b048e1985e392a3b0c1f50c020f3c5f8848487631c7402641f58196180c1d881f5258a180c32380cb0f0e1e0c1bf83750e3a356c5f041f580a61e1c3c180c5070e23cc3238bed0e3a177465b81f517c10ec63b08603079e309c1d888f30c92172c2e080cb0f0a1e1c47048f381964b121d8c7870f0a1e0c6b1860101962f7c1d88f3b0ebe3ce406587870f0a0dfc1ba88f3015a089a1d8c7870f0a180406585cb0b821ae41d888e19a1a) (q (ReplayFast.packedGroup 6 0x5b40b4809108ca0e046a483a700160fbc2f081e30806362c5ad4b9d90ee18541d485d3166a171c2dc811b0f121e1458c837506da0c2c733872115bd2df646a84090cf61ed42f08bdc8f6b18541d485c70b72046e2a0811b0f6a12c2202c8d510ee102433d861507521e0c2e585c70b720db402680750c8a191c02f8401080a2df40b6816908ca35241d3806907de17842018bac96fb013403a864500be191c065878306fe0dd4551822700d617940928bdc91ab21dc1d485d3166a032c3c185b906fe0dd41b6810902d20c2c46a804d00ea191c5fa8aa291ab174c59a836d10ee0dd4084830b075216e40b484090f121e1446a8b7d16322b7c3908b6a96fb0db41ba8109061616e40b487850d722dac5be85e11d8d2df6177871d15c52dae7238f0a91ab174c59a836d10ee0dd4084830b075216e40b484090cf618543c4837f08ca2d3c12c8b6104662aa455982ef11a921de20486150752174c59a87890f0e16e41b680c508ca05b45b0811b16d638cc7a58e67028e21dc46a86f9162d23560658f3f0d72178479b48778ba62cd420480c50c2a11945b083a916d638cc08d8e67028e032c79f85b906da05b43c1804d00ea2354323805f15461004035887714692dae47986d90ba62cd420480c50c2a11945b083a91c5e046c73181470b720db40b687890f0a17845b58f330d722c6208dc5d302360e025b5c4090bc21b6479983b18d720ec25b0c0cb1bba37a46f2875f009a1ae42f08dda881318542e98b9d16fa18545b584090ba62d841c08b3501960dfc1ba85ef044e301c5d28ba8980f11a4a094b9d8c2a2dac20485d316c20e0459a80cb06fe0dd41b68079173a0c2c5d28ba917eb089c0ce828e9753172c1bf80ab00e12e9606585c106fe0dd4004800b27fe050c1138076973b174c59a80c512e6504a5bec0c512e611946f04b6b8ba62d8401f8410870301242a08410823718542008405075217541c085b906da05b4608812500ce046a5b0cb61075216e430a84010b8e13b42584b61875218542e9897308ca38ac00e8de096a31c7c5724b3d8bde089a43bc5d501960dd41b68b51061518562e98b350baa0dd41b688770c2a0c2c0258b3c96a308545b54b3d818a17540298007079225ae2f093a08c2b17b430a48d38096080230ac5d3166a1854469896b16732fb476b4b3381963b2c7678b4f009a178435c8ec691a718541d485b906da174c2ea887702d2014c1bd81e50522234c16083c90ba6291c2ea80530b96171c1bf836d07e6185c59981b891a7174c59a85d510ee079452393bf0752234a530c1e501962fc41778e57040e38da469c5cb0b8e234c2f083ec91a716e41b681690ba6291c2ea837f06da00fc207800700ba02542f0825926b518561d485b906da174c2ea887702d2291c1bf88d30c2a29840f28b3384b2011404a9417081d29862e98b35173a25ae2ea85d3009608049ef840e91a7174c5238b352825218602582028c2b326c5fa43a98ba62cd41b685d5075221dc1ba80530fa20314185803f081e185414882bd000e29b402e92a88a4b00fc218840e875314941d446bf8c92191c64743a98baa12c42568409000e0ea402985cb0b8e178435f86c187e60f2a35fc4ad0dd612c42a085d3166a0dd41b680c506160a3a292c5ed0d7e139406285d3166a014c3c4878306ea0db42f086eb0bde12bc2a0830b05220af453685250d5a1e242e585c707da03143c192fd0806301c5ad8b610cfe2cb235fc4e5018a174c59a85d506ea0db4147828d061603ac0248541024a001c03384108c2b174c59a85d500a60dd41b688770fa20c2c1478291057a17b42f0837f06da174c52382590b96171c1f685250806301460340c78b9617040658441082a0fec412885d0c2a1ae432885ed018d18562e585c1019611041bf836d04b216e423c8615198a08cc76387ab0042176a30ac5cb0b82032c220841506fe0db412c85b908f20dec1ba8055044e185454b8ec70f56232463e85da8c2b319c11988c91d8d08b61cd839d0c29031e2e585b908f202b446e80cb0f0e1e142e080c70d661102063c37f06da09642e585b908f2331410280c71d9e2ebc32587ac818f08cc103939b1d0d02b6056822d186a031a116c0cb015a02f43c387851dce1bb42598397103649e49cd87870f0a1bbc14980cb1d06062c0e58da2815b08b406280bd0c02032c3c487870f0a172c2e385c106fe0dd435f86c11056110475b83ed083232f465f8ba50c0a089c0568b509057031461a92db1d851b0635f86010f0e1e142e585c70b721b041f68c350dda0e6c27388611056191c3248cfc90571e243c288611a8e192c67c46c18d7e08b406280bd0d820e1461a8ec30db61b743b046c18196172c2e084411d6e10643f646bf817a180406587890f0a172c2e385c10d7e1b0461a844107da1fb4324864b19c91fb63c48785197a191c66046c18d7e081c9cd8e890db639f235fc6010b96171c1f886bf0f0e02f406287850dde1fb44158f068d7f02f406287870f0a1bbc3f6882b045a032c3c485cb0b720dfc1ba86bf11a633945d3871d044e1b0433d844708e6331a360c78911a2014c2ee86c1197a4b0c16584190c6a3baa469c0bd018a1e1c3c286ef0fda032c1bf83750d7218144698bab110a2d7a469c82b0f0e1e1437780c501960dfc1ba871d0c8a1b045d2888516a1) (ReplayFast.packedGroup 6 0x110c0e480530f121e1c5b18d07181a0f241e7841f09a61be474444d38b9602442e080cb08821e243c38d07009a171c2dc837f06ea070c0c183951b963a5412282271d6e081c5da4183859e205c42986510e3a1be418e818318821bac67a855b09ee1d349e6870e883f172c04885c1019611043c487871a0e013437c8f32883b4d5442343b1832e110c0e4811b0bde024402987890f0a35c473d83b100ea19f42c38b8507920f3c2698edf0f121e142e580910b82032c2208d09083a107c3c38d5d059e185425986eb072e310c40b818310a6193a30ac7850f0e1e246ae80750ef234dc27b884f11161be438744d38122178c78881cb1b350ec62f6811b032e024406585cb0b8211041d884818cfa4e521d8c04d0122172c2e080cb0882046c3c487870902192c1d88d068903013404885ef01960dfc1ba8481044e1c741378f1c890301343c4878717b20ec604886f91e31072608d85ef019602440cb85d30f121e143c185cb0b8e0dfc1ba80c5044e072439e873f0a2a0b942408a33094a134c10381e90fd64a9c1d8844707fa10642f68eda89a7031475f84470bb5129673d84471ced12062f7837506fe032c06282270122172c2dc84730236065c3c487850b8212045e18d290d72192467884410bc6134a240c5ef06ea0dfc06580c5044e02442e585b908e6046c0cb85c1094a192c5d78441073a178c24084d388123b1a252c7830f0a174c0e4873f05ca1cf428a85ef06ea0dfc06580c5044e02442e585b908e6046c0cb87890b824d245e086b90c8a2ebc22085e319463b1a0e4c09103924c021d8c5ed0bc20fb49f3937f0d722e9a0e4c5ef06ea0dfc06580c5044e046c0cb87890f0a072422393ad0bb639dc10383b100ea19f45ed43b18122046c0cb85e107624f9a0e4c5ef06ea0dfc06580c5044e02442e585b908e6046c0cb85c103924d243d6864b107a2eba0e4c5ef06ea0dfc06580c5044e02442e585b908e6046c3c4878503922fc476b8bc31782191454b41c9818a4d8c5f692e71665046e06580910ba63c4c0e480c527723b2c25282e9023512960658053045206e49d742c589520b120e4c0cb1e76072406580911e26174c02987850f061b6c36c8f231e7e4e4439e873f04de3a9c28a82e51d9606e49c3822908864b9a0e4c0cb1e76174c02987870f0a1e0c36c8f3f0e7a1cfc36d8f2309524e443788ea7050e06ea0cbc0cb1e72024478b87890f0e1e142e585c106fe0dd42f685ef1dd6110420c805f1e861b6437c8f471a1a341c1378647044e2eda048c5d3032e072404880c512e631c413780918122032c1bf8375167902460e485d3012212944b980c525b512960e4819718e2065c048826f1d9d0e9e20a8076812307242e9809112e6065c4b7409183922c040e480cb274e024410383a70bde3a221d3c6db039102460488197172a16e42e380910ba6139c1d381c900a61e243c186ab08d2129426980211bc912963c185d300a61e24355846903921e145e68bd3094a19145d884010e7a2f2c38f8c32894b032c0108ddc874f065c04885d300a61e243c183a70c2a129435646158f0a171c2dc84e716ea2f42252c785074e07940e480910ba6171c2dc8a6d09ce2f443e484a5057a1f045e443a7874e17bc2f08409819636cc79543a783ca174c02987890f060e9c30a86ab0d5a29b42f7803f081210c400687a100e1102630080cb0b96171c1f6840907a23a041038ee6881301d406587870f0a33a43028b5f035e10246294615832e032c79c82070bde3a1a1d3c1970122174c02987890f060e9c3568b94874f18040f285d30b96171c53683a70c2a06bc5a184848c2b1e143c387891aba01d40658c7508131c041d4cf3b040e3a221d3c6010f121e142e585c70be20fb42018ce48393065c04885d300a61e243c18f2512e61aac77c84690042375a09cc0090272034a0cbc1970122313a0e3c04d0c8a01d20cbc1970ba602443c187850e7a382a0cbc091032e0e9c70541978a2a065c04885d30f0a1e0c2e085b90a961cfc13782e501961e243c2877906fe0dd41d486db1cc63b4c6ba85e10bde3ccc1138e890d72081c0268bdb03da1fac3f287bd24f604540898189067e162c18f81c703924d9a1d4c0cb0f121e1c1bf83751d863c9c2f085ef1e42089c73e86b9040e4fc21d3c5d31271065e06593a90123032c04885d3166a046e4798f3e812318541d485c70b72046c20483a70752024435c85e11c46009477e40918122174c59a836d10ee0dd418583a70812032c33d86150f0a0dfc2328b3304b22d841198bff0c8e356c5c740918ba62cd41b6887706ea0c2c04884090cf618541d480cb00a61e143c1837f06f62ce414782910f6a1194160825916c206e41198197044e29845cc8b970e4238cc0a38e668f6b2fb449e4405a4f606321d3c09110ee18542e98b3506ea0db43da830b074e10042028bed0f6a174c59a88771672235449ec5d3166a0ea45b548d58ba62cd41b6887706ea0c2c02684090cf618541d4837f08ca09645b08233127a27b2202c0cb0f121e141bf8375196632343258b3d17450e9e1d385d3166a0db443b83750f6a0c2c02684090cf618543c4837f08ca2d3c12c8b61046624f45fd8b8718550e9e25883a90b8e16e4276409190ee102433d86150752174c3c485cb0b8e16e41bf837b06da23542028b7d173a)))) (q (q (ReplayFast.packedGroup 6 0x24405680c51d8e4e6c204412b82564e6c0e4c0910f12014c3c389450c4504ae048878900a61e1c3118783119204ac16286b1148e18d41148251035e20ac06281c917e21b6417441c9818a0dd41bf80cb044e02f425280cb0f121e143c18a9717822f145e186450391129605e805316ee39dc2248dbe858b03141ba837f01962324113809102561e2402987870c4602f441582c527721754252820719b201522eacf030036369a162c0910f12014c3c388c9025620ac05e80c506ea0dfc06582270c4606fc3c285d51e723a1c1038bc11786062432282c48bab02f4048812b1056032c2ea8da300363bfa2eac09102560e3446487870f12014c31181bf018a17543ea86150c1239da30ac8c901221e2402987870c4606fc00d8d870c13081c0c445d586ea0dfc06582270f0a1e0c947882907f60ffc20b85150baa0b946ab874117e24d240f545d583de07b413087ad040e4d3a27dca8b167e036c4d24485804a3a821d4ca970c8a305a1cec091015a3bf405e8ddb0892032c79585cb0b8e0fc42dc8475100a3cbc60280c72586100a174c0cb075107de0f2938d164d02f698680bd280e3b7a05ec2e9073a3c4404880bd03ee49e41c380cb1e26024402987870f0a4b4c2ee86ef1e3a0a4c31e818d040e3afa1cec7ab1dbe0e744648e7b01221e2402987870c420f3c31181bf0f0a1e421eec09112490f3602083cc873b3a7400c8d9a83ef02443c38785103607da184d3fb0c450ba69cd8e7a823732b40858a8081230ba40488f1901220ba43c187850ba6046c39f8c0082370ba42e9811b01220e741848dd327d621bc74e430985d202441ce83090f06174c0298789023601e435680cb1e263afc1bf836d04a617bc73d8207003a2ddc15e8e1a873b0ba4048930085d3174c3c4878300a6046c35682e90a3a092c1ce83dd06123acc00f8de887bb174c3c187850e7e0e742e987890f06014c08d86ad05d2092c6f4851d003e3aca184c1e506120f7220fc14300ed0e7617480c5083e0e7402985e127420f2c2728c4e883f0ba438d841f0236147404885c70b8216e41bd836d058213ac14682910dd60c0c2a684ae883f0e7417480c500a625ac1e5439d85d200f41ce42e9883e174c3c180530f12046c35584430d5a08a417485ef090a2a5c1fd942f17e1121620f85d30f06014c3c4811b0d56110c356822905d2024424285ed09a512161ba837f019617bc113841f0ba61e243c1805302361ab411486ab088602443c3878509ee17b42f084fb0832071c4708ee51ce621a4242820727422f6c5ef8603175513ee2f085ed0f06174c029878902361aac22186ad0452107c27b80cb0f0a0dfc1bd8ee71e563a0c72b8485274213ec6d181e310d2072c1eb8b5e89f70dfc1bd93a103c61e3227bc52705de4b9a269c0cb150e3cfa240c1831a0d107e2f785ed1d6e172c04885c10196110420f8ecb0ba61e243c1805302361ab435585c709024fdc3d08d8f09a613ec32389d712ca00cc01887ed09ee2d8a27dc7830ba6014c3c4811b0d561ab43d085cb0122170406584410f0a171c4ec8967006600c43f68b6709ef185c1f944d39b1e0dd41bf80cb044e24ac4d7803300622e2a240c481090b00ec1ce4481883e032c04885cb0b8216e41ba836d07ba38fc76b854d0616149c41e878500be340c3909294883f032c76584190bda3ada1eec7830f0a174c39e878900a6046c35580910b8216e41bf837b06ea0db4590854904de3a3c9f5816b1b8e007460e43db821a2a721d8c7890f0a32d21cec5d5000d0b3e01e80708237178408d42c587f608ae95387d6839321a479f411b82360dfc1bd85ef03c5065e41483fa83071e1c3c28d0d0c8e2eda08dc11b058a060c0cb86b9045610642f085ed1dc9060e0cb818300ea0b1408d86b9076207243c38785059e0e746788d0d077a33f437f85e11e650e7604880cb0b9617041ce8440859f060c03a8197058a19fc1d880910f121e1c3c285cb0b7218a41678d2d171230dc6748479011634144be42cf8306024406587850b961704167883d19810b3e0cb811b058a1ae40c180750cfe1aec1d881c9076a024427d83db1042222c2f6809101961e142e585c108822d9c167871287b7032c3c285cb0b8216e41ed83dd071a11046788c0f16ce11e4045803512cd0b162e580910f0a1e240c183b11a521e1c6ae80750236065c06585c10bda17842208d091a1e1d7c37f8a871a8e0b1493b8419090a3b920c1c22b0b9602442e080cb0bda11041d8811b032e17840c186b90c8e191402f867f152e3b1c13792dc830717840c187830f0a174c39e8515009a08ac2e580910b82032c2f684410762046c2f787890f0e0dfc1ba841f0c96343c37c8bd904de089a20fc04d0f121e1c6838b6307f2209440986f91e66107c7764183809a17842e580910b82032c2f68441023617bc0cb87890f0e4b7438e8ef1150e3a346838b630306107e30483948457046c0cb80911e32178478886b9009a08ac162c197023602442f08f110d7201342e987890f0e1e143c1873d0e7e1b6c38387050df23c3463982c51a890ec62f681970122032c3c487850b96170422083b100be107c33e8d08876317842e585c1032e0ec422684430392046c2ea85c70b7210646e588dd00722e3220fc1970236172c04885c101961104240804d0bde17841d8844d1466) (q (ReplayFast.packedGroup 6 0xdfc1ba8d071a1a060c323822703ee3a3408186230c421eac0df83cf112a3bc2081c37506fe032c046804d0f121e1c6838183044e031405683870122014c1bd81e316ca4cc4030cf371b5e072c746404d82060034030826f00990ba62c5833f091109be2e585c10196110404680c5015a0e1c048805306fe0dd440c939b252617741ed826f00ca089c0a183a108060ea439d828703920e741ef870105d21d821efc7890f0a0f7a201c08d0df2343a1efcc590c8e315a081c10300e90f764fd80db13090f6e0628b368763299c579810b19150ea63c4878507520ec435f8c8c87631e243c28a6b0c8e2bd40858a6887532e7c50e810b15390e8637c8e62873b0f6c50e43938df23c9a0fbc0ad070e066e04889aa8207031401c8103022e263a0cbc9f5153e043c54c411787ba02b2081c03d007200ec026811702061be47a141178b9616e423c80c5111e02f2081c0ad00a6172c01c85b908f24e1c1bf836d007a096401d80910f0e1e143c18b210dda1bbc08181170e824e6c1439382822f17042dc84a90a91040e1bf836d04b2172c2dc8479017a024402987890f0e188c0dc8ea51b864bb437d405586fe0db412c85cb0b7211e404680bd1b7638fc72d844d0466331402a40c9807601d2061c07f00fa2a5a030c0d50b720db40b6894701aa16e41b6816902da010403a85cb0b82032c220806101aa03143c285c706f6030c2698009020638044ec80f71b5d030e00480d50b720db40b4806581221e1c3c285c70b82065c721406181aa16e41b6816902da0104026806106320c7418f807500ca07cc00680c501960dfc1ba80c90186134c0948a1d1476066c1818226819302443c387850b8e170437786ed019207da030c0d50b720db40b4816d0082013404887870f0a171c2e0806100ea07cc03281170dde1bb4064800d03ef065c26741178186003408480c50b8e17042698ef114ce15f42ab874d112620fc29484a30012380426784b514c5030e06280910f0e1e142e085b90a8e30d47a584d30dda1bfc5988a6480cb03542dc836d02da05a4020807503e6023406287890f0a1e0c9fb80c3022e04643a0894700ca38042698daf01ee275c32389ae83e7032c2e585c1128e1102030c56301aa16e41b68169021203140fb404d81aa4cd403081f300990b1609a80bb0f321f12026c08d00be013402b85cb0b82032c046805f0882003403ad35d01590136046804d00ea191c0628783144a0c7c2b181f7826a1f1c44e874c80c3172c2e080cb011a017c220838d009a01d432380910f0e1e143c1806b00c226c449983df0d662eb20f9c5cb0b82032c046805f088200340568387278604242e585c10196023402f8441071a01d406280bd0f0616e40fb94210a9207cc2918a8313d20b4427f879483ef172c2e080cb011a017c22086db186a07ce05685cb0b82032c046805f08821eac02680c501223ca479089250d723c92046c0cb1e761b6c7918091018a3cfc0568925032e2c84753808d1c4e005c6d1408d815a014c15e808c832f1e143c18543060e1d02062c8f303e6065c2e585c1019602b406287ab0882017c3af8dab00323aba0f9c1970b96170406580ad018a1eac220805f0ebe23240f98e8880bf071c02f41c98f121e140e48bb317ae19145ea41f3815a03143d580910f12014c3c38621079e188c0df8d0f1dda0e5440d927903160a4c09541c9840a1e243c292850761065e06280910f12014c3c3862306fe0dec9cd81d90db2065c28e8f42832f02f447981c908321b649cd85cb0b82032c05680c50f5611043c2837f06ea089c0cb8bb905d229620e4c6d9018a02b43d58eec832f03149cd87870f12014c048837f0c4202b405e88f30832172c2e080cb0f56110402f871f079e1c6c3c28375044e0ec437684b316620e4c9c388170886065a095c0912525031647980c5015a04ac59280cb0122128c05e838700a61e243c285cb0b821b647699423071a10642ee844100be18e47a186b90e3a3422095cd230256031469d86dd015a0e1c048805326263c92095d3630b821c6c2dc854701961e243c286dd1e461ae4026871d1aa503169b180c5017a0ff441687930db22fb40f6939b05d1031605e82c511e502b604880ad018a07dc6b940c5818a02443c480530f0e18842e585c7128e0fba062c1f70256069c06280bd0f121e0c2e585b906fe0db423a82530d6207240f988511d9d0b1620c8c2c83ef04ac0fb863527222d320fbc1f702562c840d380c50b9616e41bf836d08e609541d0928283ef04ac05e85cb0b7211d420181c903e6009c2ed41f3818a069c1bf836d04a6032c3c4878503ee009c60b8c1b1dfe191c1d441c9817a2db40f98de0825702443c480530f0e0b1431085cb0b7204ac23a85c7073a0724005803927090e76048938e858b04ac04880ad1d4a024405685cb0b7211cc23a805304a206f477e837f06f60dd41b682bd090904ae04880ad02563a9420482c50739100e31a8a46873b032c04880ad1e5602f42e585c70b8211041f68ee50832100c65d42c588120b140658091015a3cac0628ec7017a1e243c2837f06ea0e741138bc31782191454b82292692251c4028f2e881302440568efd017a1e243c193e708921ac41288dda873b0b140098091015a3bf40628ec7017a172c2e383f1075e10544a38ddb073a11241148a96858b) (ReplayFast.packedGroup 6 0x9d402847078a0213b2382c49d0da91c0e2fd825103791bee2b680608d7f17dc0dd46b38096103a347c48f08f119e61e983948c9717f40de46498c3e078a313c53f09610c8e101832303fd024628180908c2b11341ff42cf8bfa06e430a820280e7086c37b8073059e0c9408e80090285185e025863f0bfa21840dc861583fe0d04307c2d50b9d182610185cf03fd176e1a580eb0b3205b22eac63f11a5173e13d832300a1172e2fb86268b8f06e40db85d70682080a2e0c17902fa31ea2dcc17902f60c0c09145ad82fe05e4288451d801e05ec0be931c8a23091404944d382fe05e40be89dd11de01fc4cd425d894a124c36a847304ba0a142ce8092894b124c34d82790da912162fe83c88903175c2e886770ce2126436a442f8a02100e2ca806087bf14fc20843db88320fea08fc3450b26047c0b443a1808a18ec208439d8a0a1c621c9c5010f2d0e0e31a85f3124d0dfe194933686f716942d585ad0e420cdc74843758ac64f2c98287ef0e9e04d4177820a86db165c17c43098132025c2cc80eb069601040b442f9869a1dca165c42f25c109be28982e3020d08b6281851101e507de32b868f0da507ce9ba86d30eb6184c31a8926839319e407d41c7865a177431a875a833714fc25741458be61b24357412b8ace15b425741178c5e4cb2026c04d1a85040e0268ca48197013467b40c9809a316a062c04d19e502f60268ca0815b013417c4091809a2a22046c04d10e501d6026935e80cb01344084061809a173a028c383009b0134028863b071202444b8405f82362c4a029c10d14ad01460288bed0dba4d8c36c804d0712024406580530f0e1e141bf83751e76508c09586ed2736177414984b31d1218dc31f8f431da6089c103818d0fae1f54974928f073207a420a9349080e0722028c04d0712024406580530f121e1c1bf83751e7e014479b8f4b2736177431b863f1e8e2fc411393f280a3365c02880910f12014c3c38621079e188c0df878527361eac37686ef1d1a3bc4259829300ab25a41cb40518122014c3c487870b96171c1f78620809f1194209404d8b961704065804f088203140268d96809f4e6c056804d018a013c26987ab011a3cdc04882cb079e36bc02f837f06f63a340f1806100a22e043e9884d0c1e03140268b3680a31e243c28050809f013c046804d018a2cdc02f404f809a03140278ef1011a1e243c387850b96171c6868d07028a191c1e7805507e60134062809100a61e243c38623119206fc44a8e8c80ab01340a2808d0f0a1e1c68687891a0e191c062804f0122014c1bf837b00aa0c2479b4055818a013475983cf1de24e6c74681c31129013e9cd808d009a031405687ab1e6e02441c380cb00a61e243c2837f06f60dd40f1806116c62d9c35c86471e8e2c8c9898226809b013405e808d015a0e1c065878706fe0dd402780c900be01d40cd81030016089c02a84191a1e100c7098e731d6e13941038705179d01560568387009e032403a819b06ea0dfc065800b044e0024081808d00be014c2e085b906da0154032826f02862e940b4807701121f42081cc3500e9032606585cb0b82031e006844080eb013c04887870f0a171c2e0800d0012390a02ac7890f0e1202028c64b0c922e12027c0ad070e001c01c80ad01222494064837f03ee032c1ba8d5b0b8202b4029804f0b9616e423c87d10a920dfc1b681f704b20234028805f017a072402a928d0a460e4c3814051822e07cc05685cb0b82032c220809100a616e423c8dfb0791013e026808d017a01d40fb81171c56014402781f3018e36da028c04d03ee045c715808d015a02f41bf836d0832384c01c87ab073a36dc12c8e23089a1ae4028404f809a01d40fb81171c56383c05e85cb0b720dfc1b680391b6e11e412c844d0466302a026c08d015a0e1c06587890f0e1e141bf8375009a040c1ef81c71aba066c3248bdf044e002c03a804d038e1e1c3c2822d163a02b41c383df03360dfc04681030f1235743248bdf012224941b68039009e0e8412c897d1bc201f461b422d815a0e1c1ef87850f0e01340e3819b06fe0dd4065808d02061e246ae864917be089c0058cc300e9071e05680d507be0134081808d0122249405e84190b8e0dec98c83db038e364c6d389470741071e0ba80ad070e0f7c3c3804d0f12040c046864503360dfc1ba80cb0c962f64113800b017a106c20b81c7018a1de407b80f9045a2c5c2c5833f109e22ac3b4800700720e82116c0ad070e0354081808d017a10642dc836d02d208b46b08df08813162c19f937c87bf040c20a804d01aa023406280ad070e02f404887870f0a171c2e085b906f6134c00693191b5e0ecc1ed80f71c0235842628e670a9a3ca429188de87b71e243c3878513d619144f743a9867e1da21d0c67b009a02b41c3809100a6172c2dc837f06da11e4381933104b1031e22680c6845b16e41b6894702d9060e33e867f152d040e9cd8102828b0314056809100a61e243c38621197e051479b4103809a031405680cb0f0e172c2e0837f06f60dd408184410f56060c113822d17e2078c0308b28845b172c2e080cb020611040568053045a0f241cec5cb0b720e72116c5cb0b82032c081822d08810e764a3811708f1060e2e585c10196110400680ad070e18aa081c04d011a031405680910196014c3c487870f0a))) (q (ReplayFast.packedGroup 6 0x39141e98d82826f0f4c01441339daa1b6476840e582f205f46af40e39d720f4c6c6402d82fe05e4049402982fe05e40bd817d000200340058009005223f44758917005a02c4057895712861b8c37486eb12ba257c16884ff063e158c07182b1024a256c08681351c82360c71a87c311e64d540e5871281c705fc0bc891702fa23ac0bd88fd06f20dcc1be836b01de256406d8e071afe384447981bf0396070475085cb1c1100b60bf81790052245c0be88eb02f623f4004800d00020dac6bd802d01ca0ac407189570aba13e4099813703f205546f6858b02461e444b041f982fe05e448b817b11fa0dac08589490f2225842c5801502b107263fd9402826f1f2c3e693050ff604dc1ad80fa82670d541ab81c9026d03960bf8179122e05ec47e812512b604346f640e3805205fc0bc891702fa035c475402d82fe05e448b817d11d603bc4ac80db1bd500a600480291af600ac004800d005235ec0bc817b02fa26244cb802d021a274c072855d01c503960bc817d139e0ac407780171bd5038e014802d02fa05e44cb817b1312043408589cb13a6038c004802902fa05ec4c48179132e00b408689d30212042c4e580e5000207e41b9836b0b76170c2a5830b094604cc3ad89d5108a1f0c3e2883b0f3212dc2d481f1135a09a403d809e83f305f40bc899702fe024c4da807d1b6104ce0bf85c3086e01ca072c17d13a605ec4c485bb0b861534071c73713aa21143e3889d01c500b60be817b13120024014800d000205e46f6812501ca157401640e582fa05e44cb89cf056203bc4e880e51bd500b6014817d02f6262409987c50f321f0c41d87bf26a600b42518179132e12dc2d085a903f2055c1ac809e83f305e40be807b132d00b6000817b02f200240148ded024604940be8989001a17242dd85c3099e273c2ae81330f8e2274071802d0a8d038e38d873713aa037618f874c805b00a40bd80091bee00040bc8ded024a151436e8dfe80530034014817d02f2265c0bd8989000205fc06e81231396042c6c1802d0032005c03d89a71c72380c6dc892501d90376000800b001205f40bc899702f6262400180dd024a274c0868d830032005c71c85c11c0503760be8179132e05ec4c480dd01c60a4c05a89cf056227440fc89a701ca00b46bf41f982fa05e44cb837902fe0df40ec828d035e024c4da807d1af2005c6da40e385ca0de41be817d13760a1c0718e071afe1afc0df81d903c64db40c585f70bc208a43ea85dd251e07e40f78e0c8d7f0de41b9837d06d605f44d381cb03823a8435f8e0881c705f44de817901c6265a3b2c4150e17081403b43bb8b9216ec2fe84ec81bf005c70840dd82fa05ec4c4817901de03b415889cf016a0a1c4dd40298012002c006817902fa00a46c880f70062384407785c11b2203dc70885c906f205ec2e1837d1d2607640138a151db202c427284cf16a900a6000800b125624cc49c80b1015e0e5c40a881b103a21f493c818d063603740be8179006235fc07682ad01de0004014801f0b823622014c4d10062359c13682cd02fe05e40b78d79013a02543d187a704ce110c3fd836301fa13fc01480271b2a11bc6d48da50eca1c2a014c3bb00510376000800b001224ac49c80af01620e5c40d9279031a0c6c499826d006200340bc80d701ba007406f8ae9157a2b0c04e8aeb0dd20a1c3d282b115e22b4c9e58aed0ac61c9c3a649398002002c00489330062003449e89390b9205e40bd85c302fa03bc2e08d89128a0a1c51c80b314b6133c27280271b2925160bc817d01de05ec4ff85bb02fe170c0918a491b06044452f807b004e35e46ca809509ca11942a4493d82f605e44ff80d71afd24e60bd817913fe05f40768a4101b235fa499c92b06f205e40bd837d02fa23cc4ff8a1503b224cc0d780ed148203640158d7e926705ec0bc89ff02fe024c515807d1af203dc2e08db492570de40bf817902f60df40be8d8501ee00c470380ed125627fc50a81d9035e024c4998a2a925705f40bc8d8501ee381c076803106f205fc1be80af12562cec55e81d9035e024c5f2893380fa36f2495c17d02f203b41bc817b06fa170414381d902462d1c547810b1c6924960d7809281bb05e40be80e301ba265a479c0b1015e0152158c5c90b860ac2470c3d707a236523d7c2d7037502de16d82d3037500be3d792e9016e00bc1cb48df85ea014246ec5df1c2d2356138848d13e1234e34c877691930b4427f80fd1a560282447c07d0676056243bc385071215cc3a9844090e70b5413a81af03c121be168870e90d3007c00a8fae90b321a4148816582ca0d140b584e310b121a61a585db02d621662c984b090a310c49db483d8bae20ae0de81bb051a0a441a1827505b60a8c02848218a1214041e548198bfa153c2a6858f09c24e1a110c5b30b7e11e210ec221043a0142408c34d0b2e1dda402d2e910b11fb60228465081d1ac69c386af0d6218d41b646d78dae347c9ba47c98bfa12149c3850307e51f062fd8b7a8f6b17dc31247ad8c6e11a420742bf857e06f23d5c5690eb506560ca81b88f4307fc00081b90ba206823cbc75b0de91e56a16885e8f23164439c87728f1b18fc1a4834110c10be62cd82f88f131aac35a827926e902462c680908f0f166495e47858c7207fa3c1c5f90d5d1de660983988ec318fc2ea81ff0686) (q (ReplayFast.packedGroup 6 0x222214bc179118a05ec19b826b943a28d20fbc1790362042c0bf891b118a0c444da89ad02f607dc549803104da0b3414b8a35135e2c3c2468a1d04d62c42512c2cd04da00c41b18267014526be0bf8179123605bc2e6837d0da61a5c11b8afb01322ac424192ab066635a44d74297936a0b340bf81790216246c1368031062205bc2e6837d0ef60cdc2228363115a099c05185a3091a1da4587867b0da507de0bc81b1021626d44d6829703ee0b441648b11157e26c4587876382f205ec08588c5143a28d40bf891b091a0c442e4837902de1b8438c89bb16261d043008f490e9a226c44e8875109e1d8c46a4a1d8b9216ec1bc836b0d671acc38c41f78362042c0bc88c502f607dc1998331066e2ac45648a3513f706bc4fd8a150d3e16ec1b587430ee528562dd837d06d628524fdc5bb06e6170c1b5875b0e6227a44fd8776942b1dd412a89d98c7a1d0a11bc5cd06fa1a6436941f78362042c14b817f02f2246c4d6816f02f60dcc2e685c306fa08dc134826504e2065c5588b0f03ee1b4c324867b0d361a645768afb146a1d1424585870eb61da44dd8af8846f06c40858179046e2afc4da817f123605bc14b831128061fec222889f13b21ba44f68b04846f05bc0d8810b052e0c44a0187fb136a02bc11b80fe93db02c401580fe93b306c4188810b135a05e44dd88898e9a2c4a324c5cd06fa18749ba46238066122c051429782f21e043bf8b0f13622c4211bc1b102f2042c4da817f0056246a0e4c63b0bb906c64da837902fe05e40b7817b06fa05f45048907066a276454081b10dc21b7c51e80cf14ea0c3416480b309f235ac0e48a19136229f413894030ff61fe407f8297006606043248a5e839300c413681c901fd06c62e1837302f62764540875b02f2282419a817f120e22e44da85cd06fa29fc16884ff0c464dd453e8271091a27b43988237061e0c345108a3d0dce17740d88a19006209ae30287131112076e3cc80a283630de41b9837d031e089c0ed803d0362080a11bc17b02fe241c13884ff05a21dfc0b7844508ee22349a9826b0e2621bc301860514be08dc0bd8179141217242e685890b0a29c453b86fd877a0fc211bc5bb06d61ddc33d817b143205fc483827102f2282445c83790dfa29144fd8a31111e01f411b80d5034e0b024fdc37906fa1a940d792fb03b527b60bd817f120e0df42e689d9150226d453f82d109fe188c9ba8a7d04e21dfc2e183730eb605e45048335135a05bc3a28a350c7a18d42c5888505ce111445683d8910b3b3476286b91d91188e0bd8a7f0efe170c1b9875b02f2282419a817f120e22e40b785cd06fa18041c185e10e261b4c4468a7d04e21114187830d144228f44f487450bae18f4442862293d316ec1b586b293b305e40bd8a09066a05fc48389b50b9a1d1c18989d914fe0b4427f89e90e8227b430089fb04d209941388a21146229f434c8d2493f713fc168877d02de4e224f6c74705a213fc4f487410efa05ec0bf89070b7605bc2e6837d06d64dd453e8271091a11144f6930313df19ec3bb49ed913e1d1c3a089ad0e9605ec1be85cd26ea29f43018a5f113e05e44d6864507621d342e485bb02f617342e1836b0ab629d41cd877708820fb401f8463125527a63be817b02fe241c0bc8a09135a16ec0b785cd06fa0dac79e8773146a162c4f4860126ea29f413886b91a3527a60bd877d02fe241c0b789e914fa09c49c449e982f205ec504858b0b9a0df4369867b0ed2348445349d98e8e26d42e4837913b21d044f4871893d71b8c53a49e9935a05ec0bf89071b5a00cc0188a5f0c3e28624f1c0311b5927663a385bb06d61ddc3b989d78c6a1d0a4d6c5bb06d61c6c3b989ac8e1f05bc38749d582fe05e448a827115bd274e0bc817b15c2043452a405382f205ec02949cf82f205ec0be8987021a2652387c84f11161c3a4e5ca7f02162c424ddc10b0ac62c4a4dac17902f605f44ce810b13191c463bf82d109fe107438849b18b9a0df430d9374935b05e40bd89ad146926be05087990f3d26b62e183730e361d6c4d589a719fd26ae0bc817b0e5a1c8402f49a782f205ec38f805380a62b8a4cdc5bb0b9a010c0258478931f05fc0bd837306fa089c01e8989801a01ba03ac431001a149420887ed00ea0eba4c2c82100c102d605a839892fb0d44352877692e715ac0a1497185ea0a3a360c95d0d81030616e80c112df1434083496b848a06e24b4c6390d5d259611986888d671dcc1c1877681d703ac2cc8168899718fc35944c98992132c03049618c72092c101495fa73e02446a0495d879612449c34959a5b207b24abc411091e104a4a4c62f0ea61d0a063c07700da159c063494587ae072c5c0860d128721343e946938d26124c36a493d80024e72124c541096108ee124823b00a124e614782d30521183e2da85b7270e34e41e341a38682069430781a2926718f410187450492092c3bb442f891e04ac258842f095d24ae31b8412924b17d41f285e30c4923f60bf817b06e617342e1837d088201dc43e822691d70954049487d82fe05ec005806e908b0a9c0d147cd8b8617342dd85c91b960fcc6bc83d700511f1e0bf817901291f160bc817d18d22c2406c89e28f8705e40be8c6f161a03644f346eb8db6378a35fc17f02f2172e23280948b5339942d0c6d91cbd0ac60e0889483f3) (ReplayFast.packedGroup 6 0x5ec0a489fd0ab205bc0fb85b10f3a213c43c817f122a22f42e483790b9a0df40a6869d0d462b7c4ea815113e2188c3028ad3151a09ae0f1930f07e507de08d80dd13a605e40bd8149117a26b41b985c306fa15e428f857b15b62b5c0a68adf03ee06c434e86a90d460ce4135875b1e7a3c6c79a80530c8e218430281970bba2a340c98226867305e41de846315a6180c787426b8b9216ec27387430dca12ba0fbc5bb06d61ddc0a8c601029205e408d89cf01ba274c27f82d102f627f42ac88bd135a16ac029831f0f7105362e6837d0d2e1b4a06ec1cd02f2052445e811b02f605340a880dd0afa09aa0e6c179029222f40bd85cd06fa1e043bd8adf146a27a49ba415182f205240bd88bd0236273c4d685c906f213d427e8adb15a6287451a8719029627540bc8adf117a28740a6817f122a16ec2e6837d06d6180430f8a8d00620b3405187a704ce136443c81cd13e2069c33d867f0cfa2aa456b8255077a11cc31f87451b59052e2e6837d029505360bc817f122a17341be848d09162b7c569814b8c324dd206ec11b02f205ec0a489fd0ab205bc42785b1113a1eec08d817902f605244fe8559139e26b40bc817f122a05ec4fe80dd15c61b7c3708ad915760b244f641498236273c0bf817902de05ec1b985c302fa04342bf88fb029628d43bd814d14a612340a4875b0e8a18ec0a889d30dbe1b845278a37019e154c27c80b3101a37d49a88523096d05462e1837302921d6c0a587450c76174c2eb817f02f6046c08688fb029a294c2468179146a1dec2bf89cf0b9a0b4427f83390676180c52481f702f6046c086814d14a605e40a58a350df2054219dc16f1e1e1c4c28d841c86731c340bf817b11f6294c246816f0b9a170c30086210e26222c42781f78aaa154c52592ad149d05260a4817f02f6046c08688fb029a294c2468179029628d43bd857f139e26b40b780530e82155c79e8f450d723cd40fb89d305a213fc64841f782fe05ec47d8dad006600c4524861f142505260bf817b0236043447d814d14a612340bc814b146a1dec0a4857f139e26b40b783730b8619ec3b488ab06321d6c0298557109e13fc0fb89d2863318d43a241f7914a4f2c455816f02f6155c3a6884f063213e451b86e3149d05360bc817b029628d40a4817f0236043447d88b70afe273c4d685cd06fa1b4c9ba867b0c0216ac3b48741114e4d540a689d31362278c509414d85a213fc389414b82fe05ec08d810d11f622dc4d681790b9a0df40a58a530da64dd411b86971452026403e83831bcd052e0bd811b021a22dc2e485bb06f20dac0a581b1029a1acc4e9414d82fe05ec08688fb145201f424687810afe273c0b784ff029a202c9a980d7111d05360bd88b70b9205fc0bc83730b9a170c2ab85530a32295c527875b0b561cc40a685f90d4602646ec8dd50c06130c1f68a48836316ec1b587768297046c2dd836b02961dda0a8c11b139e13fc168817f02f6043447d848d0f0215fc387414b82fe05ec08688fb116e15fc4e7867b0d3e1a943548a4d00fe05340a58a1d13a5052e27f814a829b05ec45b85570aa6295c3728a4e829705fc0bd88fb091a09c43c085c902de1734427880b10f220d44f884530c02180c1da83f1149105260bf817b0236043447d88b7139e05e41ac833f029a052419d8339146a28a451f8237143a294c4e9848d119200c44fd8a12823705e40bd81b115ba0544654811b067e0cec51a823717f1046e0bd81b114a205e456e88cb0b9a0df40a88ca90da64dd42d5811b063e158c33d817d139a052c65584ff05a207dc0bf894f135a05bc3fb8a350b161da445588ad109e11142418265192a1a6c5fc47f78b9a0df4369817f129e05e456e816f046e1a5c5fc8c9504ca162424184888753162c1d447b991061c4a2d5c3730b860e0c3ad415182fa06c44e6814b195613fc16881f7119605ec528817f129e05e456e837902de0dcc2e1837d04e212342d5811b0eb6054407d8317063604bc61f8ba127ea1b9c0188b49031e1fdc0f182270bee4cc20a8c8cb02fa27340bf894f02f22b740bd833f029a052419d8339146a23245fc8c4913d200c44398b4881f70544246827109120d8c09882670f7202ec0a380fa82a309c40a845ab84e20b4418f85ab02a305440a7836304ce02ea2d5c31f0ac6123413884ff05a212242d8814d0f3a02ea0a5c1f70362232c0be89cd02f605fc4a7817915ba26b4515814b059a0b245a48c3f136228746548a35091a162c0be89cd02f629440bc8add02de1b8c3708c9d0236157427c8be083ef06c4465817915ba26b40bd85cd06fa1e043bd877d1aee32a451a811b0e621b4c9ba8691124d052e0d88a33145607dc0be89cd02f629440bf894f02f22b744d6816f06c6201c3dc93cb02962d2401888570b5632720a5c1b1146628ac0fb817f129e26b44d8814b091a32a2519c8cb02f22b740bd833f04d528ae0bd81b114a205e456e8317063e30fc370811a829705f44e6817b14a205e456e816f06c6201c3dc93cb0b5632742ae84f9016212240a580fa8c93099c31145ab8dbe046c2b1874c83ef05fc4a7826d04e22d244d88ca8836326b40bf817902de26d40d8810b0622246c0fb85ab0b4a13e427e84ff160a2bb45888297111226bc222826d04e22a4c3248b0e935f05e416486e3157d22260bc889f0dbe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39942e183730eb62c4c3978ae2829708a40bf81790886052a040c0dd02f205ec093817f06e617342e1837d01021d6c73281510da6071c5898ae3123e1cb458f82370d2e0dec0a58ab6838f05e404080dd02f6049c73285bb06d6071c56e871f0ee62b920e3c5bb02f20dac39387210ee62c520a8cadf161e1c9c58c408182f205ec09380dd1caa0204173875d02a208a411b8afd0d52396419c87470d161d0c435886d0c7618f495387931c9238f40fa83fa82a30b9c040811b01ba05e40bd81270b8605f419d8635038e0dec4cf88c715fa2c64351815086f705e42e6837d26ea1a5c46185ab15fd0cee173808101ba05e40bd81270b7605fc2e6837d0da62bf419c87470e8618ec19d84788673395472c817f0eba05ec19c868485cf020406e817902f6049c2dd817f0b9a0df418c87450e821b4c31d874715fa11e4173833b8072024a173ce491caa05fc0bd808f05ce105420c89891c810b9e1fd92f31049020608d80dd02f205ec09385cd06fa0dac22182e701020c643a286d31cb218f458d86831566073412c4081888605fc0bc85cd06fa0cec3699375046e02646dc837b123e020455b437b82fe05e41bd8081115e16aa1bdc8bb07050cee221817f02f2247458c873106762acc0a5c09902950cee2e181791632231c0be899f0eba39540bd822906763964352815182a21b9456080cf015e37b219dc17f02f61a1c19cc86710ba19343b2864e85cf110c06e817902f6049c3a381c71cb21d0c31d8e49089a36e40e6c0390f8d071e3a389d6823703740bc817b024e05fc2e6837d13fa282445a88f50236282c36993750b56283c3938e650e8208dc34b81c6823705e40bd8a0913fa049c06e8e55023639640e68a0f0e4e19143238e65140227d43a1863b0c7a392471e805705ce110c22687c71b710b9e2dd817f02f205ec2e68a03152e11e4135c229012507360bc817b024e037472a811b1cb21ae4728817f11ea123413888b502fa260c50489fd1ada05bc1b985c30eb627a438d8a11066e15f40a489f90dc21ba45068a0509fe1be44484149861a0b2423e411b82f605fc0bc88f501ba049c1b985c30236283c3ad831902921a9435181c793ee0264501814b810236e20a4c5c306e61d6c31a817b02f222d40be898302a21b944fc8a05019e02cc6f6411b82f205ec50489fd024e03743a3872713ae399206ec17902f60dcc2e189ad02360374088810f0296071c33d8149146a0c6419b875b0ed2283c452855706262f9a0a4c1c70cf6052c0bd811b01ba04440bf8179021e23d40a48a0b091a1e0445a816f06e6170c0e682e704d6235443c884f0aae154c5078a050eb61cc4372426b82360374088810f038e05ec0bc814914161804173817b02f217242dd837906d61dcc38c8635141a180c30289ff04d627ca0edc1db109109ae0bd8179116a17241bc85cd06fa09aa173c17b02fe05e447a85f90bf61a9435189f70132280c04081f39b9a009c6e041c78b760dac3bb81c70bae05ec08d80dd022205e40878149141626b43a28f3d1e8a1ae479a85f70bea3ac40138f08839b05ec0bc88b502fa260c27f8a1d1419071e0a5817b02360374088817f02f2043c47a8149141612341388781116a05f44c189ad02de071c507855706261d3444e884f09f213fc5028a0d0dc628744fc8a3505920dea0e3c14b02f6046c06e811102fe05e408788f50292282c24682710f0222d40be898302de0dcc2e1875b038e1b8437486e7141a28142ee933105a213fc2a98731108e213c51a9355066e1c4c1b1860105ce22120e3c5c306e61d6c0a5817b02360374088817f02f2043c47a8149141609c43c0817d130626b40b7837d06d627e418682c9036228d43a283370c7a0d8c2228267115a1da433f89f704b201e405d414b823605ec0bc85bb06d615f451a877702f6046c06e810f022205e42bd8a030afa28d445a85c30d46052c189830d141e27e40a8c6e7038d052e06e811b0222043c0bc817b0afa28d42bd8a030d5227dc199867b02fa260c45a8579140e287450682d102fe23d40a48a0b091a09c42e4816f0b9a4c0c30086030dfa27fa0a4c11b01ba043c088817902f617341be86d3029215f42bd8a350d2e280a0a4c11b01ba0444087814b029205e40bd88b50b9a0df436993750b56283c18985570efa26b40b78be0829705e40be817b130613f427f89ff029628320a4c0dd02f2046c088810f02f622d42e6837d0da64dd42d58a0f06261df433d817f11ea05f44c189ad02de168c241848b140627fc0a6869b029628d44fb8a0d066e09941688d1a81bb046c4d6817f02f205bc0bd83730b9a170c1be89cf029222f44fe8915039a03744e982d102a2168c246848309162b7c56b8ad30da6053434d81f30cf628d45548053067a099418f8d1a82a305e40a4811b139e05ec4fe80dd13a613fc0e6855902de054451a857d03ef213c44586f910dd05462dd836b0eee073408d89cf01ba274c27f817902f605244fe855902de07dc427888b05a217341be815126ea1804389415182f2052419c8ad70cf6073408d89cf01ba274c27f817b13fa15640b781f70b621e744058835109e21e40bf8915117a17241bc85cd06fa2b7c4ea815113e2188c3028ad3151a078c1f983f10be20ed42fc845301022aa434f85dc867319ec0e6811b139e03744e984ff02f2) (q (ReplayFast.packedGroup 6 0xc449b08134817701ec06e817902f6049c04085c90b7605fc0be88e7125224bc47b83350afe02ec2ac8311026a1c6c3df9353107e055429480d501b6128c275892c817705fc1b985c30eb63994393893080f7023c03d841502fe05ec1b9837d00ee37bc113407b82f205ec09380dd1caa023c71e808102fe01ec10282071c6a002c0368039042901ee06e817902f6049c0478e3d0102395403d8e49018636e401c8d831c7a030c6dc817f02f202ec1fe882d0f2609ac0f540bb9c7a046c0618d6d0afe194c32885570175046e4318865254e1e4c1fd814b03d502ee0b7817b02fa123405d87a30f324d4c424815302ae03e41aa8335058a261a03dc11b02f205ec09380dd1caa023c71e808102fe080c02b84e91c82360c03d857f042a0fd403c81510d7e391433c8817251e214c0f486530ca2052405d879d108501ee06e817902f6049c6c18e5502fe080c2748e410236015c04085c90b9a01ec6dc86bf1c8a07e41f7867914be205c42986530ca2158c16283111901080e0bc817b024e0374040817f02f205ec274803f00da080c2e5821580f636e2101ce410b9217340fc81c787de00a20a8c04502fe05e413541498aae1c9c295411b81ba05e40bd8127011e020471e817f02f60dcc1be8077044e21f401c803f1b72030c724408f811e046c0bd817f0e1502d60bf83730b861c6c393875b12cd023e0bc817b024e03740bf808f0fd238d2047c17902f6049c06e808f06f602d44ec8e650236052439287231915052605a89d901ba05e40bd81271cca046c047837b191e1cbc68140b58302046c0bc817b024e037472a808f1c920dec0bf83730b8605f43a3875b0ca618f43a2886310ca4ba493c81491c824a5c1ca8189031a12cc14980cf1b0637b401a80b511fd052631e85bb131e2d044be81fc823705e40bd812701ba3954047837b02fe17342e18441007a0e14006806d040a17b408d8e650c7a1d1499889d904061d74352874713d208a472c86531ca2217c35c942d0d0d046e06e817902f6049c2d0408f82f205ec09380dd0d8a012c31f8411011e395472c84150baa081431f88610452110c1c485bb0b9a046c71c824508f617f42ee85e11ca21ae49b787950ca1046e1be84150c7e21842ea804b06d6069c12d86bf042a08140bf817b1c6a13a47208d8303f20ac2047c63f0096104420a85d5040a2184362838902f205ec09380dd0d4e118c1238e451c7217742f785ed0bc238d47208e510386329a040c0dd02f205ec093808102a2023c0e38731023606c40a486c50d5221820a4c38903621cc472a817f02f638f42d58149040a081c71a803f001601b20a4c5c906f21c641c4814925f61a8c01f892a829339440bc837306fa089c5508603046e2a6a08dc1c702360524188808f02a202040bc817b024e037472a85cd051638f41bd82e71cb21ae4728841d13d10dee7248e5502fe05ec20a841900ee1fa44c78e4085cf05e40bd812701ba0544047811b0102052418881c7051638f439885bb007a080c49982471b72007c71c428b9caa0dcc72481b11cbe0a2c0f2837906fa0dac17382270bde002c1bd8415083239041d984c30db634fa1bdcb2b1c8a1cc40bc85cd06f64bec20ec87711810dee0bf81790bf61a943518e39013236e419dc449067308bc54b42e79caa170c0d8828b0e6205fc0bc817b0b9a2a7c48980770ab20b142208b410bf20084722428b840a081c71a85ef00160a9c0d241e7889a08cc54b414982a2052431a874303ce05440a4863502f222f404080dd02f6049c2e483790b56394438c8ae10c062b4c11bc5c902fe05ec2e6803f09d2104c23183ec83cf05440478149010205e445e8add02f6049c06e8e550b920de472481c70b56394438c8ae10c062b4c11b81e715a908de31a817907ee106456b8e410d462d020f3c6350b9217342e18441168217e41f841c782a2275c0a4c1b1011f054404080dd02f205ec09383190e8a1d0472c863b0c7a0524572867f011e2aa20a4c17902f6049c06e8e550102054418c8e590d7239443a2863d0c76174c2eb87410e36046c0bf837d06d60c440e38559029224840f3825900f20b120f3ce3d02f20dcc1be8ab90462079c71c8aa31a3a089a0a4c5591caa396435c86bd0d7635b40bc816f02fa0cdc2be867f011e264c0a48aa50dc22ad437c8710811f0df41b58259039a0df41b5825504b2395472c86b91ca2174c2eb86b70b761734239808f11fa0f944928621035e1b8414541c79caa396435c8e510d7a1adc6b685bb02f205bc2e6837d06d605f44ce8b15066e19fc33e8ab115f6052412c8473157e023c370862107ca23f20a8c0dd02f205ec09385bb06d639940a881c70eea07d60fa87270e422c520facb5115b9071e0bc817b024e03747328e5502a20204323864506e617342e1837d038e08dc56e88bd15aa2a64554871f03ea2b9211bc17906e617342e1837d0e4e1c844628af3153e2ac458a81f58d4a1a7c35485dd0bda17bc22086c5044d071e0bc817b024e03747328e5502a20204323864502fe0dcc2e685c306fa08a40fa87270e42231448d8af3153e2c540a581c715f507d6114817902f6049c06e8e651caa054404086470c8a05fc1b985cd0b860df456e88bd122a2b5454c871f02962b9456b81c78d461a742ee85ed0bde1104430822682a305e40bd812701ba) (ReplayFast.packedGroup 6 0x190c0bd8487091a0ec411b86610cca017c1ba819681f7052c03d817f02f205bc0bd85cd06fa05f44658add139a253c09783170412060c3bf84ff0bce25240ab8a35067e03ec65483610c021b5431683f7192a1a4c2ee43f782de052c0bc8add02fe253c0be89cd0412060c3bf84ff062e04bc0bd807b1292055c51a833f01f632a42c58643090601fc1c882691742198c02f8563109e4b521c8c79f0f32027a1b0c77f0c8621fc3898cad111a198c2228269174108260a58a33062e04bc0bf894f02fa27340bc8add00f6190c0b7817b1292055c51a877b041232a413880fb088a169427c889f193a1d4436f8cac841305e40bd814b00f625240ab820914690c5e097817d139a01ec321836105a20b240c18c3f0dc21b8c02f8c9d0162221a097c14b00f60d6c1ae831b062e04bc18f8ba1187e32b43318ca9072205fc4a7848d02fa27349fa84f909fe3274371818287232e8403d865b187e05fc4a7817d139a232c1bc837d006200cc5a48c8106f7063c9bb81e286331d4424388da85e309c42468a8485cf05ec0bf890714a2052c03d826904e228843318236858b19844d3420382f205ec0a5807b12920b14059810d139e05f436f86e1019e2b6405882e68167052c16289cf00f62524321817902f605f40ab8a3504061b7c37080cf149e28dc05982e79bfe149c0478df4840705e40bd89fd067e15fc0bf88fb139e17241bc8053134e155c3a488931136228443a87690cf61c6430088cf14a6186c1018a12858b01ec4a4814b0c8617241bc817f02f205ec0be810f022223d44c18157146a1cb42be8337058a283c189874b1126226c45088750ed219ec38c8601119e282c30d820313e50b160bc817d02f6260c36f86e1019e28144fc828b816637fa11bc17902f629f40858b0e83f305e40bd814b0b760dac3b98a350b920de438c89b500f605fc364861b0c3208540fc8031006e256a10ac17902f628640858a92841317241bc871902fe253c0be89cd00f61b2430d8b49040700c40fccdad1b521d7c6d241e98c5a13ca0c1c14b030632aa02fc14b02f205ec02f418382f205ec4e5415580f618bc3a187450b760dac0a985fb0eed054e317866682a317cc60c414b80f625240bc817b024e16a20a4c17f02f22bec4b6807d182904d631688dc823711a449540f986fa0dac12985fb04b103762e6837d06d61a5436a85f704a9030e13886c2817709c42468896816b0e2c14885dd09620af41dd408f8c62020601f8437082101ee0bc817b024e05fc1b985c301ba39540478e3d00f602d41038e35030617342e1817b02fe02d4102807702f2049c06e8e55011e38f41038e35001601b401f9329007205342dd80bb023605ec05a817f02f2049c06e8e55011e38f4104807b010205f44b6894d120223b42bf83350ab204d43df935301ae055205dc17902f6049c06e80b5040a05fc72a808f1c7a081c71a800b00da00e46dc85cd0b8601dc01f93291c92053422684491cb24c9472240b580f6023c040817902f6049c06e8e551ada05fc0b7837306fa05f405d8227016a105443e803f1c92105c20d80c3120e23c44a7814b06220cd40a4813512da1efc982858926a620340aa80f91b05030e05a8415011e0dcc1be80bb044e03740bc817b024e395443e803f1c9210647208aef06f20dac061852102a5030e06e817902f6049c047837306fa02ec11380b5082a21f401f8e4907ee395420d807b010205fc73281491202030c4a64149811e0dcc1be80bb044e03740bc817b024e02d472a841510fa00fc72484191c8217c401c80050b76173408dc4790c6a054418c40c3866a030a05ac07b01ba05e40bd812702fe046c4a58963016a23fc0a48e648237023c1b9837d0176089c03d80dd02f205ec093817f0b86046c0c1c75b1cca052c0ab81830e4e1c7c4a9418392a21cb44c041578b760dac3b9414d8b9a170c1c483850881052e06e817902f6049c73285c306e61d6c03d817f1166253c4bb872112f217bc1538a1d0ddd046e05d8057011e0dcc1be82270236052c0a685bb06d618ec20987770c7601ec0bf88b30d464bea0a6c11b029601ec0bf88b30176015c047837306fa089c0bc817b024e037471e80810b9a170c724932907fa20b43c981eb0452053472c8635005a36e4043896d02a31a8c2ee414d845205fc0bc81e7012636e20a5c07b01ba05e40bd8127011e38f40bf85cd06fa0c643a289790da6396431d814d12e9046e05d808f06e60df4113807b02f205ec09380dd0236052a0a6c1831c91052e0bf817b11f605f4474851d1bda02bc15389408237020438d807b01ba05ec0bf817d066a052c08d88e4829702042bf871b0176015c047837306fa089c03d80dd02f205ec093817f0296392431d84e90e8a104c720814d02a2156418881350a5620fc3df41519c920e2419a857f0e3605fc0bd81511212055c295884310060bc20abce5502fe05ec2ab8553121a194c48188630dbe27a4974890b072239420a5c08f06e60df405d822700f603740bc817b024e0de40bf85cd0b860dac1fa8441029205440a585530a2e240c0a9c4c31a7d05460bf817b061a0a9c47c414b8292020419a857f0e3603744008081066a1c6c06e84a302961f2c3ff82f0829701ec06e817b010217242dd817f02aa035406d84eb1209052604083350e36037408dc5590187))) (q (ReplayFast.packedGroup 6 0x52c2e4837902fe05ec04e8a51120e01f41368271143208dc02f81830c361c6202fc07b013a01f40a5817b14a205fc4838271046e02d41368a1904ca28c41af8179141205f44c6837906d613fc02f80fd01aa03649bd8a4480bf027403e82e700be05ec0bf890704d2288403d814b14a209c411b866514ce157c1ae86430f664f2c097874e819f051c0a787a901f902d60bd817f120e09b450c8269144205f44c6837906fa00cc52f861d0446078a03ec17902f60274504817d131a05fc4838a511172052c03d837906fa03ec05a8147019e0d6c187830d144228f432d86e1030613fc03e80fd006200cc50c837b14bd01f603d817b013a22e407d80b500f205e4504817f120e01f4518807f14e2056452880cf061a28f4370818302960c3c5108663046e28d40fc814f01ba0cd432187b10f6e228443a82090d8e181410a40cf82f205ec0a5807b013a22e407d80b500f228240bf890700fa28c403f8a7102b228d43bd814714a20cd40be898d02de033c106818302aa500c3fd80fd09f21b7c53a420d89fe0b4444041598b7617341be836b0d5225f43ba825908f2054c317899b0821033e0fc817b013a05e4504817f120e02d403e8a310296053c03c80fb14a20cd40be898d117201ec2dd837902de0df401880331432297c06781830efe0b4423b940311424d540ac862f041228d44be93772656078a104c17b06fa0dac3b387690e0219ec52281af04b507e60bd809d02f2052c0fc8a50816b05ec04e8a51029605e405a81f98e36055c3958a34816b05ec04e817d131a05fc483802b016905660be817b013a2634067818309fe05e40a5815710de1be451a40cf82fa05ec04e898d00f6252437086df147a29d4067828a816b03ec06e817b013a29440bc8a09066a05fc483807b02de028413380b5030605543708949147a35dc1868362816b05ec0bf809d120e0374050826701f629440bc8a09066a05f44c6807b0b9216ec1bc816f06d61dfc16888c906c6035406c80db061e291453b8a21058213ac32d8669016905560be817b013a263416486e1147903ee06e817b013a05fc48380fb02b20554050415982fa05ec4c6817f0056241a0aac12f02f60274528805f062601ec32181550f4903ee0bc817b013a28240bf890700f60df41b5807900fa28c407d86f704b103ee04e817b02f228240bf890700fe29c403e8a31029603ec51a812f01ba294403d86430cf61a6c1d488a9046d05569e5874a81f705ec0bc814b00be03ec2af83b1013a28240bf8907117216ec1b581f914e2056403e8a310d5228540aa877482b302740bd81f914e2017c07d855b14ea05e40a5855f0762167c52883130efa0374504833502fa26340bf8907117205bc50e818305a21e7c1b187990f9e02840ac803301b6297c53b83bd0ff907e60bd809d00be05e452883130efa0374504833502fa26340bf8907117205bc03f8a1d03060b441c840fb80be03ec097c71b0b760dac0bc817b0296017c04e8a510e421dcc51a40fb82f6027452883130efa03740bc8a09066a05f44c688b9029601ec321816f0e9e227444f844505a20b240c18a3d143a28d42c5884f09f227aa06ec17b013a29440bc8a09066a05f44c6817f120e22e40a5807b0c8605bc1be85af0b4e121c2468483076208dc53886650caa198402f8a2301ba1d3c44f8445059a0b4450c81830c361a4c27940dd829616ec0bc817b06d61c6c3908a350d2e1dd204ec14b00f6190c0bf817901f626d4085891b01ba07e4097835705da0a5c0c184ff0412017c4dd88551132226c3fd8799041a03f400e809c841b052c07d810b02f205fc48d89b501ba07e4097807b0c860bb410489bb00be215444e864915da226c43a833315620cc45648031152621cc300861d119e08da104c14b01f626d408580dd03f204bc14b818309fe05e40bd8337146a0ccc558833115920bac0bf891b062201ec32185bb02de17341048237091a08340cb866d15e6158418b887904ce20cc427809f0846112c03c83f515f61aa423c431782fe05e448d848d0b760dac4f780c2841b123410587f30fde099c43880a30d8e00c43008873152508262dd836b11a507e60bf8179029603ec085807b02f61e043be823716261984331807683eb1a643a1877481bb05fc0bc814b01f6042c48d8271046e01ec0bd8269032e197c32b82651562231437b80dd0bb904be0bc814b01f6042c4628311136a05bc0bd812f0b4a13e427f8b05030628744d78a35088a222436f89aa825f05e40a580fb021623144da817b025e0b441648183157e287451a86e10e8226ac0fc8763046d04be0bf8179029603ec085891b062226d403d86430b9205bc0bd85cd0f3e111440383630fe220c443a889f260a1924576812f144a08240fa8489137615842ae83b1160a19841cd823707e6180417841f5829603ec085817915262bb40bf891b062201ec32185cd06fa167c18b86c3046e187436a820d00be1d3c0fa86970d324aac57d420d82f2052c07d810b062226d403d864302f6198c330819715e6083441788f308490c5e2cf807902f2052c07d810b118a01ec32185bb02f617341b5867b08a22bec23c847b07ea18c41de83bf160e160c51a87750e86054c2118af2841305bc07d8311100e04bc0bf81790296042c1c8891a825f05fc0bc814b01f6042c48d831100f6) (q (ReplayFast.packedGroup 6 0x1042068c00901a108ee01f84570856103a11bc4dd0959085e182828e829714fc0a58215885e104a106c56500c1082e181828e8413070c1e8805484070f4c0e0805483f310d403041f78122104a082d319020a141c1e241f5842208f40ff41df8ef60ba20eec34111bd076e0b88408819717d406540c98076032205dc5eb017501d601f8074836300343e641a58bf21ac20d1c5ef0345065e025876080e700f40394183859e192a04ec271013905be01f802c82b3090c2e341578c2e192a0aac1df06ee07720a9c02110d105163168144829f16341c9414b8c760f7a0a3c0430b5904be02185108223011c9ab410f8bf2334a086c56310a902ce31f80b280bf17ac02f40eb869603aa07fc04312c103f602286be81f717f49c340dd8bfa0f2a06ac0470b71033e1a38790818718fc43040bb8c66085c0cf81a5000207fc439828c816b0f5c1cb40b380961042057c56f0eb502861c3933e813f0bcc11d409d891a027c21080c2810315442d9854e80fb17ec12081bc80f709cc129405f8016088c0d040538bae174421383af0922103a019c5bb06d617cc3bb402b8b7605e40bd836b00f6190c0a5805f0056043c0888053146a01f4019859f0b4615ec5018081141e0c4c3a7889b10ea02743ba862f0e8502760bd817f02f223d433d86970186282a040c17902f6052c0298a3500be00ac088810f00f601f4019857b140602040bf88b502ae18bc0a985dd0cd201da040c5bb06d61a8c3bb407d8e36055a019c17902f6052c0298a3500fa017c015810f02fa04444c184ff02fe23d43bf807b0c8616ec0b7836b01020d5419989f7013a00cc507874f113a213c243848d1402282c32a81f4806701ec03e877f0296017c015810f022205e40be817b130613fc040835500a628d419989f7013a00cc3fa82eb06b205fc47a86430b7605bc1b5820b0142065a04ec17902f622d42ab85550aa6283c5008a050cb206c435286e4810305e40bd814b00a628d403e805f0056043c0be8111130613fc0bf88f50efe01ec32185bb06d6020443d809d032e0c3c13480330b4e155c2aa8a0f1402198450589ef0d8500ce44f864302f205bc0bd85b10e9e00cc507409d82f605fc0bc88f502de02742d88487091a28043328a0a813b05e40bd80ae810301f40a5805f0056043c0bc817d02f604444c182d102fe23d43bf807b02de02740cb8081015f155c2aa8a0f0cda2802040c14b02f605e402f802b022205bc03e877f021e05fc47a817d13060b4404e819700a628d427f807b0c8616ec1b58081141e02863318a0b13de02ea04ec30f04d21112040c07d0296017c015810f02f205f40bd811113060b4427f817f11ea1dfc03d864302de0c4c3a78445113a09c4134884f1416065c24386651401014e03e814b00be00ac087817902fa05ec088898305a213fc0bf88f50efe01ec321816f0e5a15f419b8053141e155c189874f113a227c4278445090e12341348a01141619940cb405380560cdc02f857d0e5a01f40a5810f02f205f40bd811113060b440bf88f50efe01ec32185c902de173402985550aa6280450286610cda282c0cb8271061e0bc422286010c0622b44ff87690ece0e6c33e86ff07da280c1de8a0680a701ec0a5805f0056043c0888033066e15f4396807d02f205f40bd898309fe1dfc0b7880b11420f62019c17b02fe05e447a8487091a28043308a0a805701f43bf805f029601ec321817f02f205bc0bd89cf09fe2524050810d0ab224540ab8a350afa00ac019848b013a02bc427835d04d222743a881970cc6014a015c05f02f205ec0a5807b129202840868157146a15f40bf89150ab201f44e784ff0efe05bc015848703ed00ae02f814b014204340bc8ad302f601ec2f38949117a055c51a857d0ab201f44e782d109fe1dfc32185c90b9a0df456a802b01020e3405786550cc2014c43f860107da4c5436a40af82f205fc48a816f15be275424681da810305e40bd814b00f6252402f80a1021a055c51a855900fa273c16884ff015e2b641cd8eef0a4e269c76e8659010102be05880ff09724d443d9402b82f205fc01589148143052c02f89cf02fe05ec47d802b02f205ec0a5807b1292055c51a805f13fa15fc0bf88fb00fa273c16884ff0efe190c0b780b3016a294c050835d04d2286c332866314960c6402940a182f605bc4e7817f11f605e44fe857f016a294c19f80a1090e02bc1628a4a816b09c424680a0816705e40bd89fd029601ec4a48157146a0cfc02f817f11f6273c03e877f02de155c2aa85530166014c5258a4f14a619b43748271143628dc18a80d7041902ce0bd85570aaa014c3308a4a8143033c2d8879d014102be0bf817b11f6190c0b785a7090e292c33286611446014c222889f0e9d0276019848b03b501f6057805f029601f40868179021e2b842ac807b0c8605ec2e6837d1292055c1018a3500a615f44d3831f0ea2224c450809d06b227543b4861b0cf61b5204ec07d0296017c087810d02f22b841018053063e156403d86430ea2226c43a80af02fe24542e483790e32180430d809d0d8e2b7a057c05f029601f40868179021e2b840be899502fe24542ac807b0c862a3416680310406014c18f875111321fec3fc885715b21b8c55d80af05290276246848b15be1864569407d80be052c059817902f6274c0888a0c80bf) (ReplayFast.packedGroup 6 0xac43b081ed05ca00ac28a8d5525651d863f587e525d249ec1cc818d09662e6a19dce691cda36f419d8e74805b015c0bf8179012a10542e685c3071a0fd422082230436015c3a88205088611bc0168229152e0ac4736475182fe05e41be836b04aa024c102837906fa1d740ec87508ebb39b474281e71b791d462dd85cd07ea11e41be836b04aa0de41b987511d9a36347478dc5089a08d40e08b2e8ea31d3c0f38da51d52311496b8bfc8e9f377c6bc8dc10e9708c46108c4485630de41b9837d06d6363474780e305611cc63938ddf1b821cb61188447152d1c9e22481e7152e08bc7544711840a39e438880a11b320e342e485cd07de3bcc1e98895037e072c3da8f0e8e23366473c837906fa076474d82b1079e0f5c1e98f0f0e223bca392c7350ddd1c8e74c80ec85330a6414647218b2a13aa0d9c1b305191c7e148836906864db43344713854e17bc379467d868a19f2388c5f50c491c3e2c884b08e0312c425785010b2a13b237ec719073a1bee28584ac8df306ec13a81bc834b09040dc828303491bde3d586b10eb51b86356846b0ee51b1e3bb89110b2e12c2361c5070a1a12b235fd04d20a6111c82546bd831e064c37a456f8a0215bc030434b8076503a0b3c34b01e6059a35dc0f302d11ace2e885d70cdd0cae195828e8cbf0a9c32f46b1898212ba168c2d305a10d662ec882a85cf0b4c1ac82e726110afe3a9862f12921cfc2c885650a91093e12782be887710ec0f546a98c7a1d12352c2b9057a05a2351c98508f51a7e31f804b05f64d0234ec01326f11a6e15c81b68caf08f432b44018ace10042a64699809618fc0ff4683854e1a62040c68301011a2e159868b05191a662f7819e832b08e40ca469785224c441474695a85a2b1a345c2b505ba03b2341c54b0ace132a33ec34b05210a7e14f828e832b073c0ca43ed81260fb404b466189421b52107c5710285065610786610bae174c0ca4669857a06da333c303008e07ea331c2fb060a1dca330c20f04721e8232fc1a3051d196608380ec842b175c10a84108caf140414a4655888e0272048c09126d1194616982d90ddd02461d98091095d193e9b483af0a021bea310c3e71a3e1882218c431075d1926117823323d5191e36d90948c8b177c0e446338bea249a20dc5f90835076e3bd81da83930e240e4414b8c76052a0d8c6010361188e1c59330862f17ec18b43598c7a0d620fac03d03e910d6024843484b717d412d423b8c6e08ea096c3890259187e1c3929a84d300fc134461b848e17ec0dc461785061b5a2abc62f0bce02820a3c1470086155a303c5b50a91118e3a9873c8343118c9cf4195833e06540d046038c76249a0fbc04508ca07da2f5c38927d9172e23293868b8f1d4c99e45b98db643822d8c3d1184916be00f901e8b5b19bc348873c886b18ec21a41df8526077a2d5c7530cdd169e00f902c8b4b165c3b845a38ea6252439f848106d224422d0c49f07e5167e21b86768aa312cc2a8441b88361b242ac45618ea615844a4459d8ea61bd22c5c5bb0b9213ac36045118a221b7436d92208b13464c36d851e8b0714ac36d91228aff1ddc39e42e985d206222bec207035706240d581ea8af7115c3eb45798462121a0fbc3c903ee4e1a0c1c2470c72060a0fbc0fd08ca07dc3f645758c7a249a2b0c73d0abf0d1c3bb455988de09440d287028aaf09140c145558dea1bb42a9c2df07390bc631d82f084d318dc134455185261bd22a7c6d923d914ae88885298db2444a28fd1810a371b648c14519a36a1b648db4511a4361b6490e44ff879e31b227ec6db21f513e625a84f58a464ad226cc6db204d12e611a936e88774be4328431588760c52246c4570721122638e864e890f081c0f544838bce47a223ec94318d911de03080bd098212aa22bc419087d114e11981ee88a311b422e806088971134928443fa5d24a9c5738394886b1514208442f8db6452a212c6db226d0d8e40283628847005c7a844218dce1cfa1adc813072a217493d835a85e30bc429e8533061d107636d90a088370edc23782510e061f041ba830885e3104c1788410882f148c95c4409868a05a2201c5ef0bc244c21fbc5e122150fb62ce816887bf09fc9ba43d9803600947b743c5804e0ec600d8fb28727081c4ac4391840e1f5c3f58b5d03110dee25e84aa86eb0a041af4363838631b21b0c3d11f450d7e0dc81bd05aa078a1aec3d7039622521adc6510c0e0622174c2e90ca10cc61988bbe86b30c141004357a4aa1b649294355a4721b6491b434f8db648b219fc6b9040e251219bc6db235d0cd61a781688663106468b8816864b41b436d906e86330acc0de4317848e06f2038c06d00e215d40a14315887e0182188c58f25990c3e01f81f900c21154207430d8826103c2c685670a950bc623081f880ab0f5c0e5805485db05ec0bf806c83bf06fc0c5417182e2077a175c18d0ca60ba642987d485cf0d2402642c58b8a13b208ec11d05890b461a0805083f310ac0fc42cf88c2138430742c986820b2214bc5d1052d0b261a1864a858b0c940a1429789b620842564101820203a40dd81bd04ea078a14ac41312ae100a13bc343037902ae13b80aa8517136c1f480dc84e3089410f805084db091c0dc426988c6104c4af840e84cf0af414642658462417a12dc3e909be0f2a11ec5650ada)))) (q (q (ReplayFast.packedGroup 6 0x11cc3e3802f040a05fc0bd800b00de105409981459d7200846e2413382663c0478a87271bbd04ce04381e70e623732043ce9b003e3742018c17f02f20df41b580310072021c47540318266037c018802f028a064c0a48ea9003e377a0a4c38726490516017800b108904ce471802e81c700ec47e409d8c5a4caa043c17f02f211bc04a40858b76170c2a383388063021c01c80310109021e018837d06d619ec12a817f02f2024c042c0691b6a03943754069802e35e2019c02f265617742f888fc8063015c2dd85cd0cf601e423c837d06d609540bc817d01ca03b4018828f006602140348307003e3a6c74f85211d6101a600f8e9b1d3e148c71c40338b76170c2a483070a8d00c6019802f040a063c01881eb0fd64a9c143801f00563a6c28a861480af0dac017837905824c6a019c37906e60df41b58068806316ec2e6867b00f211e41be836b04aa0de41b98ebd1b1a3a3c2268235006100be102817f02f60dcc1be822700ae00a41c285e9001a2d64037803b0072037c31785dd005e021c2fc866d0065021e2f4862f070a17742e485cd07e2184c04e4069846608d4747403182fe05f44db893700622cba017c5c90b9a02843b1402980d2015c1be8373044e08140bf817b045600a40378005007600e406f862f0bba00bc07c86430b9216ec1bc817f0b9a0df40f183f301c60cec23a80871b7a35e46e88dd91b9a25140e589230caa2d4a071c5cd06fa17e436a809d8ea61aca042c17f02f224ec0a440339b8a1d3c6de402f86fa0dcc02b817f02f600a40378039000a089c01d80df0c5e08ac2ee80f900d2081409a81450bee00cc28a87530e7e19bc17286b70bea17242dd85cd08ea0fbc01782b1013a02141ff8827105a50b43c98689046a1992042c447089a3732017cef31ba216ec2e684750b920df41b583ef1b320f4c043838304b100a6034837d06e6089c10285c90b9a0004001802f010a051401480e307de04dc77940e38b76170c2fa81170a8e039400b8e18805308ac001837d06e6000401781450a2a08141138069010a04d42dd817902f617342e180290bea177408b865b01be048c17280e308f24e1c2a3851501ca12a437a8293026607b43f587e5254e053493d83ff029e0634742414f8db211346f140e382fe05e404a8093088608a41ff92e7104e3b3476886951da900a600085c90b7605fc0bc85cd07de11cc014809507a6038c6e68f010466113461c81ea828b0df41b98227026a16ec0a74085826a36146cc8d8d1b4a02140c2818d0fae1f54953928f028a0ffa0c2cd8d026a16ec149828f05ca07b43f592a707fe14540a7c3390c5e1582042c17f02f2110c22680951af100be1be8373001208ac0348227040a17242e685c307e600a419d8185005e0f5c6c28d99010a0a4c32e84cf01ca35fc0118d890aae03740a78338810b00040bf8179031a1f5c3ea92a7251e07b40f582e5045200ac0498515036202141ff402f86760de41be820506e60dac73f8d9f1bf21d9c01784b5002e19aa3b3c5c90b860a4c32e84cf01ca005c710402f831a00bc3eb466b9d42039478f465d8b920de438c86f284570df41b985e7044d061676283d71b1901a602b837d06e6089c1028069007600e406f8dc90c5e179c00f80211d26028476c40699dba3ad40bf817902f601bc0018d910bce01a4317862d0672037c774851502460b940f687eb254e0ffc221844d012a3722034c06900363b6206fc5bb0b86153419c406982fe05e41be836b0142177474985f9003e09540498dc880af0df41b98227040a10543ae865d0cd601a402b843d1ce23b7475a8d9101be3a4c0e08185070e187c2ee8dc90bf2079c77441859dba1d9c172802b051e145414983fd045606123b3ced91d6a3b7495d844308921f1c6e440df8eba0df41b98227087a36442e080de8ecb00546da40df8eba0dcc1be8227087a037a3b1c5f707e11d8600f801d1c110eee2e084b107762b2a3aec761005a012c3ae4761805a0e342e685c3043611023aec38927bd1d460e581c51cd11c462dd85cd0bea17cc23d46eb8dd63752336c015003e3622332c1ed1b89021e0bf8179010d027674b8d89013a370219cc02b0b9216ec0bc83730b9a0dac19c414d9b5a005c718402d805a088c0a68069279d0cee4708d9f07a63bea19cc0c90615027622783d301390ac62e685bb08f60e342e483ef02fe05e47808da51bbe0f4c043caab013a24d40438916813b05fc0bc8954805b00b420a837306fa089c21b865d0cd61994388402d871a081420a85bb0b9a170c1fa84410c86088c10d865d0cd619940348057005a028404e8e6d1cea06bc3ae8dbd08ea112454b82290bf61aba0d7c5bb02fe05e42e68093012a0944239409d814205fc0bc80070bb20ac404e82510125027633d85cd071a17241f785d907ea16ec0bf817908ea1abc11481af0c4a0ce445f88b111a2233403f809c8673038c4708a971bb2112477d41af837e06bc44a8b7701c50ac61fa85bb0b9a0df41b584730f8e09640dc81bf031222543eb87d501c64a9c94783fd028b07b428a82e5005501ee7148e0d03ce36d2016c5c30b9a0e341fa805708821994336866b0cba086c1118205082a0dac3a8802d00f6051422182b11cd239b419c8dbc856308141fd882524f6204c0c68551073105162e48379028a1abc2fc87190676) (q (ReplayFast.packedGroup 6 0x18ec01f840f045e06141be803f005a05fc0bd807706e6089c059863b081e042c1b581b102de03f40e68255031e04cc2fb8644836306c46ec85df0e220722117c22f007e042c1c485bb0b9a07cc0c78133070611ea19cc6110e310bb62f385c684d70e2c97d41f1816605fc0bd819301ef08bc07b419384d600a2059c0290b7605fc0bc817b0b86064c0848069016615340158077007a07c4049826b802e088e00e8d7880d300a400e80688327064c13582230b5109ae01480b301aa005c6c1422381aa0fcc76a86dd1d8101fe2dd83730b860dac019854b00fd073602287ac826f04dc0144193830a0794014817f02f601dc0178069832603f40344193805200940c98d94830b00740144137802e3642019c02b0b7605e40bd85c30a9600cc2a3407b8c6219da018c26b03dd00a609b80e500f63864018841502fe05ec70884191c4a01dc1118028826f01ec018841502fe05ec09b8185039a1fa44c741cd80f604dc10d8185830a00c209bc031082a02ce0bf817b01ed01fe059830a80f700c420a80e502fe05ec01f806f09d201fa018c0e5006238640bf817b09d200fc7088d7f021604dc03d410b82fe05ec267407f826e35fc03dce1501fa1d92018c17f02f617342e183f500fe00bc018807701c6042c09086350c5e110400682ed007201ec39a87330055042e01880e500fe38341fa802f02fe05ec07c81cd05da4d6401c8e031b6a17041fd882d0f26042c2fd8760821703946da85bb02f205ec2e68e2908f208cc5568a2d021607ba0e6c17f02f601dc07285cd0b860df40068137088238543a985f50bf2120207cc5bb0b9a0df41b580f9039a1a9c6768472824317342e185dd1682179c22040e3800a000c176403180fe0ce403f83f501be16ec0bc817b0b8614541fe882d0f2600c41a581228063039406f8031005e38340bf817905ca04840f7822901c6024c6da40e381ca05fc0bd85cd172208cc7048e290bf607a4063407f81ca0eec6da852101ca01fc28a80e300560c14718407f870e0eec0728db500fe38941bc837306fa0dac1fe8827104a50b41ad83f90c7a4cc405085c10bea17e47048ea1097238a21adc0e51c4a0fd41bc817f02f60dcc2e685c306fa0dac2f085ef0bda3a847038e1108821c2c1ad43f981ca38c46da83f50b7617341b583f91c5211e43ba844d1c5a05fc0bc875f0f162b1a1fcc3870c724c521ddc0e5077501fe072807f1b6a0eee021858b1c62038c0bf8179012a024c221822904960fe47148827285a2b1c716407f81ca162c71880e307ea16ec0bf81790b9a170c03c80d50a9a0eec1c388c5116611d403f88d88777162c0728e3101aa0fd42dd85c30a9a179c36e8e1d07761d822e0c0e50892113470a85f91c51038e07285150a4e038c701458b81ca08bc6da80151afd14860108e1480f703947128e191b6a38342dd85cd06fa0dac714807b08f21b4c12c844d046631fa28ec2e512b1134e2ef8aca87e705e40bd83f28053086c01444cf80de1d74176413781ca384409b8d7e805b05fc0bd800b0fd200b21f9c541009204921d3c9c501b631aa0f9c22f06fa0dac9848839074a07cc31e85c90b9a2d041f941f3845e03942e485bb0b9a07cc06e8485060a4c24015824708f214fc27543a58c7a0cee1c3863285631314256422f82fe05e409781f386f20dac07282c1038f0c14148419381ca005c70a40e581ca07cc2e0819300323a5a0c7c5c90b9a00340e340e583e63654072818e8457131c25641f3803617040138d8883271704072819303e600646d441f38db600646ce41af835e1d4475141af8382071473f419d87124a1a0c9ce9f0db63ab20c2c17f02f60e9a0a7c415256504de2e485cd076a04da016c17f02f60bb4016806e826f0fbc09b40f7805e01da071c17902f6011c092409d874a12ba043c5f7183102161f287e28067012409140318b7605e40bd85c3000a0e2c2a38124805f00cc0178085006600c401c81ae810b0e1c68a4033805e00c42e485bb0b9a170407b83870bfa00cc27580fb08f2021c9838084810f17c42f2858a806700c407b85fd070e00bc1be836b006606e412c808700160a3c0a78006810f00c42fe837d06d606e412c8387005e027459580de806700c407b85fd070e00bc2dd85cd0322064c0e98007010e00cc257847909861f2204ec031005e0df41b581b903760964143809d0d3a038a07bc0310b8203dc6bf801b1c2903de017851d006217040c285c90b7613b42e68475004a03da0c7cda90db6367207bcd951b9a3c146f98ef701ee135c26941858b9200c42e085bb09da00bc258800b030901ee03d8e18810f0e2c018802f031e06cc14780870bb906161c58031005e17bc42282a7051e06cc2ee8087000d04ce099833b1db1053e0ce8033800a00ca02bc9c513821bfc4e4403380ae1772018c02f006600c4002800106f20df442281e10be6015c493413386763b8c1ea8d90806300c4099801f029d04ce0bf81790b761734239837d06d6095404c81f2810f048439d80de80af16ec2e1863506960ce2019c0310b9216ec0bf817902fa04cc043805701261f1c35086a701de139c1c58032828b005c6cc4087828a021a0a6c0e101ce264a0a2c02f006205140f9814d0892007c74b414d840a053454b822f029f008474b414d882a21f20a2c031028904ce2dd85cd0062) (ReplayFast.packedGroup 6 0x41d4236c6db20f1116e872801d20d50a661598298809f0114027445189621106256938712ba163c2b2882100c1042e01f810a82970c840a5417d8b2a05f2210c03f0205104636d921e81bf18ec06f839b0a7a1042203c23f036d030e18280ab851e030c148408b811602aa061c2d3018617543c6804c87f30a1c67541bb8bfa06ea0b6d2bd01e90496092816d02510fce2688841072d0eee1eb81cb16d10ece9f1839507ae3f82037c0a700dd00ee272803a874f08a43c1438fa20e1394924403b807612c21bec5d3050e10820bcc4b102f212ba1bcc2bd0c950dce147893900990dae02393b1029a082a1b0c28305aa01420fcc63b03f10d6e17f8745069a0a4212cc36506e209621a8c3510ee50d66205840d0ba600041d9401380264c6a1a5c58708fe213a197c1730ac6236c08643158c32235a188c71500c10c3e1f7846d0c1d05ae2c9816a85e3174c37642e385c6144c98c416d868a05b2173c93d27310b5e2b6849700c10b468278649237d0b2e0de86f9016e0a44164c32106860142157c5f7057a178406a817f0bb90a56159936a84e312ec0304269839611f45de4253888e08c4973422fa3e6072c8cd422389521bd210ecf9d06c23e6a10ac45b00c108361c7818c82cf059c0b541f98a661042051c27b0ce100d601a80a283e716f438c40918022131404841f18b1e183a0eec5fd01f625742c78060805303bc07a850d005107262fa87d117761394046825b0b1e068c4ae853100c106c62c98599096106be2bb832f028506a624783eb075d068e25683110961065e261809081af0e2c08b400f801e035a0c9c5890dba147a0c7c50109cd061631d81f681230244256418385220a34164832100a1004e009865e82ff004c1ac4091802602420bec0130c9d05ee009856e82f3004c32b416f80260a520abc0130429053600982e68297004c168414580261a8a09bc013062904ce00981828243004c23b411b80261142085c01305e1040e009814a81fb004c0fc40f980260c3a072c01304d1038e009827081bf004c2644075802601d204fc013013d037600981dc81b3004c10e40d78026068a06ac0131079032e0098608818b004c0cb40bd8026173a059c01302ad0136009804c815b004c081408d8026032a042c013018901fe00980bc80db004c056406980260232032c01300c90186009806080a3004c028405787a20e5c95883fe8077004c2e893870b1e25742568297041900ce21380330002103a019c3e1084e34441d7402f84fe1c12016c045023500a616b8106802700b40bd817f09d2004c01d800d00da0354017401380d200cc01684c30026172407285bb09da00a40bc85c302fa152402b8f051dee391477984d70a46278406b8b068067172407285bb002613b401984ab00ae3c1436d8ef680af009401440338b9203942dd801309da170c2568548805718f45a04013805a00ac009861f032500ae01680e50b9216ec1bc837d010a13ac01581d900ae00cc06c8028805700ac2dd80e50b920214275802d02fe0e140bc85cd06fa04bc2fe80dd01f6308c1af824708f2266c31f81f3263e01fa02bc5bb01ca1724275802d06f20df41b582c103b2037c019cc23035e367c6c281c31b1100ae2dd80e50b920214275802d00520de41be836b006600ac16081d900ae18d41db815104a602cc06f81af0445037e014817902fa13ea059c37d06f2076401480b301be036606c80e701c2264206fc1a9035e362206cc02902f205f44d480d91521015e1bc836b01ca0b0401685bb06fa1ddc12a80fd124a037c02b80f901c619fc05940578b920de438c836b0b761ddc01480570f862fac6358b3f0cfe181479640578b920de438c836b0b761ddc0bc8057154e2b44566867f0dfe3d0202bc5c906f21c64014817d01b60e9c02b89a50c0a3cc206fc02902f205f406f89c30f8903f601683850b9a0df436986d5019317d408b40b3805205e40be80c90165038e01480e31d5103e6014817902fa1f0c07380e11345038e1578f4081bf00a40bc817d0f8a039c070899e819300a40bc817d029900ae2dd80e50b920214275802d0b860df41b585fd18460d7c064802b0a9203f40d08258819316ec07285c9010a13ac01685fd06fa308c1bc81e3037600cc1438b41005a0de42dd80e50b9213ac61187190ba61c92019c37306d60c2c0194085805a03941b9837d06d6021406485d701c60c2c06f802b0d2e03f431b840704b2312c1af40e38192021401685bb0b8618fc2a6932281930214016838501ca17242dd837906e6170c1b580c90e3217b415b84c30bba028434b84af0dda0f0c185854d0f56012c1654085805a4c8c01685c906f2038c2e9873309861bb438c800d0109038e0168b410b920de401680c90e3203941b585d10bfa1a5c39b927c819317d460c4031888e342a016c0690052051407180c90a2a00b420a83fd01c600ec07c817902f6048c172882d0f2600a40bf8179002e3634018819281f30354071c0e3005205fc0bc8023002e064c0978d8881c717342e1802d0882037c31781370eba038c0bf81790216000409080f90126064a085c137021600e40c940c98b9216ec0bc85cd019103de26382a90de902ce55780d9137100b6014802d016600746e440b3805a02cc01480fd004a3b62059c02d016605fc0bd818501ee3722016c1f10166))) (q (ReplayFast.packedGroup 6 0x206c947885324f207b40f5865303120634199826306261d341638e5281e317d40be40e78a0a0182070c5950b2e1ad206dc49308f1033e250847a8163140c24f806080d71414376405f850a198201bc07f0961000e3a985330bce1bb416f8003065200dc02f827f00a20bfc31785e70ea61cfc3b6806b0c221772035c6d50b8a1c6202fc0370a661d4c317805f026a0fe403582908133165c2af406b80061d4c2f386ed0a660b7c03540718e86164439f406d84f64d9202fc5330bce1d4c37682df000601ac3a9862f0bce19bc00185330dda154c16f805f0e3216d42de8743086e12b42a493b1069a038a02fc5e70ea61bb429982df0c5e000c035873e806f14cc00183290bce1d4c37682df07120e2c01b805f00da087c16f8051068e118c38c85bd0c0d01b631787430e7e16440f9854880d70bfc071405f8ea614cc2f386ed05be000c194805f04fe014417f805f0ea61b243178ceb0521017e3a9800300d61af402f406b8bce1d4c376853305be000c38a862f0cde1764035862500ca09ec0ec813704ee1dbc39f406b870a0e1c24b83ee806f14cc00183290bce1d4c37682df0c5e00dc337806d01c600141a3835300d6048a036c62f0ea61cfc18080e2806f18bc3a9827f00da01443a1873f0eda1dbc29a80370b8a1b3c38c403786221b52001c5e70ea618bc338853300060a1c3a1873f0b220d343bb86cd0b8d00d62b3858d00c1000e01a8003000a18bc2f387530ce214cc15182a927620a4417f85c7050a01c201ac62f0bce1d4c33886ed006a184408b40358a661d4c2f386ed05be1c643a985b505da00dc23185670c5e1cfc01a84a3060e10dc2a4403785da18bc2f387530ce212643768533006e159c2c880610e2a033c2ee403785da18bc2f387530ce2126416f8949068e0c8402886d10d9a15842da8586806b179c31785dd0c5e179c3a986710dda184401a8743019e1cfa01ac55d0a660c8417285e70ea61bb431786710c2200d426882ed0d6e1c3416f86430e36168c28a85670e7204742568287060e0c1417f80510d9a09e4142826f0b8203c406d8099016200dc84d910f22164374857902308a608cc3f387eb109a50b43de860b12ca1a1c08a811309e211fc384813103b502c626885c10bce1d4c376853305be190c38d80b1006f1c64277850f006d036e2b3858f269502c625685c1013203c4811909b221e437411989b317d202c4513403781b6039c0708999132e260c01b89a081b70f74086858501b616244de89bf138e1dec23f832e821b2b145618acf006f160423f877d065d00d631785e70ea619c4376853305be00d419c890e806b0bb431785e70ea619c424c86ed0a661c5401a837106421b5439f86910bb900d629985e70ea61bb431786710aba168c2ee85e70ea61bb4282850f0a261c5427782ed0ace18bc33884990a660b7c321871b019e1cfc08e803500a21a4c0a582c90daa0d1433d80371a6634d45e38c1f199e277c5398d1318c62c0c18f82610ac6043201bc55b075200dc53c8a7b14ba262c50f8a2f14de290c503831d04c2043623f82c302e100de0b980b113a2279c4f289dd0ef61d241a5889c806b097c1418279050a04342ad803519ae2f444f28b7914f20b3401b831b0162318201ac77d0e92226444d889f10761e6425b80351316287c50b8a2f02ea0c741668445067a29ea01ac0b113a223bc4d4848b0069043669981771a6a2f1c5b98c1f13be29cc3be831d059a0cf4729810c8b470b7c317846312920d1c19080510da21b3438c85b50ac1157615485328ab715742ad8a78875312dc41b879b114222743a48b0b0752353a067c62f0bce1d4c33880cf0d22168a2e6c4c90a7601822e4c82d0f26209493d820716fd0dce2c684ed0b7a1532100c1c7029b053410b4047808e0c0c0888373040104ee15e804102b61a2c09d829105fa0144203823f0502024a09dc13b05ea048a2e3c29d054601422e1c543253a246418393b10dd234f43a0834d0c6a1b1a2e0c5930d75034615484c701a116ee31d853f081516a622982330d2a1f9a2b8c3030155018e125804303fe018c04b45018bfa06e2092c541009210342308455095e12c409285010ae201820bec3e502f900be3a985ed075e0bb4017866e8b3f1d4c9de459d8fce50b42ccc7290d190cd604a8335012d065e00085ed032d162e1198c3b1a024dba2c4c9c901ce268a0bbc17702e6240a13bc5d9068209da2c3c76b0e320ddc36a45778382070c7e3422f8aee08bc7dc45778382070c802456f8e6e1eaa2b6c2bd0595152e2cb8462892311741f083c68863109c03040df8c76149421892df0922037a2a3c7530b3d14ce2f3859c8a43007c7aa414589ca0512286c50b0dc64b3c14644fb8002163c2c9809a88c718bc23142cb85960a32019c455006513ae98d92cf0e2513a637c81bd016e0b22273c0450205135e27284cf805212b2264c4b1095e12fe27084bf00c112e636c8fce892b04dc17642238e6e088a167c5d10de506a622c840e82fb178c1e583c90352178c0be41a187961c841e4414590421b044ae87d103922eec0d085cb059e14b40a2409d8bda130c1d5809d26d111ae28184ac842b11ac10a408b892a022a255c2a90519120636d8fa6854b0a94133447d8b1a153203dc43700f511ee24d867288ef0b040e7805083c30da415c81e088eb) (q (ReplayFast.packedGroup 6 0x45c22c7c1c70b17009c8a8458381ae45b41468293000612cc1018f8c87d3009c895439b870e0fa42c186db226e452c8c381c3038e0a448ad82e50736243c8c541c5838a4cc22c4c441004642ca2c1c583227a457c2c2c441004642a22c1c3e907a615fc2c18585228e450c2c3c419038e0a3489d8293040e10222c2c1c70ade16148bd917d03864bc41cd4585851a0a44220829305ca256410385628b07449489784410b03008c851457f870e243a2b7d1530046110485344a78f264b421f4c3870e360f4c4938117070618f41f486db231e3974730913722b6452c8b3918b040e043420c92d1094e4bda1f4c3e907a515962e483da8ac7008c85843e9870e0e0c1f4914900323e4a1f4c387124e18f408b85631f0e44a489e9163229e0704118828d05260fa22b1c387124e18f408b85650ac63e0c7c08f910acf08c422b87eb090d15967c280192275158e2b18017214a428c858829103820b941cd4563888200648a1456181da1e1c07940d985320364341455fa6760d1a289c5c7051d133600883850bda0aa426680d32786203a1e9c5130db645e205dc5ef054e4c6c14781ed0682052c39b875701760c2a1cbc3d3072d07662aa84af000607622aec5f70595156e02182008a93002c00945138a2645ac00d8f8a8a8b138426d85ed098610b421480608a27144c2fe914100323e2a289d1770882144a299c3650791110627284411775145e1518bf68a2742b400b8f8a83b315a42a641a5854e17bc98d81ed034a0af40ec8327051d100e29786b0838b100c05ac0b51f01051689c86d9226d02d689b86d9003644e489580b52266155c00c9124816b44dc36d912f0db244e400d912b094a44a41eb8513016a44d42fc8145002e428a05ad1370db644bc36c9139003644ac252912907ae144c25980b5102a213435c8c6d038a06fc89281bb002e0af48514513800612bc0cd91330a2a4b0489644a58716065c9644459a7620fae00d8f94858301440ea82c081cf163407343e18db23df21b2c4db02350b5e8a686d92295059e0b380ee84e717ec0f4422784e609541b2822684cb121c96b8bbc80670f8422a803304ca0b5a1f1c67707c619d2057c327015d0f8e2ef84a480d317b426182b700d20eaa16bc5d3075d0b461f583aa8563116416b40cd856200441f184c509c213941d683e1077a0f0426480610ad6033211ac67b04690996000840f0bae0f2211ac2d1046a09921c0c4e302c600a2062c0490a820e042069289018911ae284846a83e749e40f944338052164c5dd43e389760f8c14b83aa881710cc3f642df859e1c641b782df0f2d0b3e167840b0dd9142e03085050df5140e33e81688867175c2e5440b865a1d6a1acd3330aa905be0b784db08aa12fc11784ae82df138426d816f0816175c62684e109b605bc25f822f06b1102e019822f08150496006819c817b02f405540c588ca0492058c045066a02c41e440bda7020bcc17d80bd018910c634f8050885b17b42aa85692645107e1b8827b083d10a61f083ab091e313204ec3e50139037e2f6800d01bd05be2168430806b18c42198429006a05ba278c5f501ad06a602281a889df1fb42b3804e896f130c00144a180c201fc27184b0867320b419c41dd8bfa12b40ee84b083a317d44ae81d10795122e024854102ad11fe00e80171ea9041625186dd0b0503360698105019911ee30e861686430a44190828c845f14dc1174477886610a403043518f120d443b986af06d234c2229c0171fa907160e2860c820b0b7408243e9840e30840c341d187d201820e7c1cf03a20142222c2bd01a90bae103841905d61114149886517e60a3a222c4190ca510d62f080d518be0acc15c80510b8e4cbc147439987324f2440b8293251e2fbc1474409831a4f243eb84b3254e300c257440185f601421f7c2ff05220a3c1a6837c87bb06c420443a98ba6174435689690b361dca0c3c207030d0e6e103868086db08e4179805086c3081c610818c84e314dc296827109590d6e025817886a713842608060869712bc2f385e1051e052c16c43478b8e0c6a094c001060e10d42a2806702510be61b682f88483174c2e8805102fa09040dc83610dc10be617c9386867b084c0fe4333857a0cca16cc28d0de20b6437e433990363932199c5d1059502e616e80b9020d0b0e1b482c2865f10dc0e6431f80da0a3218ec5d30cc607f4032828e8307113411992e6816f1be40c180b705190c6e5fb828d05660142189c2b505190c4600d80271f310c3e36d904286031b6c8ce423d847a142416bc46700c10b3600d8fa085930bbc2d442c385020fb215fc2c300460afa161c2c3203200647a642c3803e007416142c785c21eba161c0151ed50afe00e80171ea50aae36d915e853f471c36d91cc850b1b6c90242778db6459a131c6dd0db648fa130c6db2479097e103858a849f11342c5422f8a5a01820fac5f9070e07a20f6c6ef0dea142c967413182620e6c0f641dd8aca20840ee41f38396062a0f6c5b7061d07ae15f800283c30aec38f40638c72018a06fc03f01bd076e0c0822e83b30b5423b41a586ce07820bec5fb034901b616d806c801f0aac00741778bf233ba0bac58f080105ce179829e82e311bc6a0414b864e15ba098c50905ad048e2fd824e822b18e40fa411386b615fa086c419040e4acc94b8517102e) (ReplayFast.packedGroup 6 0x914021896b16ae0a541bc800705720b0402d83ec88f705c42ac847b0f810a860eb825b057a0de437c85610486041c1b6828980a20a841444347868e05360a681c6868f071406683d30aae1b6c1a3457f884a0712184c6b9061115369f1881710523aea136c025004240520e2c0cd07a607148af912f032609b42a6916c8adf0094857454d804a15b4857426d8afe45f42469153029a02da0e2c1c504d90dd62b6853286131064226845710c621ac326871d0d0909b6066856d063904be097824506ea25aa0ecc5e7095a138c0ec41c5819a15b413680cd038a01c6311863d060a085c99d82090abe1b9c363823900e107162cd81c507a603342b683090a9a15bc854802522b915be2af856d07a610bc2b785850ace00848164585804240d22b7c23f037200e4161454da2560094851430983ba0b2c26d80b5061245848a79163040e100c2af80a9205e093c8b2851f842a05f2204c2a9098e0d2a184c2cb03ba15b4201855f01520c242468409002e3e42184d0a7003a40b2054c4e109b601841b2823f01520c2205ac0b522610d4e03281fc8557029c19a41c585560714066835307d70fac8b944358ada009485943538db245d42b6802521690aae0e2851f0556072418ed0b3002e3e52155c1c5039209b636c826d2169016e02d82f303f509b600b8f96821f043c19d828b03ba0d4c21a407180e209b20e2c2ab038a0c748b6801b1f190c761c58927019a0c748ae8445004a42a218ec3d301ae17841c589270c460334222842f063a159c01290b0863b0094853426d863a09b2155c0cd070e07141e985570bc24cc4155915f22fa12348a94347a2ce462c246915a855703340eac28b0bc24cec0ee80ad08061384242806109261ed40ea8346838b44dc89781c5055513fe03083e70795071689483d301ae44cc20c838b019a249c22290a3038a009489541c58806033499d838b070644d40e291270bc20f4c0ee80ad07961384242902b08f2110c11984930fb21ed417281d50a25131610383fc885f45c42b3915087fb070c3c792d087e3002430f4209842e0df40e34005800a071a08bd2d718890336066914b0b2e03348a58117041210fc8a291252716451c2a2913f1f060e141ea85ed18ee4cc48a482692275045e0668117075b10bc8a14117819a452c21f82090bc6033489283d301ae188c8a3913b05a23062066c117075a0822008c0cd00210eb6252819282eb0da49b640118022131497f84ad06e61374271854d0b7e04ac1f883ac819b033426292ff025612b4270854c813b0f942f184c3013a312c0ba83aa875f130c15b9323085a11f208bc2090ade045c1fe918703860e142f68c77121e4cc48c7918b22b61ae41188207090e10ec00687e7082a213427f83ae87fb1b6c08b820907fa00640138f888b0712bc25687330aa90ff62a2857a822f15bc10483fd022e462c2f1838518ee4cc48c7915b040e4b443f2927b188a3e521fec2090ade1b6c1fe857b80323e3208bc385022d0ff621483d301ae178c3118c190b22162c168c4c30bc612bc20185150a721ccc2e483fd0dda1054168850a8853178c2618429010915be2b782088a8b151415b456fa26e129436d912e85ef459c36c91688413082417b85638946064a17bc2f7229646042b1855084a70e2c129918f026a159c8c542538462111c129872b0e5e1a3461e83fe84a7111c11882530b3a07ba2b1c589229514ce257837309590bde10482f7087f1b648a6418d840a063217bc2f707dd1026220856721610fbe36c802722e90bde0c984410db20bae01190b485571b6489c42098412459c1558209227a1614143c02722b9082617b820905d644dc8a5814d07a6456c8c381c3050e462c20c8207004e06248b9843f0fad0bae36d82f704120fbc175814d807a0532175c3d3050e0bac8a191470ace44ea175c2eb081214cc2b782070ace45ec0e1857b031110268be802722e200ec2b142eb88120bac299c58b0a66159e10384190acd0bae2b7820705d61d1c0f682930b0315ec0c64565914607ba204d17d0046164422090b0850f1d4c48785e703da0e2c14381ea87df449400c8f8085ef08241f7827707a61b6c89b82f72316452c20483870aa3009c8b944098832452c2f083832662463c8ad8231040e121c39687eb08ae45ca1f7c3ef227a457c013802322ba023485443ef87a60fbc204913f2286035c8a3838b224a17841c19331229244ec2238564881308241f783d307d20bdc2048533804e45b2002d331000a0532204c5e10c46162c2c88419040e0bac20483990e8e154217bc5df0c5e035c3a981eb0682194417b858300a10fbe1e983ef070e045c2999143228e023420c839b2276081c2b3c5c91c760e62299c387022e17841c193310b0214cc8a9856722fd15f622b87ea8a670e1c2f09331015a100c1e5833924f21e4c2be85a6879714cc1e54581a2fa02342b143efa24a44bc04685808737188c18283ef0d2d08261cd820922e6009c8a5420987360f4c10491250b2e0e2c89e8587121e451a2cbc6db2285082636d82088b1f18bc14e85c70b071b44071859e841308248af859b0b2d08262c183e90b1e243c001838b096645b48bd8b830411166e1c5890e8b07160c8af80d70b2f458c89481c70b26453a2c1c3e90b06163e2c785910b27081c28ec28d05220a4c28e4591804e))))) (q (q (q (ReplayFast.packedGroup 6 0x30c00c8f8482530e240949398878701241c48129000d018e234806303990efe02983ad075f00647d043ad80a60dee00c848086eb00647ce43638db6430a1a2c01f00a60b4600c8f50845b171c366859e83f300fc31d81f9081e104c29e80fc83f300fc23382b101fa07e20e0c279121d014e013805283273f147fe85791ff5045e36d8f66821707dc2fa81c080a7030c0294075886e0bb2029c1930216039408b863b021201d4168834503ee1fb40298437038208b41aec0191fb508b600c8fd7098a3f620e0c4650fda00fc0e0822c868b045c18ec01f05ef0064175c6db1ec107060e181c105d50b460c982958bea0a5203ac19300ea06141684075807e064c08581170c7604242e885f500ea0b443f684650aee0a14116c4150b6a187c02e92a9066a08a426f83c7079e08b41ca82ad0fba2052175c6db200d0b5e36d8fcc85a3006429042a18db6423a14ac3890c050a1e00c8fd084af1b6c7f4423d8db6498a0c9c11702ab1b6c0a2c0191fd104ce36d921080a7003401f85d110a24b7c29280530479045e0c98421026600fc2e885f50186045c31d8075021617e414387ed081e0efc0a281a7018618ec3f68257038601d411a8155165a007c83683d71eb90a1e20a8437050e486491a9271040e0d747fe4287886e10540e185b502120a1c232861f00ba4aa419a822909be0f1c1e7822d055a06b43f087db25d2212c1ca8c6d24650a1e00f905f098a421208bc5f50bf249bc90b8117086e09e46044117a4da081c2bc81171ff109e63a982ed0d66087c34941218a7e09e431d841312ae0f0c230812084f3136c1bd41c58dd21cf20c9c3890c76249c0c98421038a493413c80c3241109e61c483fd040e243c92741c5830a071400f80c320bd07160c28389003e420c1fe8207121e42120c9c13301ca06142108145803e421a099c421252102d6021824b0f0901ae02a819300570154015806b026602d436d8027231e17ec8a540b58266009c05a4133838a1b6c8c785f922e501ae02a802b0266051403586db2296009485982bd08b101ae015806b026619ec1da81a70bfd05162eb912f004e450c0a29153060a2dc42b741458abe009485782bd0a3a0814103917d0b3e09e41418668826700ac0a286db026645cc2fe914a828b0154015814500aa15ea0e2d17f0bf245b20a2d1430bfa45b205ad1430bf645fa02ac02b00aa02d416b85fd07d600ac02a80b505ae17f436c917500363e5a05ac0b50aa202d402a83ee816b015403583af00aa0bdc05a813380323e5205ac6d900aa00ac2fc9191016a015c03583d31f2e04cc8c682eb177613940ec81f1259902d602a814480af015403591890db2461a02ac14d00aa015c00d84a51f0d015e05a805500d600ac2eb85d107a607141e880570ace080c00d8f908407100c3a980030966143425e86ef0526083410282ed0b3e126401bc07f00c2152c01b4057838a080c89d85fb2676456436384470a9a015c20c915684070ed42c541c58ba245542b391850ea6000c259850d097a1bbc149829d038a45142fd933b0d8e038c23182ed0a7204da0e2c2031f1d015605a806b005617441e981c500aa12948ae4055885e45bc02a8f88838b02d4035802b0ba20f4c2fe81c522760a1c252913c850f159c8a3914500aa3e0a0e2c02b0bf202d403581c5050e0a542529164852b0a5426280191f0e12dc7c84295894a453a143c4a522c107161e9802b00d602d42fc81c484a7175c2e88753000612cc28686ef05260fe44ed8291082a0bfc17686b304fe171a0e2c0191f263e147c7856707fa3e44102800305da12f409b84e10a7212c2099c3d706c62efa02ac753000612cc28693c700a9015e23180030a2a12cc02b40b5816a01ae01585f700d60b5c015806b054103de07b8823264204cc19387aa826703dc411822b0eaa11f2035c14d00d600ac2fb83ad005617d42a88027005617d4099806b894a0f4c015806b032617dc2fa81c504a60a1c89e42538bee0a54168914b22b6094c8c942d18bee10fc150c027052b17d48b986d922e909b61a2830a80d701ac01585f7075a009c2fa917302671b6c8b6406b805601ac099826d0bee17d489f801f206104ce015806b0bee04cc89e801f205d04ce1e9802b052a04cc2fa8113085d0a562fa85f7038b0fa48924113880617cc2eb80030ea612cc25e84a10b6e1b3c089814f8d6614540a7406b805601ac2fb85f5026644fc01190aa80d70f4c01585f500d60714099c5f7026507162fa915d085e100c0018753098e12f41c084a1026e1b3c3594133804e006c7c1406ba256006c7c0402b8056064c035802b075e0712066c2c703c501ae015806b038a03340998375032504ce07880010266312c6118595052a11e415082d118f100ae0e2802b00d701ac2b1831d00d6071406684bf06ea460225fc31d00d60714066851b06eb130c1ba431d80d607140c982d1813a1512035c0cd0ada01ac36d831c80d7071406684bf05a215b42b7856d0bda2d0426182b7264614e4399806b09d90b4625f81c507a645b48959151271645c42f684c316820b442c144bf819a07142b68585215e005c7c6417782ee12fc042458583aa151221ac03927d10d1e20a89da838b07141a38435019915fe11f8c5c886b1b6c21a4347838a15fc1a385598db645ca1a3c1c509460d1c0c94295870e) (q (ReplayFast.packedGroup 6 0x43402c81090b86045c0a2815d02aa251c876415d821201642e1838d007205740b883b708de11ac2d084e10669057600c8f7a82ab05c41db846f08d613840bb80390b420cd20a2c11700b2042422084e50bf212b4142814502aa0d7402c84410bf204240a281c30ace094c00c900a82ab17e40d3923b0ace49cc0ed8252828b11042fc855b00323f2a08bc1450212045c00c89471fa1045e0aa81170b86014c02c85670032070c7f38fe50bce0e2c20181d90ea612cc28684bd0dde1284149834702b9055602c8230822f08d4084410d8226055408b810d00b204240e081c300323ff431a817108de0f3c10f8207031206ac28e87d310b60ab4940860d035a1adc1d3421f83ea3fea08bc10d2521044e08981c3022e087a142cbbb0a5e139424883e8843f087c089815100b204242ad823500323db422084e5177612b428a84b3050a251c7df42858ab6070c33d92b30832094c7e442358ab60b9a10fc1130386045c0aac109021a156c11a411382a20164084855b02aa087c118805902260164084844109ca00ec5dd851500320a144a38fd6850b12b425992b3082a159c2eb900304f20f1c1e78202846300647f1421f80b204340e0c0191ff1055600c8fc682a3054400c815500a607047f985f908823dca0e0c01900a63f7a0aec90f0ea61b2c3594155821a014c7f6415182a2014c084855b00323f0c0e1811784620f4c15681ad0fb61f7c93d928f0aca062a089c0191eed043601381090ab604344a38108821b0a14089810900a6069c0868155043e070428a8523022e00ac9d88307127205720e0c4b50db64acc20a8419050e006480681f505da0704808428780b20064803415180b2014c00c8fee822f1454291802b060e0e8a089c019022e0544084405982260dac02c425b8bea138427f40598226170c02c8b45022508d600c8fc4821b006416b4059821a01620c9c4150ef104365c9811280b3016414380530226009c00c8fc51fda3f842fa80c912323fec14982070b01016608680270032042408980411fa20e1c003805925490436013821f03260424089804102aa0e1c0038235096a1c6c06480590032008c7bc8d811afa043211ac041070e001c02c801900463d920c9c10902260b9c0208387000e016400c80231ed90166183804102b6096c1d193a30a6a016408d83cc822704244a38027022504a62e380510ca20a32089c109022604a4056c5f5080602b41e5412982260e9408982350252064c143c0191fa9064e1c38129070603242fa80191ff615f40c94113846a0424150855b050e044c173856700323f92173c0191f81044e089928a854304a494842578e7a02643a141aba4f21e4c0d5423580a604a400c8023077e3fb2078c00d01e104a60948109004e00640a8c3f104ad04a60138128828b00647b84129828a04a431a8151050904a60948145043e08d4029802b0a4605541428c4b08861b6c1ff837d003220b410384a720210a1636d80191fb908d60648154844b00647ef414580a600ac10f8027044a12d427a86db028a03241be42258db600647b3421f8032014c1924129825204242ad86db00464382094c0530056042410f8129044a156c2668284844b156c0139321055217840998387019218cc39a86f50db612cc27a921e843f042411a82a10212014c015821f0ab61b6c4a39204843f156c29184b509ea4acc20a8027043e0324208421f8946483417681eb044a087c17f85c706260142150c10900a604a62ad8128846b156c20e410985ee0ff402981090056069c1b589192762170c14982ad003e0a840e1818b004e1f4c3eb9281035a0fbc173908520be41d411a9087029217e422b85ed19310b9e02981090056170c1b586db20ce0d84323909305ce41e2150c2a1210510a631782ed0b3e105435b8c4687fb0bdc02981090056069c1b589192762170c14982ad003e0ff484181c30316009c3e99075250206b411a81f5210d0ff600f83fd004e1b6c0fa90788827252404c846287f71adc4b242f787f6009c2098635003e014c084802b0b860bdc19d9074884b00647b04413803e014c084802b0b86104c2128361210d109600f841300a60424015864706c32464149801904620d847af441380a60424015836b00323d521fdc053021200ac18393b107f624621fec10900a600ac9d883070c5e1d4c67543fb8c5e163c3a9834d0e7d0fbe085907c87d711341fd43e989761282084c0270211044e08980d6821300640844277a03a40942b3901a82d72eec2728539095a059c014896f06ce05aa084c01f04ee3d6408483e900463d321f4c4e50455042608481a710b2135c15f4223904608ac20493210552088a1e9c28d05220a4c172818b25ae07ba1dfcfdf03923dca1d6c5f508510df600c900c868b1b6c92443258db63fd218ec37d051d08b6317822c85cf17e40a484570bda0c9213bc31d003e00647ae41c1840a0ff2094c6db242903261c380c882171b6c83f405388420704029810b077e04a489741c180a6042c1a283c3225d014e0e081290382139c029810b0af5070601f810300a6042c00f83c32065019e9cc806705cd042e1e183ad084a037c01383ad04ee07040fc83ad0c76042c2ac41c1875a009c1e983e90382007c81a82070e963d3a1f4c01f2062039481b41c1981210dc31d8389003e40c431981c087a7) (ReplayFast.packedGroup 6 0x15b4059801d02ed02ce05985fd0ada007436c8387029218c4279414981ca4484871823322320be41328f7e816717f416582b301560bc4059410f803a43ba084c05701ca189c15084e5057d015e087810900ae0822084c057021e04240a4816a821f015c087832500ae05ac0e985f908821b6400e9108821f015c0b581d3021e05f20e9c5f9088209dc0a4c149052e17e40e982ca82d7075427281dd00ae05ac18d907e82d7075427281dd00ae05ac2e1826b0db20c920b5c1d509ca077402b832503aa13940ee805705a205ac0ea4209861241fa0eac05703aa40f400e90bc83ab015c0ea820920fe0c9600f91e28413075402b820906370424184c6d9210108260ea820884ef007413b420980ae0824168c6d904d7007c8f2420980ae09ac13b41d580ae0ed40ee81d520fe00741c741d583aa015c81080171eb5075602b8209003a1b640ea9108841317f40ee82cb1022082400e9105220208cc36c91090aae440c1328f728413007486d86d92212059e104862281f3000422085d702ae14dc29684e502ce1b0c07c42a18a7e18ec1c385fd0c4e066c372825684ef42f402c90cc84d70074084d04d021240f207bc22301ed07b64ae831b0d81074600b8fdc80af152402b41ad87f207b202bc05703a201640d682d083a306b402b8425035a015c36c81c180323d8a0c6c293031906b600f805682e316f42da84db03a1015e0e081710bfa077416584db05724b3c02b826b054e13ac1478c65034a1cd406c80ae80af05c42fe844100ae155c0d682ad064a05da118c6d91efd085636c90e2835b05c402b8557054104ae226882d10da166430a4071802e12e202bc1710bfa07042a282150882015c038812b035a08c413b901684630c2419390b904623dbc86b823304c90c9e1938567002a3da2193c0151ed90c2600a8f78835b05c42fe805700e207042a2801d035a005c7af405782e217f40e0854500ae085422082a1055a0c948779123223e0c2488d43258db20c9217cc6d922390a8600e8234850f0acc15c82a100a20cb41fc4241840e093a095c1710bfa11040e0835d025609048758567218109060b881c1003a0a1c820421582e2077426d85fd059607040be81d38abe100c28f417d870e17f40f482cb03ba136c96782b305720be40be837105461b5c147832703da1bc42e984c103a505f637b805104821bb40be84c104290d762fe8441211a007488a417186c205c41ae85d706da0afc0b5c22302d50db62a18dfd060e4ec4408874486c317e41aec441057d0d6e21c83aa86b318e402342f789ca12b45dd92cd00220bda0b8c171002a0d1a1a4c01d21a50d1e7de86d91f7506b600b81ad08fe0b547ab431b8b6a11e2005c00b1ac90c5609391fc838315240e0406980d2470a0e0c60100ae07540e0428785aa005c00e8f568383180402b84f1075a02342fa81c12192434485b839b0ace431a0e0c31b0c02015c1d685f5011a13c418a81c10ace0a1a18ac39b06290c6e00e9038862b007482341d3842a1aaa0d2c1d3034903de20480f685ab17f424642c185aa0b02189c281083d0b3e2e882ce85ef139421942c3898610b213ac2750585078615281e082f716cc0bd42f184860db205bc5fd016d0a8699d831a8263142409841f18b1a07c2142c1050a5509ce2fe847a84b70e2c13942538716001a110c63f06b50726317859e8067109c019411d8ad6047202cc18100b100be317802e83870514228813f89b6096a06dc0db1895049e36c91fa8223070c838405780ae049c1784047a76a011c1a481108257418400e90de824f17f42b6812b024e007436c908e824f1b6488b4057824e015c15040698db2470202bc3f5021e01a41fa81c9027e015c11082ad046b0a1436c8234844317d41fa81c90716007418a84850886088440c84af09660bdc871825321e2134c88e8419252e4ac41f542f79a16209440982f7252e0c4a18ac5f5003a0fd40e4838b079e0c54192c0151efd0c5629382f725820c4e36c911b09a6438217bc6d921dd054683486d920cd04fe2fa82cb03ba13841fa81c9027e0774270828b02a10ab681486d9204d04fe242813f08f1049e09382ad05e347dc36c91f485af467c36c919c855b049c150c3f50392057400e8170850f007482441dba08a0074862412ba232007484841278bfa049c09581da82f715a40bd84ae8257043c2fe82cb05720acc0ee84e10ada07941fa838b02560ef423c82210d1e124c40c84af0bc2249c31086250c821b7c160837f0ce904ae1fa85fd05960ae415981dd09c2136c0f2838b07920f9c030812b0bc2249c35884c10c8215a437a82f106b20c540dc804d0ce90a1600b8f6284a7448400e9096846b005c7b042319fb6005c876413f89260ae4159813e843f430c00b8fa6824f049c2fe81db8ada076c36c9119002e40220edd117002e401a0ecc5cd0a621322093c5fd03ba138426d8127079205461f3815083871b6483741278bfa0b2c15c82b303ba176c27084db0ada0fd41de8127092604fe2f087b505820a8c4b8412788f2018462f853101ba014409f81268383007482841ad803a108a0d5d1170db244620bbcf7d002a409a0b8d0570db241520aed0d502ab1b64869415180c2051629886b080d3308c62584e104421a3c034411780b20eba089c5c70519043622e8c4c80b3008c01381510226))) (q (ReplayFast.packedGroup 6 0x426084802900da051a0a1c367028501b6122804304ce15b415786690bae01b40ff4047848a011c9da820b0cce175c15c806512d505961998091057a0a449da816519621a2c076816f89ba041a0aec42b0351056e29d847282af15040bc4145801a18aa09ec13d0052053428c414386ee0ad4089413d81f200a4012855b027a1b6c8ce801f208504f61828b7106c504c613780f2805300a409840e9895608ac07480d0825712f411b40d78bee035a014c10d0212051409e80290256050c013815700363e620abc447076a006c1c58435057a15b42fb85c3043a3154201855f082a0c4c20341438286051e01382d6828704842b682bd04ce17dc1488321053a0c2c1b4834303c61a6a09ec12b028503062578707096100a60148108817f095c044c6e904cd00a605f814500520c44033c56d057a099c245885919621a2c07684dd0182041c0cd813c80530e2c0228007086a019c044831109ce01142b682bd04ce17dc0ab829106420a7437e852d06160b3c33e84a9005104f615e826705220c8414d81e10615019e1c58541127a019c09e8249101213741584145859a006c240414380363e6a09fc30f207d04ee00084fb0a06026a098c01b1f4904be39b8554824304ec090412d8db60094861412b928e0432090c2bd02b62d2c3458722823b00840129016823700840139038821b008400d8f508213006c0128f6881f303e436c86db236d03e68dd86dd236903be28a932281d7302449f843704360f8a05fc01b1f3d02ee8d886d9235d0226022863102f214b41c493e9181210dc15884dd0d862f8c07980ef056a022407180770286047419540b38dba4882056d1ed013b1b648f7408d8c7a051a042c207128e4212038c033070e243c84540618066155c8894057883609ca01dc233025500ce019805709ca12b401d8465081604c41e3403b80ae13942568033070e018402b84410bea139425684b100760bdc0f892cc80c3056c02080bf09ad00ee019855b00ae13942588dfd011a02ec019805709ca0edc6fe84b103ba08ac29784ad097a046c25083c7093e125c0148161007611042eb849d0b564aa4113825500ee0dc44b9405780ae027402b80610b8602ca030c06100e202cc02b40718ba2015c01981970986100c15b808506ca13841e0833509360eaa030c54500ad016e05283ec80af016c02b80eb0046016e02b805b006601c402b806100b602b4075c0191ef902b602b80610046016a054c1d121dd016e86980171f75015e01983871a2a015c0568057021203e4075810d09c200cc2ad805b015104362fa812c80b717d4019804304a6091405b896b0d4a024c15c805b058103e6019855b01f103ae02b80eb015b00cc2ad80ac81d7015c019855b01d602a2084c0330086094c232863f09961b14023853700ba0cd207cc4b1095a11440f892cd0bae011a075c0330bfa091405b896b025e0d7c075827b0ccd02b600c80f880af015c00c8057015a03e60118230815b015c02c801900463da202bc0f900ae02b405440f980ae00cc038c5f508a204fc2df817b05960ae403880b18bc2130415186f4815b02b401940718bea0b2c15982c100a208fc280405780e2015c36c8fa9002e4312038c05700e23e6400b90b680af02c402b8061015302a400b80f881531b647de406180c200cc2fe82cb05720acc0ee81450152037606e8512818b1b647fb4061806617f416582b903ba00e403081210189015e02b8109021a01c486690cf1ed6159c1eb90d10c5e179c101410d80ae04242e18071002e0432030c0330072136c270836505560182086c0331f62159c2018fb7007218bc0fa85e700061d4c08681ad097a0814148811b0ce20f7402f8094824308fc13a85008213042403890c8821301c400b8fac80e300cc2fe82cb0242077202bc03300e2431c2fe81dd0596048402b407180e205740ee810882bb005c0198fab0bfa0b2c090c4030152157a086c62f0ea606b428e40c58b7e05ec2e384c105b102761d6809c81630314058409d806605c42fa810d03b20272062c1450066122c2a080c507964c9c25740b1824202c20a4c413096104862eb8033008a119402784ef081e048429b8335093608bc26d84bd078e143c60482ce8213005c7d540b18066011423281f70b96174c27080b10a5a1304084840c825b070c01940fb81f63e9a084c5730aa903ee16a900c80af085487040338a9200ca01ac5fd03da03ea019c0350066015a059c5ed0a8a130c15b82c309b613841e0806106b60b7a019c03302de09c42584035821200d40598424821300d40599055006a02cc2fe856d204e042411a40b38db200d408481c1006a042436c90570bfa15b411a9028806b007c01a812d233a00d402b80b3025a1b648cf412d80ae00d405985fd0ada076c36c85fd0ada007486140b381ca189c15084e5003a42da01ac01f00ae00d42fa8441052a0074059815c81f31b6486a40b383ba0a2c27080b300c208bc35840b388aa0f9c2424035816605f401a812d003e0d2201ac01f02fa05240598057006a007402b80f921a500d62a080c5009212bc25884150966136c01a91c123f6081c1cc417d8db2007400f80b30212015c86a8441091603e607c819c82d716943878770829302cc0a4801f239904b602b863f008e03e409641498166042436c801f239d02ce08480570bfa) (q (ReplayFast.packedGroup 6 0x5fc01580870bee15b4087818481330e1c2fb8574810f17dc2b68085030e15b400e84fc810b17dc2b68086805705fc0158085244648ac913844d0132480c099c25f01e648a204cc30516e2007487240858bfa15b400e80151edd00ae042813300564944926924101e60262015c01d09fa2dc45b782e500560d142918183047904ce0999209060a2dc40c3c01d21e904ce00e8133060a2dc427e40858bfa15b49c58085030e0074887910b21fe090488641878bfa15b400e86db02ed02162fe856d168218f404285fd0ada00742dc417f81be05fc1a7922482ff17f42b6817f030b0074874417f8bfa043e2b686db021d05b683090650316418a0abc20503250126024863102ad058e102820c828b422c36c9088827b006c7a64131837a158416381070b6a141c0b6412d870a051207dc6d924bd03ce2f3862f089a08cc21482051876079c3f38415285a0fec2d540a9a49a0266928924f0132097a051c415077501b62fb806c8133112c83a408d803a005c7ac406d8716249a02dc0992359015e0bf805b0aae016c2fe806d00ae15b488680171ff5015e036817f00b617f404680570ada021686e80171f89015e042806d128e05fc02d85fd030a015c2b680a305aa114c87440a3a4d648c42af819724d20cfc7f6408580da016c02b819880db021402d817f011a1044042805b128e01b42fe856d04c21b6c07d80172235021602d85fd02fe0234042856d0db63f3400b90e0810b016c042894700da17f436d82d50ada02a2036c17f00b617f40c2856d00d9021636d805b00ae02648dc406d8db63fd400b910680b705fc02d824500864c2202dc17f00b6028c0bf816300b7016c042806d02fe02ec3e081bf0c6a094402d80f3234e493c920894703824892079c17f01761f040df85fb0ada094431a82cd03b2009487f910d038243a2036c06d00b60216904801b1f8901b602d806d02fe02149279251040e157c0cb924d0d72251c91289451fc10216012805b01e602144a3812d2216443487f910f031643a2096c05b00da2dc413382e505262564103801b1ff5021602d806d010a03cc098817f0abe08fc1e1805b00da0af40dc866909561f5c0fc92e90b7a0c4c20a801b027a0ecc7fc408581e601e4042812d0263066c887412d857a1472079c17f032e157a02dc17f01e6016c051c0a30f8103ce0bf816300b7016c099817f00b604b436d925f0abe08fc0988b7104ce19a41728293037e03ca098c1af09f9016e02d81310bf615b436d81dc826305fc02d812d0f8206fc2fd856d017618d41288c770abe028c14186af08861b6c0988189040e076a098c1870261077601290e080b7016c36d801b1f9906e613381df0cd1016e0bf805b02c718bc0b1933b0abe179c00187530a1a1bbc1fc8065080d058e2fb8197050e0b2a02dc17f025a157c02d86db02c606e40edc025223506e62af8197128e009488f9107222e43bc0c5c4190a99061e3eb92a7004a441c1ed90ee82c708fc5b882670cd20b9414981bf01e604c600d900c81e7081c65c818680b705fc2af823f267604b41e180450db6016c2af819703721744022823f06ee2dc415e82670cd212ac0988293037e0a040c580930faa058c42980f30dda1d1c39b83a1082a251c0ed9275201a0eec13041db840e194a0dcc045078608fc2b68275037104b60968336814718d42af85e70ea61b34051412d821217ec2b6812c838317ec10381c10832135417441d98bf631dc0bf419380060bb4259819283a317ec63b41c187b64a9c1c841af802e3fa202fc1af00be01da0ccc0992365063e36c9210817702ec2f5413da44a006c7ea406d827a469a023c043048a011c036818f0bae17dc0cc81ff06460bec1f6827d00a20acc18f81b6831f01b40238043048a2d5c4b58319057209d402882f3051e0ca40fd417f82fe17f40c782cb057a0a1400b81a0831f05fc36e819d0db6063c891419d8bfa15b20bfc1c903a205fc0ce418f802e404a0bfc6d90381035606a818f02fd075600d8f7a83a7006c0128f7e83a31b6c36e801b202507260e2835681ab17dc493818f01a9071636d81c38dba499a0e0c01b1ffd068680086d91ffd067600d90008337443488590dd02f63dd20c7c2b9031d065e2fb857e831f0acc06e40bb808a11a412880bb039905ee1ea826881e7063c4b780f282630e7409840bb80ba025a04cc0bb029a026207cc20f095d026607c80330cf6042404c817b232d026633d810901f200cc8d080bb0b86066c81d88590842469404c801d2175026633d8b710ada099c65882e50132175c0c18515032d066e07c80330cf604247ce819b002e42ea0cdc0f9006619ec0848f9d01764cec36384e7234a15b415e8267055e175c8d481970a2a251c8d1833123560194203855e80cb0b6c0f18065050607220cbc1c5095d05ee33d80f9006604241ba40bb8cf6042407c80330175043667586e7051d03e60bd80f9021a045c8cc410d82f619ec08685fd0ada42fc00b8fa082f70dec180867b02f604320bec6db2086036e00a8fa6810f17f41f280871846312c0d0859501b62bda0bdc5fd0ada1b6c10f417186062dc20a3c5fd057a0de49b892be821b0424040c337234d013e021863f08ca013c3f6830d01020f1c0f8839f0bd5042601481090ab6047401481090ab6051c0e34109821204320a3c2bd0235) (ReplayFast.packedGroup 6 0x7487d81d1015100ee2fd856d0066021c015d0fd0db243ea008c00500660184931800500e2018400e8075002202dc015803321f60abc133925905263fa40f9803a80e30184008802b000a00cc00e808300e211349314083806605c487d4071800a02dc1fa803310b20154685882524f643ec15e868b021e06e2030c01101060012008c011000a00ac2e18859267600cc030801d00e243e4907856d06662dc4658868b0ace175c26e84e324ba038c09b86770e6e0224257407180c201c415e8cb10d1603b426e80ca817f02fc25740cb8446041a038c03321b2159c07990f680c34cec3638033038e0c1431e808502ce1aa414387d724f206d428a92a7067207f430a821324b900460158005006601c400e80110196018403a80b724c60fd4226823309ee2d1402a40618066059487d4011803a01c401583f5000a01840668b4510b20042066c0330151004615782bd19621a2c07684dd0022041a065c033245902de019926681231b64932406180660182041c6d9006600547f54071800a00cc2e18859003a01c4915809121f101c6015844d000a00cc2e18859003a01c404180b708b60abc0999226816f005405b829105ca03bc0c140b780660af47b8408380664364048920280e300cc0e382bd094a4392015c0050066032c00e802b006b01c4924402b810600cc015848b0ada02a2015c0b70056019c01a402b816e00aa065c0050b86216400e8033084243cc15e826716e232c427181c705260b9426e92070726491428e8205092902160e3821702ce0c1431e81b50109020e041803300ce43ea041c033014243ea01ac03321f243f40b5885921560bbc1648083006902de01980a101531b6487e4091857a0ccc658868b01da02440b7407580664842038c6d92495018636c922e806b08cc3af8ab915ca096498b402b8066076a002c02b00ea00d4030907d000a408c15e80710152049484340a9a112111c0cd82bd16e2071c14682e520be0a4c1c9908502ae1472038c061006a001481182bd016e41d2002c03500c242240cd803500c2061438d803500ea018483e802b0bfa001482f82d500e24212042c18d03f90186010803500c2007488881230ad9018601a8061019a17f401a8061003a0b2c15e852880c300d403a802b003a021403090f5057a15b40e385fb0bee482492880f301510186042871b0bfa00142b690dd05aa01848864085a482067487f4035806a066408080cb010a00d401586db020a17ec2b69026820b04148339027212a0af45b88267088e0b94149851d072608140c99092820b071c15e90268203009404240cb806a01d408540b383d2409204cd073033a4082042c0350332021401a80750056042c36d907905aa155c8494085806a066401a86db20f2419c002c5fd038e0c14043863d000900d601086db006a070c36d8035003a17f404c4035805601d436d80cb006a007405985fb0ada43ec16a80848167007405990fb24c62dc45b782e500d6148c0c140b3803a17f416a856d010b155c88d40358db600d4080801d016602140bf41018bf6021c2b6801d21c1032e36d8075003a49242fe856d220d02662b6817e806b1b6c01a801d2422051c87040358db6007408685fd006a0264082817e806b00ac2fe8075071a00d4065817f057a05c41bc81010261043600a8fe8800b04340024105857a05c40eb83790df20704098410182021582065c3872662071c1828811063901d608280750196039483a85fb004a0512065c02100ea041407285fb0ada061a03ac10500ea422408280750336041403a817720460ccc15e80cb20be18ec5b8828d05ca0a4c1c990850a3a08142a3417780ea04140bb8185804a41d20bbc5fd020a01d40c441458ada408a065c0c3028901d60108074814318fc2b880ca80eb0074082807524a6041405081e5028e4442050d11103ba486a03ac105003a05dc03a80cd020a079436c8147222501d631d807524a206f48874075814243d415e8b7104ce0b94149851d0726081403a924e814317f42b6863b014208cc38d806107ee44341328f7482ef041400e8177030a04140bb8510830b1b6492a81dd222505de31d80c3241206f486e41238bfa494a03ec2bd024601f408940cb857a02ac13381bf01960b6c0db4105837604140c2846c820b05dc08281c4819705c415e804b0d3e06fc06581b6820b05dc00e85fd020a0b2a0eec2bd06f217f40b882910ac20b1c17841db8db2484a0bbc01d03b61b6c0bb863b21f60ccc5b8826705ca0a4c4ac8393040a151c92f41778bfa15b40bb41db803a030c36d90e1033a48420dec333014100ae0de802b0042006c7ae41d9860a0dac0f541c185e2090c14441bf857a0bc416e8560837b00ac0ddc6db004206be00d8f6083171b6c36e9012805700ac23a802b0315066e36c908a83331b6c36e9098831706142fe81898ada408c00b8f5c830b17f42b684d9002e0baa092c5fb0595021615e83168057021401585fb0ada0612042c08500560722066c6d924a9021609280cd005602141aa86db002a3f72066c02b019a051c0c240cd805603340c2c01d050905fe36e9122819b17f41bc8171057a08e42b080cd0375041615e8104824b00ac092835500560494131410f85e20a42015c02b0bf60744087856d0309043e2fd810e810f4cec31a8247060a186c1a982168057)))) (q (q (ReplayFast.packedGroup 6 0x4e636c80f6820f1b6410080f681b710647db40cf829a027e07b86d9019d012e083804b00c218fc06d800b02ba0884055822f02960bec25e84ad0a0a1bc42e3829d013d036e083804b0066054a025c04b0272041c06d413f897a1bcc28284ac820f041c02341398272128c083803a8273012c10080e081ef04e400d8fbc805f02fc017408781ee1afa039c08700e504f608e81ea81730ed405c401d803e007203ac5e700e9003e99084ab001e00ec1c58435002104e68ee80b7806602dc8f741378dba1b6c2ad9200826700cc14f40e98a92016408440c181d2474a045c1370072034c09990cb0116476c8de8201018104de27381308267005c7d740c18db24772045c4a5238a159c8eb80c123b61b640a185e70116477425e83810c5e02a43a9813701c619da098d1dd025f1b648ed412580aa00cc8cb41238db647fa05fc4a5017d00be2f4862f168200bc3098074823b4ec4317830712321d4c39f834d07f224649d882d301c608b2047c033011d046e01281d4817302e40128c28822f196427641118162034a077c23f0abd02b610280ef082a0bb4056409da3da156c04e406f87be34c4037410f81ce46fa086c051013f084404f410b8a76057c9c940d381a6477c01991d100363ec2077c0ef23bd03de07b91d1089a476207bc44f08924782077c41923d103b61ed8207080a209206cd31b034a0ae406c40bf81a231da005c00b01ee413a026c0f50162002e82a800b0db2415a005c03301da002c008804c80cf1bbc14981630459002e01980ed001601360778f52801700cc033800b10b20132033c067027a407a026d33b1a5e073c14c833304ce0a9415e8669009a02fa07ac549002103b62a48059006103ae07591bc817f03b407a8e9905ba02fa077c01b01dd041e0ca8173053210c2002c181000a139c01d4105871604d2027c571009d027e34c809f0ba9014e2a48052808f011c00840978082025a080c6db23f503e62eb85d10b5903de36d905481e71b6c7dd40ef802a412a06dd1ed04020272068c0d1004e15242fc80ef01b6469a077c5f901a21b6c0138549235e01640e140eb8a92468402c921281a303ac06885fb0db6033a075c0d10bf217ec074c6db23b5039e36d91c081c31b7405b40d38db6478a068c5fb0bf20f148e940cf80363eea047d09d0db6427a00ec021003a432a045c00323b901ce82a80151f75018649f8061086e023c6048569011601ca05bc6db240102ce08a80b501fe086420040b1816202cc02c80b68167033c0588059006602ca058c0b1019e152401983ae8013002409c80d302820c2a040c0d10101036e02c835681a301640e440818a920202067c027019e016400cc0190119033e013854906e9033680786d92019032e065801f0332422a065c01f0db21b7484440c586420a4407a8b4b02c20c2a058c6db0a9200647d3402d871618dc0168469039a02c4197823b0a6e14b407e8351097a12b407382ce8183131c154840901a203a406040c3818a3fd2060c2e30de502c62f080b0817f0b840cf40b9804e4a2a05bc019031502ce00c81a0816318dc70b40a985760bfc14840a1a1ce005c7e9409992e603e2046cfeb0db23fa2044cc93192e132a043c01f0849021607084ec8047009c01185ae809f00cc027407f8066030203bc759016101d631785aa80e300cc3804067804a023202dc10900b5018631880ea80af04248d6405580764662002c181000900ee02b801080630044018817d207e00cc08d903a806300c401d80112332045c01d80310a3100ee008801f060100c600880330042007c8cb401180220014018903f006640ec08485fb0ada0472008c011000a00c4010801d007600cc2b685fb00b500ee85f8033217500c62518011800a04fc0028011002a3e82008c0050db6036a002c005002200c42e1803b035e1b6400d8f628077001400880310b8602a2018c08500220014065803b00c2015403888590066044415682af057a32c434582910642134403a81b90fa61f5c40e92a70412022403386d900624252033d0970b624242030c0610076032c0088067000901c62fd856d0559019e0f280670559018600280110076032c42c8061055a0af4658868b01da137407b810680c30ab405081508077032c0428011000a0e2c01d85fb0842021c2b6901d203640842b380b28077001400880850196216401d80b700ee01fc038856700c203bc09e4061a04a0abc199826716e232c4030855302964aba038c071204101fe038901c80ef4cec019901f20d602642b682bd0666099c658868b01da01842b385d709c6137483b807f026e02e407180cf00ed00ee00280110196021442c80c3019a03cc01d80bf203603be65880610952000a01dc0ef0202071c01d82bd24f20ce481240bf8c5e4cec36380be8203406c157816c819b4084066905c81e740740669058818714fc0618061203503be019905b203e033615e81c6819700940028033011902fe0e3830502ce0a1c0da833c816f108400240a98066022683c86d920f502162528004810707bc11481b880eb0d0c178830a80e30abc1998b7119620184254812e80c315b42eb80bf19610046010801080774cec36380848023007400280110bf615b4019803b21b20184872807121e6159c12d90f680e317ec2b6803321f610840544061800a00442fd856d0066) (q (ReplayFast.packedGroup 6 0x97c3f387e50876110c043942d10ba10542dd80f709121a1a004c0050066006401e80f5000a00cc00c920f2416480c000920d071600e47e083d7001246f468a92112342072c36c8c6d2426216c2af80ef0b864cec93c80a503720fb2004c01900660b9a002c00f01ea12940078009000a007c08483d900020af4133829105260b941c9801b1fb1003e00c800f004600240028001016212948e491cb02f63eb2011c4a5000a006c7ed4009800a129400c801b1f7d00160048019000a006c7e3400f8a9200a2002c0b10012008c00480050a920424003800f084200940d5400f8ace006c7f740098036009c0048421068e006c004803f084200ac2a480110a6e003c0958445045e03f40d4400f8842006c007402b82f21114007c02507c2074a004c0050012006400784190a9a006c7e5400f8032006c7e14009800a152405881090ace006c0698007004a3dca003c2bd0b2500162a4800702120014013800108420c52002c00500360004066400780020064003801b1f91001e0848001001200ac003801b2005001e003800e8057000400d8ff0801f000400d900a800f0f4400382bd05220b9400787d70fd6020a007c81f25d20fcc61240098162000406991f923e2153400d80da800f000400d80251ef1000600080370032002402c80d9009200d402f807d0572038a000c02b009e002402c80d9006e03d4025838b0072001c252800f0066010c023853300fa12cc15c8031000208a411f851305ca07bc3f592e901420e5c061404f8012016406c8037003203d4025838b0072001c12d800f00560fd40218035008e01f415c803101c6000404a8229047e013c02e85130eae0b940f786750fce1adca1692a30235010e004805901b203d4025825b008601940334059805602c401b809e808f00dc02381a2806b0d9c1b7830b1271003e01a8037003201a406c800f00960164037803700320852037c0250055016600c80591f99012e00881210095016600d802a806b009c015c0b10055002601b801926420aa425584c706820022015c037006600ac02c8049006901660158059006e00cc1c5806f002210d403e82b30572038c01a805f8bce096c318843700f601b402f86728097012c008406f81b20162015c05901b20fd402c825b002200ac03281210086019e17a806700e208fc037804e80e300e401980930136029c0ad807080870484032803904b600cc14789390216144c07180a5032e08fc954847304ba010a015c059002200dc1c58435009600cc0468017005501f6008803700320a341908291053a013c1858175036d012e01b80190066099c15e804b018a04ac0a182a3052209b408b406f8566044a033c1b1023e01fa021c0330086123c25686e90ce9019617e933880b300cc0988037894a00da000c0010135010e2db82c4806f1524021805900ca00dc01980632389010e01b8065008500de01b80670066009c1ba4067806e01940198311232d00de03280590006100c25e80370b6e01bc03380d280df000c25e87530716243c29f847701f20522033c3f5003a000c25987530716243c01985ff02921b3c0a74065a676004406b859b0abe029403380650365019e08e933b0022157c11f866900720fb2027c23f049a014200ec5490039012e0d884e3099d007600e84a500fa012c02780b100c7006c7d6404f806602c48e2404b803a01f40a180330716128c025811100c602c409291db0ace475c09a86fd0272179c0a180a90ea6038c0274063803200cc01e404b804e012c00c801d00fa018600d8faa8097007403e8143071602c4069804b026a1bf4030802307a2027c2f380a900061d4c259806680c301f4188404f845a1bba025c01b0622010605885671f6d008e00d8fb4803b007405885c30a92008c07b8041004a0552020c0b1025d008e2fd801104a20c643e08703003a010412d82b901ba09ec14080970126117c0388119018d007e1c58d14803b1524019801f00220074011800a808702c48ca401f803e02c405c8042808f00cc1b98070806306c40b4401f8716007c1c181050bc200cc381819704a20ae429985c70a26130405783dd0dde00e41f6809b014e11c4285401f8072007c01880b1008700cc251808b024900f60c780ea806302e400fc5fb0f82094413a835e8033004c0138013003e01640198018803f1524019805b0a9200c407f82fb0c72010c125832306b202d42ad801f07ea00cc08a80b3127e1bdc01e8099028604a429985d10bc20ea425e808500de12c40d1813a807b0e2c21a401f807a00cc00f82250025007e009804700c6007c026404780c2011c025801300a600cc065404b8026014c0274047807a011c00980530391011e023804a811303ec930404b802600f4029804b003e41ea025c6dd007a012c02690748097007c00940478c7e057400981a7017a0884055822f008e11ac1bb8089009617fc54a84bd053a0d2a025c7170c51011e17982fb021900f60138013808e004c000803d008e065414c817300a2090c17d8159032207ea023c047007b027401e8021026e002a01ec09d0a9200f402580d3020e01ac0968133028a033c27c808e819f027402580cf0dba03dc0ec8100828b027436e92f501ed041e04e836b01c10276067809d019e002c00a8fb2819f033c019803da3b600f4083412f806604ba0a0c0210015) (ReplayFast.packedGroup 5 0xa4c1dd8fb28007000c003401b801e0402001c181001e040400083f5023a01ac2918517027a179c3a9800305fe04a425992b3082a0bb413f8074801f006c00780068037006c36d894700e5006e000801b003a007c10391ed0db203dc05f80df23d6034c4a380f10016093c8f3401b928e0502007c0010026043c0c082070036003c01180d300d6105c95380208047006c36e80f70c86004400b400f8036003c36e8b9301ed003e00d82070dba03dc48c83c30526034c0768419279225fc1dc800f003900460c080108037000400d80d3004603947d991eb067e479c8f686d9052a02da011c01d00020ec200dc001040e106401092e90036007433c8fb28037000495383db0886008c06885f5003647aa011c41925d20e541e783c880431f5c3f58b7e803f0004009810e8033004c073401181ca0064008401ba3ce0cfc7d940198c760cec00b40118002037c01d80530026043c00080070032004400083d7003609a408091e88037000409191ea802f007400d8016803b000404080010a9200ec0604017802e02c400280f280333eec36d8017800202c40028fb2802347d436d91e6801f12d4047400980020f12003c001053d00160008549007500060588005000e002c0108033000a476c00280010db203dc210801c800f001c00e8000800f000401c8103005900160008023009a02ec00e4001800a0024148828d000217dc2744001800e003c0748011002e001c00780e901a6002414682a7094a042400085932396006c020400f801e001c004828d054e042400080f70022164c093401781620062004c00f0012005c00cc01908420d1a00cc01b000d005e25280070012003c0318009001e034c00080070a920424008856700363eda008c00700320182007c027000f003c002855d000d003e003800985720acc00285490022065c02882af000200642f0806d01aa171c03b855f006204fc32085eb008a0ac404a80a700ba08bc2064007803200cc01e80b10066001c069800123ae12942a491c50ace016a003c033084202c40984005894a00240028033000e003c9318091000200cc92e84210a92491c2b38056801f001c019800f000a00041c5802524ae007c2e18549002246ac21a8fe5002e43dc201855f01de099c334829301460c4a012c00f01ea001c0198009000a0e2c68a805b0ace0094273808d067e496436c925a804b490c19f8fde800f00cc0078009000a00041c592290046013468a8fd100b6001c00b90e4804701e407a401f800200cc044400f801202c4002803323aa00cc058800f011615248cb400f816201342a4803323b208cc00091d70d72128c0928487040e))) (q (ReplayFast.packedGroup 2 0x2600d800680070064003800301c1001e000800701a600247d9800f23d225ec00a800a800f00048f68001000e471c00791e9087a2d64006802f0271001e0008013237e0e3400180f70002153a001c003000e0026004801c800f000c003800107ea003c8f480c923ce18bc241875303ea06b428e828d015a) (q (ReplayFast.packedGroup 1 0x15401d83008007005c00180070012302421b8631070e179c19d85dd04f20382004c6dd002203da001c00701a6000c004800716b210f4006802f01c1) (ReplayFast.packedGroup 0 0xb1000a000c2a480b10002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42627 : (runProg 6 (evenMask 217) (s42627,get4 s42627 0) p42627).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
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
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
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
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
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
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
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
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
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
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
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
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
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
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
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
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5906 := (m.poolC false [20] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 10] [15] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 10] [63] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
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
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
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
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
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
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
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
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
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
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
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
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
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
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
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
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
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
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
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
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h57 h68 h70 h73 h89 h122 h123
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u6 := (R u70 Z247 70)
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
  have good : Claims4 f s42627 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3595,(R Z6868 u68 68),(R u65 Z20 65)⟩,⟨(R Z1093 u81 81),Z5064,(R Z7632 u123 123),(R Z1093 u81 81)⟩,⟨Z1899,Z5541,Z1899,Z1899⟩,⟨Z2628,Z6232,Z2628,Z2628⟩⟩,⟨⟨Z310,Z3858,Z7151,Z310⟩,⟨(R u96 Z1244 96),Z5185,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2038 48),Z5712,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2797,Z6380,Z2797,Z2797⟩⟩,⟨⟨Z594,Z4760,Z7371,Z594⟩,⟨Z1508,Z5291,Z1508,Z1508⟩,⟨(R u112 Z2269 112),Z5808,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3006,Z6586,Z3006,Z3006⟩⟩,⟨⟨Z883,Z4903,(R Z7472 u123 123),Z883⟩,⟨(R u96 Z1657 96),Z5411,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2406 48),(R Z5967 u68 68),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6779 u68 68),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3658,Z7060,(R u3 (R u1 Z101 1) 3)⟩,⟨Z1139,Z5097,(R Z7687 u123 123),Z1139⟩,⟨(R Z1946 u6 6),Z5572,(R Z1946 u6 6),(R Z1946 u6 6)⟩,⟨Z2675,Z6270,Z2675,Z2675⟩⟩,⟨⟨Z378,Z3880,(R Z7236 u123 123),Z378⟩,⟨(R u89 Z1339 89),Z5219,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨(R u112 Z2076 112),Z5739,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2829,Z6424,Z2829,Z2829⟩⟩,⟨⟨Z664,Z4783,Z7394,Z664⟩,⟨(R u96 Z1546 96),Z5313,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2312,Z5829,Z2312,Z2312⟩,⟨Z3109,Z6632,Z3109,Z3109⟩⟩,⟨⟨(R Z932 u81 81),Z4935,Z7503,(R Z932 u81 81)⟩,⟨Z1753,Z5459,Z1753,Z1753⟩,⟨(R u48 Z2457 48),(R Z6008 u68 68),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3341,(R Z6799 u68 68),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3739,Z7089,(R u65 Z231 65)⟩,⟨Z1181,Z5128,Z7769,Z1181⟩,⟨Z1971,Z5621,Z1971,Z1971⟩,⟨Z2731,Z6310,Z2731,Z2731⟩⟩,⟨⟨Z501,Z4220,Z7314,Z501⟩,⟨(R Z1411 u123 123),Z5243,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨(R u122 Z2168 122),Z5759,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨Z2853,Z6466,Z2853,Z2853⟩⟩,⟨⟨(R u70 Z714 70),Z4827,Z7415,(R u70 Z714 70)⟩,⟨(R u96 Z1599 96),Z5359,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2339,Z5855,Z2339,Z2339⟩,⟨(R Z3154 u121 121),(R Z6694 u123 123),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z992,Z4996,(R Z7576 u123 123),Z992⟩,⟨Z1799,Z5484,Z1799,Z1799⟩,⟨(R u112 Z2479 112),Z6118,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3452,(R Z6820 u68 68),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u70 Z288 70),Z3813,Z7112,(R u70 Z288 70)⟩,⟨(R u32 Z1203 32),Z5154,Z7790,(R u32 Z1203 32)⟩,⟨Z2014,Z5686,Z2014,Z2014⟩,⟨Z2774,(R Z6343 u123 123),Z2774,Z2774⟩⟩,⟨⟨Z522,Z4724,(R Z7341 u123 123),Z522⟩,⟨(R u96 Z1456 96),Z5265,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2226,Z5782,Z2226,Z2226⟩,⟨(R u122 Z2985 122),Z6544,(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z767,Z4867,Z7447,Z767⟩,⟨(R u32 Z1638 32),Z5381,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2363 48),Z5871,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3223,(R (R Z6746 u68 68) u123 123),Z3223,Z3223⟩⟩,⟨⟨(R Z1040 u68 68),Z5042,Z7608,(R Z1040 u68 68)⟩,⟨Z1845,Z5507,Z1845,Z1845⟩,⟨(R u122 (R u113 Z2550 113) 122),Z6156,(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩,⟨Z3505,(R Z6849 u68 68),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3616,(R Z6873 u68 68),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1104,Z5068,Z7653,Z1104⟩,⟨Z1912,Z5550,Z1912,Z1912⟩,⟨Z2648,Z6242,Z2648,Z2648⟩⟩,⟨⟨Z335,Z3862,(R Z7156 u123 123),Z335⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5192,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u48 Z2047 48),Z5716,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6396 u123 123),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z618,Z4764,Z7376,Z618⟩,⟨Z1512,Z5299,Z1512,Z1512⟩,⟨(R u112 Z2279 112),Z5812,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3018,Z6598,Z3018,Z3018⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4911,Z7478,(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5415,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2410 48),(R Z5978 u68 68),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z6784 u68 68),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u3 Z113 3),Z3665,Z7067,(R u3 Z113 3)⟩,⟨Z1148,Z5104,Z7736,Z1148⟩,⟨Z1953,Z5576,Z1953,Z1953⟩,⟨Z2679,Z6278,Z2679,Z2679⟩⟩,⟨⟨Z389,Z3884,Z7297,Z389⟩,⟨(R u122 (R u89 Z1343 89) 122),Z5224,(R u122 (R u89 Z1343 89) 122),(R u122 (R u89 Z1343 89) 122)⟩,⟨Z2110,Z5743,Z2110,Z2110⟩,⟨Z2833,Z6434,Z2833,Z2833⟩⟩,⟨⟨(R Z669 u73 73),Z4802,Z7401,(R Z669 u73 73)⟩,⟨(R u96 Z1556 96),Z5324,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2318,Z5833,Z2318,Z2318⟩,⟨(R u57 Z3117 57),Z6652,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z941,Z4946,Z7533,Z941⟩,⟨Z1758,Z5470,Z1758,Z1758⟩,⟨(R u48 Z2465 48),(R (R Z6022 u68 68) u123 123),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3395,(R Z6805 u68 68),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3759,Z7097,(R u65 Z238 65)⟩,⟨Z1188,Z5138,(R Z7774 u123 123),Z1188⟩,⟨Z1990,Z5658,Z1990,Z1990⟩,⟨Z2750,Z6318,Z2750,Z2750⟩⟩,⟨⟨Z505,Z4512,Z7322,Z505⟩,⟨(R u32 Z1425 32),Z5253,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u122 Z2176 122),Z5765,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨Z2867,Z6474,Z2867,Z2867⟩⟩,⟨⟨Z736,Z4849,Z7419,Z736⟩,⟨(R u96 Z1603 96),Z5368,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2343,Z5859,Z2343,Z2343⟩,⟨(R Z3179 u58 58),(R Z6710 u123 123),(R Z3179 u58 58),(R Z3179 u58 58)⟩⟩,⟨⟨Z1004,Z5001,Z7591,Z1004⟩,⟨(R Z1814 u67 67),Z5492,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u112 Z2483 112),Z6130,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3460,(R Z6824 u68 68),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u70 Z292 70),Z3820,Z7117,(R u70 Z292 70)⟩,⟨(R u32 Z1215 32),Z5161,Z7797,(R u32 Z1215 32)⟩,⟨Z2019,Z5694,Z2019,Z2019⟩,⟨Z2778,Z6350,Z2778,Z2778⟩⟩,⟨⟨Z548,Z4740,Z7355,Z548⟩,⟨Z1475,Z5270,Z1475,Z1475⟩,⟨Z2237,Z5786,Z2237,Z2237⟩,⟨(R u122 Z2991 122),Z6554,(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z773,Z4875,Z7452,Z773⟩,⟨(R u96 Z1645 96),Z5389,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2377 112),Z5883,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3235,(R Z6765 u68 68),Z3235,Z3235⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5050,Z7613,(R (R Z1064 u17 17) u53 53)⟩,⟨Z1852,Z5525,Z1852,Z1852⟩,⟨(R u113 Z2554 113),Z6168,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3521,(R (R Z6854 u68 68) u123 123),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3620,(R (R Z6879 u68 68) u123 123),(R u65 Z70 65)⟩,⟨(R u70 Z1124 70),Z5072,(R Z7658 u123 123),(R u70 Z1124 70)⟩,⟨Z1922,Z5558,Z1922,Z1922⟩,⟨Z2659,Z6254,Z2659,Z2659⟩⟩,⟨⟨Z346,Z3868,Z7162,Z346⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5202,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2061 112),Z5724,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2818,Z6404,Z2818,Z2818⟩⟩,⟨⟨Z634,Z4768,(R Z7381 u123 123),Z634⟩,⟨(R u32 Z1522 32),Z5304,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2286 112),Z5816,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3077,Z6608,Z3077,Z3077⟩⟩,⟨⟨Z921,Z4921,Z7485,Z921⟩,⟨(R (R Z1733 u33 33) u50 50),Z5422,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2430 112),(R Z5990 u68 68),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3326,(R Z6788 u68 68),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z158,Z3675,Z7073,Z158⟩,⟨Z1161,Z5110,Z7741,Z1161⟩,⟨(R u70 Z1957 70),Z5581,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R u113 Z2713 113),Z6290,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z472,Z4012,Z7302,Z472⟩,⟨(R Z1381 u25 25),Z5230,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R (R Z2135 u73 73) u121 121),Z5747,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z2837,Z6446,Z2837,Z2837⟩⟩,⟨⟨Z678,Z4811,Z7405,Z678⟩,⟨(R u32 Z1573 32),Z5334,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2328,Z5837,Z2328,Z2328⟩,⟨Z3133,(R Z6666 u123 123),Z3133,Z3133⟩⟩,⟨⟨Z969,Z4965,Z7538,Z969⟩,⟨Z1762,Z5475,Z1762,Z1762⟩,⟨(R u48 Z2471 48),Z6102,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3432,(R Z6810 u68 68),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3763,Z7102,(R u70 Z277 70)⟩,⟨Z1193,Z5143,Z7778,Z1193⟩,⟨Z1997,Z5669,Z1997,Z1997⟩,⟨(R (R Z2757 u50 50) u53 53),Z6326,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R Z509 u73 73),Z4576,Z7327,(R Z509 u73 73)⟩,⟨(R u32 Z1432 32),Z5257,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2189,Z5774,Z2189,Z2189⟩,⟨Z2879,(R Z6486 u123 123),Z2879,Z2879⟩⟩,⟨⟨Z740,Z4857,Z7425,Z740⟩,⟨(R u96 Z1607 96),Z5373,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2347,Z5863,Z2347,Z2347⟩,⟨(R Z3184 u58 58),(R Z6734 u68 68),(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨Z1017,Z5015,Z7597,Z1017⟩,⟨Z1821,Z5497,Z1821,Z1821⟩,⟨(R u113 Z2506 113),Z6138,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3488,(R Z6839 u68 68),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u70 Z296 70),Z3827,Z7136,(R u70 Z296 70)⟩,⟨(R u32 Z1221 32),Z5167,Z7823,(R u32 Z1221 32)⟩,⟨Z2023,Z5701,Z2023,Z2023⟩,⟨Z2782,Z6362,Z2782,Z2782⟩⟩,⟨⟨(R Z561 u73 73),Z4746,Z7361,(R Z561 u73 73)⟩,⟨(R Z1489 u25 25),Z5275,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u48 Z2247 48),Z5794,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u122 (R Z2995 u121 121) 122),Z6568,(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4882,Z7456,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1649 96),Z5396,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2387 112),Z5922,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R Z3258 u123 123),(R Z6770 u68 68),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨Z1070,Z5056,Z7618,Z1070⟩,⟨(R Z1869 u68 68),Z5531,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u113 Z2558 113),Z6196,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3531,(R Z6858 u68 68),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z3639,Z7055,(R u3 (R u1 Z91 1) 3)⟩,⟨(R u70 Z1129 70),Z5083,Z7669,(R u70 Z1129 70)⟩,⟨Z1930,Z5563,Z1930,Z1930⟩,⟨Z2671,Z6262,Z2671,Z2671⟩⟩,⟨⟨(R Z351 u67 67),Z3876,(R Z7172 u123 123),(R Z351 u67 67)⟩,⟨(R u89 Z1335 89),Z5211,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u112 Z2070 112),Z5730,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2822,Z6416,Z2822,Z2822⟩⟩,⟨⟨Z648,Z4778,Z7387,Z648⟩,⟨(R u32 Z1532 32),Z5308,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2302,Z5825,Z2302,Z2302⟩,⟨(R Z3103 u123 123),(R Z6624 u123 123),(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨Z925,Z4929,Z7494,Z925⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5430,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2434 112),(R Z5998 u68 68),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3335,(R Z6793 u68 68),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3708,Z7082,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1175,Z5117,Z7753,Z1175⟩,⟨Z1962,Z5585,Z1962,Z1962⟩,⟨(R u113 Z2720 113),Z6298,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z497,Z4172,Z7310,Z497⟩,⟨(R u89 Z1397 89),Z5234,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R Z2162 u58 58),Z5752,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z2841,Z6458,Z2841,Z2841⟩⟩,⟨⟨(R u70 Z702 70),Z4820,Z7410,(R u70 Z702 70)⟩,⟨(R u32 Z1578 32),Z5339,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2333,Z5849,Z2333,Z2333⟩,⟨Z3147,Z6676,Z3147,Z3147⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z4973,(R Z7562 u123 123),(R (R Z985 u67 67) u81 81)⟩,⟨(R u3 Z1772 3),Z5479,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R u112 Z2475 112),Z6110,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3437,(R Z6814 u68 68),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u70 Z284 70),Z3799,Z7108,(R u70 Z284 70)⟩,⟨Z1198,Z5147,(R Z7785 u123 123),Z1198⟩,⟨Z2007,Z5678,Z2007,Z2007⟩,⟨Z2768,Z6334,Z2768,Z2768⟩⟩,⟨⟨Z518,Z4632,Z7334,Z518⟩,⟨(R u96 Z1446 96),Z5261,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2209,Z5778,Z2209,Z2209⟩,⟨(R u57 (R u49 Z2904 49) 57),Z6534,(R u57 (R u49 Z2904 49) 57),(R u57 (R u49 Z2904 49) 57)⟩⟩,⟨⟨Z749,Z4862,Z7430,Z749⟩,⟨(R u32 Z1629 32),Z5377,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2352 48),Z5867,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u122 Z3203 122),(R Z6739 u68 68),(R u122 Z3203 122),(R u122 Z3203 122)⟩⟩,⟨⟨(R Z1036 u68 68),Z5027,Z7601,(R Z1036 u68 68)⟩,⟨Z1837,Z5503,Z1837,Z1837⟩,⟨(R u113 Z2513 113),Z6146,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3496,(R Z6843 u68 68),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z300,Z3831,(R Z7143 u123 123),Z300⟩,⟨(R u96 Z1236 96),Z5181,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2027,Z5706,Z2027,Z2027⟩,⟨Z2786,Z6370,Z2786,Z2786⟩⟩,⟨⟨Z574,Z4755,Z7366,Z574⟩,⟨Z1502,Z5286,Z1502,Z1502⟩,⟨(R u48 Z2255 48),Z5803,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u57 Z3000 57),Z6576,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4897,(R Z7466 u123 123),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1653 96),Z5406,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2402 48),(R Z5958 u68 68),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3264,(R Z6774 u68 68),Z3264,Z3264⟩⟩,⟨⟨Z1083,Z5060,Z7623,Z1083⟩,⟨(R (R Z1892 u33 33) u53 53),Z5537,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u113 Z2613 113),Z6210,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3566,(R Z6863 u68 68),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3596,(R Z6869 u68 68),(R u65 Z23 65)⟩,⟨(R Z1094 u81 81),Z5065,Z7643,(R Z1094 u81 81)⟩,⟨Z1900,Z5543,Z1900,Z1900⟩,⟨Z2645,Z6234,Z2645,Z2645⟩⟩,⟨⟨(R u3 Z318 3),Z3859,Z7152,(R u3 Z318 3)⟩,⟨(R u96 Z1245 96),Z5186,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2039 48),Z5713,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2807,Z6384,Z2807,Z2807⟩⟩,⟨⟨Z614,Z4761,Z7372,Z614⟩,⟨(R u89 Z1509 89),Z5292,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u112 Z2273 112),Z5809,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3009,Z6588,Z3009,Z3009⟩⟩,⟨⟨Z894,Z4904,Z7473,Z894⟩,⟨(R u96 Z1658 96),Z5412,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2407 48),(R Z5970 u68 68),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z6780 u68 68),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z3660,Z7061,(R u3 (R u1 Z102 1) 3)⟩,⟨(R u70 Z1140 70),Z5100,Z7733,(R u70 Z1140 70)⟩,⟨(R Z1948 u6 6),Z5573,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨Z2676,Z6272,Z2676,Z2676⟩⟩,⟨⟨(R Z379 u6 6),Z3881,Z7293,(R Z379 u6 6)⟩,⟨(R u122 (R u89 Z1340 89) 122),Z5221,(R u122 (R u89 Z1340 89) 122),(R u122 (R u89 Z1340 89) 122)⟩,⟨Z2083,Z5740,Z2083,Z2083⟩,⟨Z2830,Z6426,Z2830,Z2830⟩⟩,⟨⟨(R Z665 u73 73),Z4789,(R Z7397 u123 123),(R Z665 u73 73)⟩,⟨(R u96 Z1547 96),Z5318,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2313,Z5830,Z2313,Z2313⟩,⟨(R u57 Z3111 57),Z6636,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R Z933 u81 81),Z4936,Z7522,(R Z933 u81 81)⟩,⟨Z1755,Z5460,Z1755,Z1755⟩,⟨(R u48 Z2458 48),(R Z6012 u68 68),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3392,(R Z6800 u68 68),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3741,(R Z7093 u123 123),(R u65 Z232 65)⟩,⟨Z1185,Z5132,Z7770,Z1185⟩,⟨Z1977,Z5648,Z1977,Z1977⟩,⟨Z2734,Z6312,Z2734,Z2734⟩⟩,⟨⟨Z502,Z4224,(R Z7318 u123 123),Z502⟩,⟨(R u32 Z1419 32),Z5248,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u122 Z2170 122),Z5760,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨Z2864,Z6468,Z2864,Z2864⟩⟩,⟨⟨Z720,Z4828,Z7416,Z720⟩,⟨(R u96 Z1600 96),Z5360,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2340,Z5856,Z2340,Z2340⟩,⟨(R Z3156 u121 121),(R Z6696 u123 123),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z993,Z4998,Z7577,Z993⟩,⟨Z1808,Z5486,Z1808,Z1808⟩,⟨(R u112 Z2480 112),Z6120,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3454,(R Z6821 u68 68),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u70 Z289 70),Z3816,Z7113,(R u70 Z289 70)⟩,⟨(R u32 Z1206 32),Z5158,(R Z7792 u123 123),(R u32 Z1206 32)⟩,⟨Z2015,Z5687,Z2015,Z2015⟩,⟨Z2775,(R Z6344 u123 123),Z2775,Z2775⟩⟩,⟨⟨(R u3 Z529 3),Z4732,Z7342,(R u3 Z529 3)⟩,⟨(R u96 Z1458 96),Z5266,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2228,Z5783,Z2228,Z2228⟩,⟨(R u122 Z2988 122),Z6546,(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z768,Z4871,Z7448,Z768⟩,⟨(R u32 Z1642 32),Z5386,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2364 48),Z5872,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3228,(R Z6747 u68 68),Z3228,Z3228⟩⟩,⟨⟨(R Z1041 u68 68),Z5043,(R Z7610 u123 123),(R Z1041 u68 68)⟩,⟨Z1846,Z5508,Z1846,Z1846⟩,⟨(R u113 Z2551 113),(R Z6162 u123 123),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3510,(R Z6850 u68 68),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3617,(R Z6874 u68 68),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1119 u6 6),Z5069,Z7654,(R Z1119 u6 6)⟩,⟨Z1918,Z5551,Z1918,Z1918⟩,⟨(R (R Z2649 u50 50) u51 51),Z6244,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z336,Z3863,Z7157,Z336⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5196,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R u48 Z2048 48),Z5720,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2811 u53 53),Z6398,(R Z2811 u53 53),(R Z2811 u53 53)⟩⟩,⟨⟨Z621,Z4765,Z7377,Z621⟩,⟨Z1516,Z5301,Z1516,Z1516⟩,⟨(R u112 Z2280 112),Z5813,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3024 u51 51),Z6600,(R Z3024 u51 51),(R Z3024 u51 51)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4915,(R Z7481 u123 123),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5416,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2411 48),(R Z5980 u68 68),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3318,(R Z6785 u68 68),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u3 Z146 3),Z3668,Z7068,(R u3 Z146 3)⟩,⟨Z1149,Z5105,Z7737,Z1149⟩,⟨(R u70 Z1954 70),Z5577,(R u70 Z1954 70),(R u70 Z1954 70)⟩,⟨Z2680,Z6280,Z2680,Z2680⟩⟩,⟨⟨(R Z404 u68 68),Z3885,Z7298,(R Z404 u68 68)⟩,⟨(R u122 Z1353 122),Z5225,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R Z2130 u121 121),Z5744,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z2834,Z6436,Z2834,Z2834⟩⟩,⟨⟨(R Z670 u73 73),Z4804,Z7402,(R Z670 u73 73)⟩,⟨(R u96 Z1557 96),Z5329,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2319,Z5834,Z2319,Z2319⟩,⟨(R u57 Z3118 57),Z6656,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u3 Z942 3),Z4948,Z7534,(R u3 Z942 3)⟩,⟨Z1759,Z5471,Z1759,Z1759⟩,⟨(R u48 Z2466 48),(R (R Z6024 u68 68) u123 123),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3397,(R Z6806 u68 68),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3760,Z7098,(R u65 Z239 65)⟩,⟨Z1190,Z5139,Z7775,Z1190⟩,⟨Z1992,Z5659,Z1992,Z1992⟩,⟨Z2754,Z6320,Z2754,Z2754⟩⟩,⟨⟨(R Z506 u73 73),Z4536,Z7323,(R Z506 u73 73)⟩,⟨(R u32 Z1426 32),Z5254,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u122 Z2179 122),Z5766,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨Z2869,Z6476,Z2869,Z2869⟩⟩,⟨⟨Z737,Z4850,(R Z7421 u123 123),Z737⟩,⟨(R u96 Z1604 96),Z5369,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2344,Z5860,Z2344,Z2344⟩,⟨(R Z3180 u58 58),(R Z6712 u123 123),(R Z3180 u58 58),(R Z3180 u58 58)⟩⟩,⟨⟨Z1005,Z5002,Z7592,Z1005⟩,⟨(R Z1815 u67 67),Z5494,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u112 Z2484 112),Z6132,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3462,(R Z6825 u68 68),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u70 Z293 70),Z3824,Z7128,(R u70 Z293 70)⟩,⟨(R u32 Z1216 32),Z5163,Z7799,(R u32 Z1216 32)⟩,⟨Z2020,Z5695,Z2020,Z2020⟩,⟨Z2779,Z6352,Z2779,Z2779⟩⟩,⟨⟨Z557,Z4741,Z7356,Z557⟩,⟨Z1480,Z5271,Z1480,Z1480⟩,⟨(R Z2238 u123 123),Z5787,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u122 Z2992 122),Z6556,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z774,Z4877,Z7453,Z774⟩,⟨(R u96 Z1646 96),Z5391,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2378 112),Z5887,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3251,(R Z6766 u68 68),Z3251,Z3251⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5051,Z7614,(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1856,Z5526,Z1856,Z1856⟩,⟨(R u113 Z2555 113),Z6170,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3524,(R Z6855 u68 68),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3632,(R (R Z6883 u68 68) u123 123),(R u65 Z71 65)⟩,⟨Z1125,Z5077,Z7659,Z1125⟩,⟨Z1923,Z5560,Z1923,Z1923⟩,⟨Z2660,Z6256,Z2660,Z2660⟩⟩,⟨⟨(R Z347 u67 67),Z3873,(R Z7165 u123 123),(R Z347 u67 67)⟩,⟨Z1307,Z5203,Z1307,Z1307⟩,⟨(R u112 Z2064 112),Z5726,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2819,Z6410,Z2819,Z2819⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4769,Z7382,(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1523 32),Z5305,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2287 112),Z5817,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3078 u58 58),Z6612,(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z922,Z4923,(R Z7488 u123 123),Z922⟩,⟨(R (R Z1734 u2 2) u33 33),Z5423,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2431 112),(R Z5992 u68 68),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3328,(R Z6789 u68 68),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z159,Z3677,Z7075,Z159⟩,⟨Z1164,Z5111,Z7749,Z1164⟩,⟨Z1958,Z5582,Z1958,Z1958⟩,⟨(R u113 Z2714 113),Z6292,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z475,Z4032,(R Z7305 u123 123),Z475⟩,⟨(R u89 Z1388 89),Z5231,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2136,Z5748,Z2136,Z2136⟩,⟨Z2838,Z6448,Z2838,Z2838⟩⟩,⟨⟨(R Z693 u6 6),Z4812,Z7406,(R Z693 u6 6)⟩,⟨(R u32 Z1574 32),Z5336,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2329,Z5841,Z2329,Z2329⟩,⟨Z3139,(R Z6668 u123 123),Z3139,Z3139⟩⟩,⟨⟨Z971,Z4967,Z7548,Z971⟩,⟨Z1763,Z5476,Z1763,Z1763⟩,⟨(R u112 Z2472 112),Z6104,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3433,(R Z6811 u68 68),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u70 Z281 70),Z3764,Z7103,(R u70 Z281 70)⟩,⟨Z1195,Z5144,(R Z7780 u123 123),Z1195⟩,⟨Z2002,Z5670,Z2002,Z2002⟩,⟨(R (R Z2759 u50 50) u53 53),Z6328,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R Z510 u73 73),Z4612,(R Z7330 u123 123),(R Z510 u73 73)⟩,⟨(R u96 Z1440 96),Z5258,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2203,Z5775,Z2203,Z2203⟩,⟨Z2890,(R Z6488 u123 123),Z2890,Z2890⟩⟩,⟨⟨Z746,Z4858,Z7427,Z746⟩,⟨(R u96 Z1608 96),Z5374,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2349 48),Z5864,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u122 Z3189 122),(R Z6735 u68 68),(R u122 Z3189 122),(R u122 Z3189 122)⟩⟩,⟨⟨Z1019,Z5016,Z7598,Z1019⟩,⟨Z1822,Z5498,Z1822,Z1822⟩,⟨(R u113 Z2507 113),Z6140,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3489,(R Z6840 u68 68),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u70 Z297 70),Z3828,Z7137,(R u70 Z297 70)⟩,⟨(R u96 Z1229 96),Z5172,Z7833,(R u96 Z1229 96)⟩,⟨Z2024,Z5702,Z2024,Z2024⟩,⟨Z2783,Z6364,Z2783,Z2783⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4750,Z7362,(R (R Z562 u67 67) u73 73)⟩,⟨(R u89 Z1497 89),Z5280,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u48 Z2248 48),Z5795,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u122 (R Z2996 u121 121) 122),Z6570,(R u122 (R Z2996 u121 121) 122),(R u122 (R Z2996 u121 121) 122)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4893,(R Z7459 u123 123),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1650 96),Z5397,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2388 112),Z5938,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R Z3260 u123 123),(R Z6771 u68 68),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z1072,Z5057,Z7619,Z1072⟩,⟨(R Z1870 u68 68),Z5533,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u113 Z2602 113),Z6198,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3533,(R Z6859 u68 68),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z3641,Z7056,(R u3 (R u1 Z92 1) 3)⟩,⟨(R u70 Z1131 70),Z5091,(R Z7671 u123 123),(R u70 Z1131 70)⟩,⟨Z1932,Z5564,Z1932,Z1932⟩,⟨Z2672,Z6264,Z2672,Z2672⟩⟩,⟨⟨(R Z352 u67 67),Z3877,Z7181,(R Z352 u67 67)⟩,⟨(R u89 Z1336 89),Z5212,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨(R u112 Z2071 112),Z5731,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2823,Z6418,Z2823,Z2823⟩⟩,⟨⟨Z652,Z4779,(R Z7390 u123 123),Z652⟩,⟨(R u32 Z1533 32),Z5309,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2304,Z5826,Z2304,Z2304⟩,⟨Z3105,Z6626,Z3105,Z3105⟩⟩,⟨⟨Z926,Z4931,Z7497,Z926⟩,⟨Z1749,Z5453,Z1749,Z1749⟩,⟨(R u112 Z2435 112),(R Z6000 u68 68),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3337,(R Z6796 u68 68),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z3710,Z7086,(R u70 (R u65 Z225 65) 70)⟩,⟨Z1177,Z5118,Z7755,Z1177⟩,⟨(R u70 Z1966 70),Z5586,(R u70 Z1966 70),(R u70 Z1966 70)⟩,⟨(R u113 Z2724 113),Z6300,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z498,Z4200,Z7311,Z498⟩,⟨(R u89 Z1398 89),Z5236,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2164,Z5753,Z2164,Z2164⟩,⟨Z2843,Z6460,Z2843,Z2843⟩⟩,⟨⟨Z703,Z4821,Z7411,Z703⟩,⟨(R u32 Z1580 32),Z5342,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2334,Z5852,Z2334,Z2334⟩,⟨Z3151,(R Z6684 u123 123),Z3151,Z3151⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z4981,(R Z7566 u123 123),(R (R Z986 u67 67) u81 81)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5480,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2476 112),Z6112,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3439,(R (R Z6816 u68 68) u123 123),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u70 Z285 70),Z3800,Z7109,(R u70 Z285 70)⟩,⟨Z1199,Z5150,Z7786,Z1199⟩,⟨Z2009,Z5679,Z2009,Z2009⟩,⟨Z2769,Z6336,Z2769,Z2769⟩⟩,⟨⟨Z519,Z4676,Z7335,Z519⟩,⟨(R u96 Z1450 96),Z5262,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2217,Z5779,Z2217,Z2217⟩,⟨(R u57 (R u49 Z2907 49) 57),Z6536,(R u57 (R u49 Z2907 49) 57),(R u57 (R u49 Z2907 49) 57)⟩⟩,⟨⟨Z761,Z4863,(R Z7432 u123 123),Z761⟩,⟨(R u32 Z1632 32),Z5378,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2360 48),Z5868,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3208,(R Z6740 u68 68),Z3208,Z3208⟩⟩,⟨⟨Z1037,Z5028,(R Z7603 u123 123),Z1037⟩,⟨Z1839,Z5504,Z1839,Z1839⟩,⟨(R u113 Z2516 113),Z6148,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3498,(R Z6844 u68 68),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u3 Z305 3),Z3832,Z7144,(R u3 Z305 3)⟩,⟨(R u96 Z1238 96),Z5182,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2028,Z5707,Z2028,Z2028⟩,⟨Z2787,Z6372,Z2787,Z2787⟩⟩,⟨⟨Z588,Z4757,(R Z7368 u123 123),Z588⟩,⟨(R u89 Z1503 89),Z5287,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u48 Z2259 48),Z5804,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u57 Z3002 57),Z6578,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4900,Z7468,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1654 96),Z5407,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2403 48),(R Z5962 u68 68),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6775 u68 68),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z1089 u81 81),Z5061,(R Z7625 u123 123),(R Z1089 u81 81)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5538,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2614 113),Z6212,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3572,(R Z6864 u68 68),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3614,(R Z6870 u68 68),(R u65 Z30 65)⟩,⟨Z1095,Z5066,(R Z7650 u123 123),Z1095⟩,⟨Z1901,Z5547,Z1901,Z1901⟩,⟨Z2646,Z6236,Z2646,Z2646⟩⟩,⟨⟨(R u3 Z319 3),Z3860,Z7153,(R u3 Z319 3)⟩,⟨(R u96 Z1247 96),Z5189,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2044 48),Z5714,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z2808 u51 51) u53 53),Z6386,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨(R Z616 u68 68),Z4762,Z7373,(R Z616 u68 68)⟩,⟨(R u89 Z1510 89),Z5293,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u112 Z2274 112),Z5810,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u57 Z3011 57),(R Z6594 u123 123),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4909,Z7474,(R (R Z904 u2 2) u17 17)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5413,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2408 48),(R Z5974 u68 68),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6781 u68 68),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z3661,Z7063,(R u3 (R u1 Z103 1) 3)⟩,⟨(R u70 Z1141 70),Z5101,Z7734,(R u70 Z1141 70)⟩,⟨(R Z1950 u6 6),Z5574,(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨Z2677,Z6274,Z2677,Z2677⟩⟩,⟨⟨(R u70 Z382 70),Z3882,Z7294,(R u70 Z382 70)⟩,⟨(R u89 Z1341 89),Z5222,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R u57 Z2086 57),Z5741,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2831,Z6428,Z2831,Z2831⟩⟩,⟨⟨(R Z666 u73 73),Z4795,Z7398,(R Z666 u73 73)⟩,⟨(R u96 Z1548 96),Z5322,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2314,Z5831,Z2314,Z2314⟩,⟨(R u57 Z3112 57),Z6640,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z934 u81 81),Z4940,Z7531,(R Z934 u81 81)⟩,⟨Z1756,Z5464,Z1756,Z1756⟩,⟨(R u48 Z2461 48),(R Z6014 u68 68),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3393,(R Z6802 u68 68),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3756,Z7094,(R u65 Z233 65)⟩,⟨Z1186,Z5133,Z7771,Z1186⟩,⟨Z1978,Z5649,Z1978,Z1978⟩,⟨Z2748,Z6314,Z2748,Z2748⟩⟩,⟨⟨Z503,Z4236,Z7319,Z503⟩,⟨(R u32 Z1420 32),Z5250,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2171,Z5762,Z2171,Z2171⟩,⟨Z2865,Z6470,Z2865,Z2865⟩⟩,⟨⟨Z724,Z4846,Z7417,Z724⟩,⟨(R u96 Z1601 96),Z5362,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2341,Z5857,Z2341,Z2341⟩,⟨(R Z3157 u121 121),Z6698,(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z999,Z4999,Z7588,Z999⟩,⟨Z1812,Z5487,Z1812,Z1812⟩,⟨(R u112 Z2481 112),Z6122,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3455,(R Z6822 u68 68),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u70 Z290 70),Z3817,Z7114,(R u70 Z290 70)⟩,⟨(R u32 Z1209 32),Z5159,Z7793,(R u32 Z1209 32)⟩,⟨Z2016,Z5692,Z2016,Z2016⟩,⟨Z2776,Z6346,Z2776,Z2776⟩⟩,⟨⟨(R u3 Z530 3),Z4733,Z7353,(R u3 Z530 3)⟩,⟨Z1466,Z5267,Z1466,Z1466⟩,⟨Z2230,Z5784,Z2230,Z2230⟩,⟨(R u122 Z2989 122),Z6548,(R u122 Z2989 122),(R u122 Z2989 122)⟩⟩,⟨⟨Z771,Z4872,Z7449,Z771⟩,⟨(R u96 Z1643 96),Z5387,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2375 112),(R Z5874 u68 68),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3229,(R Z6748 u68 68),Z3229,Z3229⟩⟩,⟨⟨Z1042,Z5045,Z7611,Z1042⟩,⟨Z1847,Z5511,Z1847,Z1847⟩,⟨(R u113 Z2552 113),(R Z6164 u123 123),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3517,(R Z6851 u68 68),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3618,(R (R Z6876 u68 68) u123 123),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1121 u6 6),Z5070,Z7655,(R Z1121 u6 6)⟩,⟨Z1919,Z5555,Z1919,Z1919⟩,⟨(R (R Z2651 u50 50) u51 51),Z6246,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z341,Z3864,Z7158,Z341⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5197,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2050 48),Z5721,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2813 u51 51) u53 53),Z6400,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z622,Z4766,Z7378,Z622⟩,⟨(R u32 Z1520 32),Z5302,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2281 112),Z5814,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3052,Z6604,Z3052,Z3052⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4916,Z7482,(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1712,Z5417,Z1712,Z1712⟩,⟨(R u112 Z2428 112),(R Z5982 u68 68),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3320,(R Z6786 u68 68),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u3 Z147 3),Z3670,Z7070,(R u3 Z147 3)⟩,⟨Z1159,Z5107,(R Z7739 u123 123),Z1159⟩,⟨Z1955,Z5579,Z1955,Z1955⟩,⟨(R u113 Z2708 113),(R Z6286 u123 123),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z459,Z3886,Z7299,Z459⟩,⟨Z1360,Z5227,Z1360,Z1360⟩,⟨(R (R Z2133 u73 73) u121 121),Z5745,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z2835,(R Z6442 u123 123),Z2835,Z2835⟩⟩,⟨⟨Z671,Z4807,Z7403,Z671⟩,⟨(R u96 Z1558 96),Z5330,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2326,Z5835,Z2326,Z2326⟩,⟨Z3121,Z6658,Z3121,Z3121⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4956,Z7535,(R (R Z958 u17 17) u51 51)⟩,⟨Z1760,Z5472,Z1760,Z1760⟩,⟨(R u48 Z2467 48),(R Z6026 u68 68),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3399,(R Z6808 u68 68),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3761,Z7099,(R u70 Z275 70)⟩,⟨Z1191,Z5140,Z7776,Z1191⟩,⟨Z1993,Z5662,Z1993,Z1993⟩,⟨(R (R Z2755 u50 50) u53 53),Z6322,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨(R Z507 u73 73),Z4560,Z7324,(R Z507 u73 73)⟩,⟨(R u32 Z1430 32),Z5255,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u122 Z2182 122),Z5767,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨Z2870,Z6478,Z2870,Z2870⟩⟩,⟨⟨Z738,Z4851,Z7422,Z738⟩,⟨(R u96 Z1605 96),Z5370,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2345,Z5861,Z2345,Z2345⟩,⟨(R Z3181 u58 58),(R Z6732 u68 68),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨Z1014,Z5007,(R Z7595 u123 123),Z1014⟩,⟨(R Z1817 u67 67),Z5495,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u112 Z2485 112),Z6134,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3463,(R (R Z6827 u68 68) u123 123),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u70 Z294 70),Z3825,Z7130,(R u70 Z294 70)⟩,⟨(R u32 Z1218 32),Z5164,Z7818,(R u32 Z1218 32)⟩,⟨Z2021,Z5696,Z2021,Z2021⟩,⟨Z2780,Z6354,Z2780,Z2780⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4743,Z7358,(R (R Z559 u67 67) u73 73)⟩,⟨Z1482,Z5272,Z1482,Z1482⟩,⟨(R Z2240 u123 123),Z5788,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u122 (R Z2993 u121 121) 122),(R Z6564 u123 123),(R u122 (R Z2993 u121 121) 122),(R u122 (R Z2993 u121 121) 122)⟩⟩,⟨⟨Z775,Z4878,Z7454,Z775⟩,⟨(R u96 Z1647 96),Z5393,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2385 112),Z5895,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3252,(R Z6767 u68 68),Z3252,Z3252⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5053,(R Z7616 u123 123),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1865,Z5528,Z1865,Z1865⟩,⟨(R u122 (R u113 Z2556 113) 122),Z6174,(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩,⟨Z3525,(R Z6856 u68 68),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z3633,Z7053,(R u3 (R u1 Z89 1) 3)⟩,⟨(R u70 Z1127 70),Z5078,(R Z7665 u123 123),(R u70 Z1127 70)⟩,⟨Z1924,Z5561,Z1924,Z1924⟩,⟨Z2664,Z6258,Z2664,Z2664⟩⟩,⟨⟨(R Z348 u67 67),Z3874,(R Z7168 u123 123),(R Z348 u67 67)⟩,⟨(R (R Z1330 u25 25) u58 58),Z5204,(R (R Z1330 u25 25) u58 58),(R (R Z1330 u25 25) u58 58)⟩,⟨(R u112 Z2065 112),Z5727,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2820,Z6412,Z2820,Z2820⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4773,Z7383,(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1530 32),Z5306,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2295,Z5823,Z2295,Z2295⟩,⟨(R u122 Z3092 122),Z6614,(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨Z923,Z4926,Z7491,Z923⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5427,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2432 112),(R Z5994 u68 68),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3331,(R (R Z6791 u68 68) u123 123),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z160,Z3680,Z7077,Z160⟩,⟨Z1167,Z5114,Z7750,Z1167⟩,⟨(R u70 Z1959 70),Z5583,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R u113 Z2718 113),Z6294,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z478,Z4124,Z7306,Z478⟩,⟨(R u89 Z1389 89),Z5232,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2145,Z5749,Z2145,Z2145⟩,⟨Z2839,Z6454,Z2839,Z2839⟩⟩,⟨⟨(R Z695 u6 6),Z4816,Z7407,(R Z695 u6 6)⟩,⟨(R u32 Z1575 32),Z5337,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2331,Z5842,Z2331,Z2331⟩,⟨Z3140,Z6670,Z3140,Z3140⟩⟩,⟨⟨Z980,Z4969,(R Z7550 u123 123),Z980⟩,⟨Z1765,Z5477,Z1765,Z1765⟩,⟨(R u112 Z2473 112),Z6106,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3434,(R Z6812 u68 68),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u70 Z282 70),Z3793,(R Z7105 u123 123),(R u70 Z282 70)⟩,⟨Z1196,Z5145,Z7781,Z1196⟩,⟨Z2004,Z5671,Z2004,Z2004⟩,⟨Z2763,Z6330,Z2763,Z2763⟩⟩,⟨⟨Z512,Z4620,Z7331,Z512⟩,⟨(R u96 Z1444 96),Z5259,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2204,Z5776,Z2204,Z2204⟩,⟨Z2891,Z6490,Z2891,Z2891⟩⟩,⟨⟨Z747,Z4860,Z7428,Z747⟩,⟨(R u32 Z1627 32),Z5375,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2350 48),Z5865,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u122 Z3201 122),(R Z6736 u68 68),(R u122 Z3201 122),(R u122 Z3201 122)⟩⟩,⟨⟨Z1022,Z5019,Z7599,Z1022⟩,⟨Z1828,Z5499,Z1828,Z1828⟩,⟨(R u113 Z2509 113),Z6142,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3491,(R Z6841 u68 68),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u70 Z298 70),Z3829,Z7138,(R u70 Z298 70)⟩,⟨(R u96 Z1232 96),Z5173,(R Z7835 u123 123),(R u96 Z1232 96)⟩,⟨Z2025,Z5703,Z2025,Z2025⟩,⟨Z2784,Z6366,Z2784,Z2784⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4751,Z7363,(R (R Z564 u67 67) u73 73)⟩,⟨(R u89 Z1498 89),Z5281,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u48 Z2249 48),Z5798,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u122 (R Z2997 u121 121) 122),Z6572,(R u122 (R Z2997 u121 121) 122),(R u122 (R Z2997 u121 121) 122)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4894,Z7460,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1651 96),Z5404,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2389 112),(R Z5946 u123 123),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3261,(R Z6772 u68 68),Z3261,Z3261⟩⟩,⟨⟨Z1077,Z5058,(R Z7621 u123 123),Z1077⟩,⟨Z1871,Z5534,Z1871,Z1871⟩,⟨(R u113 Z2604 113),Z6202,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3534,(R (R Z6861 u68 68) u123 123),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z3644,Z7058,(R u3 (R u1 Z99 1) 3)⟩,⟨Z1134,Z5093,Z7672,Z1134⟩,⟨Z1936,Z5565,Z1936,Z1936⟩,⟨Z2673,Z6266,Z2673,Z2673⟩⟩,⟨⟨(R Z374 u6 6),Z3878,Z7220,(R Z374 u6 6)⟩,⟨(R u122 (R u89 Z1337 89) 122),Z5213,(R u122 (R u89 Z1337 89) 122),(R u122 (R u89 Z1337 89) 122)⟩,⟨(R u112 Z2073 112),Z5733,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2827,Z6420,Z2827,Z2827⟩⟩,⟨⟨Z654,Z4780,Z7391,Z654⟩,⟨(R u32 Z1534 32),Z5310,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2306,Z5827,Z2306,Z2306⟩,⟨(R u57 Z3106 57),Z6628,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z927,Z4932,(R Z7499 u123 123),Z927⟩,⟨Z1750,Z5454,Z1750,Z1750⟩,⟨(R u112 Z2436 112),(R Z6002 u68 68),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3339,(R Z6797 u68 68),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z3713,Z7087,(R u70 (R u65 Z226 65) 70)⟩,⟨Z1178,Z5122,(R Z7761 u123 123),Z1178⟩,⟨(R u70 Z1969 70),Z5597,(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨(R u113 Z2725 113),Z6302,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z499,Z4212,Z7312,Z499⟩,⟨(R u89 Z1400 89),Z5237,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u122 Z2165 122),Z5757,(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨Z2844,Z6462,Z2844,Z2844⟩⟩,⟨⟨(R u70 Z706 70),Z4822,Z7413,(R u70 Z706 70)⟩,⟨(R u32 Z1581 32),Z5353,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2335,Z5853,Z2335,Z2335⟩,⟨(R Z3152 u121 121),Z6686,(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z4992,Z7569,(R (R Z988 u67 67) u81 81)⟩,⟨Z1796,Z5482,Z1796,Z1796⟩,⟨(R u112 Z2477 112),Z6114,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3447,(R Z6817 u68 68),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u70 Z286 70),Z3810,Z7110,(R u70 Z286 70)⟩,⟨Z1200,Z5151,Z7787,Z1200⟩,⟨Z2010,Z5681,Z2010,Z2010⟩,⟨Z2770,(R Z6341 u123 123),Z2770,Z2770⟩⟩,⟨⟨(R u3 Z520 3),Z4708,Z7336,(R u3 Z520 3)⟩,⟨(R u96 Z1451 96),Z5263,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2219,Z5780,Z2219,Z2219⟩,⟨(R u57 (R u49 Z2910 49) 57),Z6538,(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨Z764,Z4865,Z7444,Z764⟩,⟨(R u32 Z1633 32),Z5379,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2361 48),Z5869,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3211,(R Z6741 u68 68),Z3211,Z3211⟩⟩,⟨⟨(R Z1038 u68 68),Z5030,Z7604,(R Z1038 u68 68)⟩,⟨Z1843,Z5505,Z1843,Z1843⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),Z6152,(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩,⟨Z3500,(R (R Z6846 u68 68) u123 123),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z308,Z3852,Z7145,Z308⟩,⟨(R u96 Z1241 96),Z5183,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2029,Z5708,Z2029,Z2029⟩,⟨Z2795,Z6376,Z2795,Z2795⟩⟩,⟨⟨Z590,Z4758,Z7369,Z590⟩,⟨(R u89 Z1504 89),Z5288,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u48 Z2260 48),Z5805,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u57 Z3003 57),Z6580,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4901,Z7469,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1655 96),Z5408,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2404 48),(R Z5965 u68 68),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z6777 u68 68) u123 123),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z1090 u81 81),Z5062,Z7626,(R Z1090 u81 81)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5539,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2617 113),Z6216,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3589,(R Z6865 u68 68),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),Z3615,(R (R Z6872 u68 68) u123 123),(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81)⟩,⟨Z1102,Z5067,Z7652,Z1102⟩,⟨Z1911,Z5548,Z1911,Z1911⟩,⟨Z2647,Z6238,Z2647,Z2647⟩⟩,⟨⟨Z320,Z3861,Z7154,Z320⟩,⟨(R u89 Z1281 89),Z5191,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2045 48),Z5715,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z2809 u51 51) u53 53),Z6388,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨(R Z617 u68 68),Z4763,(R Z7375 u123 123),(R Z617 u68 68)⟩,⟨(R u89 Z1511 89),Z5298,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u112 Z2275 112),Z5811,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u57 Z3012 57),(R Z6596 u123 123),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4910,(R Z7477 u123 123),(R (R Z905 u17 17) u50 50)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5414,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2409 48),(R Z5976 u68 68),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6783 u68 68),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z3663,(R Z7066 u123 123),(R u3 (R u1 Z104 1) 3)⟩,⟨Z1143,Z5103,Z7735,Z1143⟩,⟨Z1951,Z5575,Z1951,Z1951⟩,⟨Z2678,Z6276,Z2678,Z2678⟩⟩,⟨⟨(R u70 Z383 70),Z3883,Z7295,(R u70 Z383 70)⟩,⟨(R u122 (R u89 Z1342 89) 122),Z5223,(R u122 (R u89 Z1342 89) 122),(R u122 (R u89 Z1342 89) 122)⟩,⟨(R u57 Z2089 57),Z5742,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2832,Z6432,Z2832,Z2832⟩⟩,⟨⟨(R Z667 u73 73),Z4796,Z7399,(R Z667 u73 73)⟩,⟨(R u96 Z1549 96),Z5323,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2315,Z5832,Z2315,Z2315⟩,⟨Z3115,(R Z6648 u123 123),Z3115,Z3115⟩⟩,⟨⟨Z936,Z4942,Z7532,Z936⟩,⟨Z1757,Z5469,Z1757,Z1757⟩,⟨(R u48 Z2462 48),(R Z6016 u68 68),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3394,(R (R Z6804 u68 68) u123 123),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3758,Z7095,(R u65 Z237 65)⟩,⟨Z1187,Z5137,Z7772,Z1187⟩,⟨Z1989,Z5652,Z1989,Z1989⟩,⟨Z2749,Z6316,Z2749,Z2749⟩⟩,⟨⟨Z504,Z4240,Z7320,Z504⟩,⟨(R u32 Z1424 32),Z5252,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u122 Z2172 122),Z5764,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨Z2866,Z6472,Z2866,Z2866⟩⟩,⟨⟨Z735,Z4848,Z7418,Z735⟩,⟨(R u96 Z1602 96),Z5363,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2342,Z5858,Z2342,Z2342⟩,⟨Z3158,Z6700,Z3158,Z3158⟩⟩,⟨⟨Z1002,Z5000,Z7590,Z1002⟩,⟨(R Z1813 u67 67),Z5488,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u112 Z2482 112),Z6124,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3456,(R Z6823 u68 68),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u70 Z291 70),Z3818,(R Z7116 u123 123),(R u70 Z291 70)⟩,⟨(R u32 Z1210 32),Z5160,(R Z7796 u123 123),(R u32 Z1210 32)⟩,⟨Z2018,Z5693,Z2018,Z2018⟩,⟨Z2777,Z6348,Z2777,Z2777⟩⟩,⟨⟨Z531,Z4736,Z7354,Z531⟩,⟨Z1474,Z5269,Z1474,Z1474⟩,⟨(R Z2236 u123 123),Z5785,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u122 Z2990 122),Z6552,(R u122 Z2990 122),(R u122 Z2990 122)⟩⟩,⟨⟨Z772,Z4874,(R Z7451 u123 123),Z772⟩,⟨(R u96 Z1644 96),Z5388,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2376 112),(R Z5875 u68 68),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3234,(R (R Z6762 u68 68) u123 123),Z3234,Z3234⟩⟩,⟨⟨Z1044,Z5046,Z7612,Z1044⟩,⟨Z1850,Z5524,Z1850,Z1850⟩,⟨(R u122 (R u113 Z2553 113) 122),Z6166,(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩,⟨Z3519,(R Z6852 u68 68),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3619,(R Z6877 u68 68),(R u65 Z69 65)⟩,⟨Z1122,Z5071,Z7656,Z1122⟩,⟨Z1920,Z5557,Z1920,Z1920⟩,⟨(R (R Z2652 u50 50) u51 51),Z6248,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z342,Z3866,(R Z7161 u123 123),Z342⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5198,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2058 112),Z5723,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2817,Z6402,Z2817,Z2817⟩⟩,⟨⟨Z628,Z4767,Z7379,Z628⟩,⟨(R u32 Z1521 32),Z5303,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2285 112),Z5815,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3075 u58 58),Z6606,(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z920,Z4920,(R Z7484 u123 123),Z920⟩,⟨Z1723,Z5420,Z1723,Z1723⟩,⟨(R u112 Z2429 112),(R Z5984 u68 68),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3322,(R Z6787 u68 68),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u3 Z150 3),Z3672,Z7072,(R u3 Z150 3)⟩,⟨Z1160,Z5109,Z7740,Z1160⟩,⟨Z1956,Z5580,Z1956,Z1956⟩,⟨(R u113 Z2712 113),(R Z6288 u123 123),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z471,Z3984,Z7300,Z471⟩,⟨Z1380,Z5229,Z1380,Z1380⟩,⟨(R (R Z2134 u73 73) u121 121),Z5746,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z2836,(R Z6444 u123 123),Z2836,Z2836⟩⟩,⟨⟨Z677,Z4808,Z7404,Z677⟩,⟨(R u96 Z1561 96),Z5332,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2327,Z5836,Z2327,Z2327⟩,⟨(R u57 Z3124 57),Z6660,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z967,Z4957,(R Z7537 u123 123),Z967⟩,⟨Z1761,Z5473,Z1761,Z1761⟩,⟨(R u48 Z2468 48),(R Z6028 u68 68),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3418,(R Z6809 u68 68),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3762,Z7100,(R u70 Z276 70)⟩,⟨Z1192,Z5141,Z7777,Z1192⟩,⟨Z1996,Z5668,Z1996,Z1996⟩,⟨(R (R Z2756 u50 50) u53 53),Z6324,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨(R Z508 u73 73),Z4572,Z7326,(R Z508 u73 73)⟩,⟨(R u32 Z1431 32),Z5256,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2184,Z5768,Z2184,Z2184⟩,⟨Z2878,Z6480,Z2878,Z2878⟩⟩,⟨⟨Z739,Z4854,Z7424,Z739⟩,⟨(R u96 Z1606 96),Z5372,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2346,Z5862,Z2346,Z2346⟩,⟨Z3182,(R Z6733 u68 68),Z3182,Z3182⟩⟩,⟨⟨Z1016,Z5014,Z7596,Z1016⟩,⟨Z1818,Z5496,Z1818,Z1818⟩,⟨(R u112 Z2487 112),Z6136,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3465,(R Z6828 u68 68),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u70 Z295 70),Z3826,(R Z7135 u123 123),(R u70 Z295 70)⟩,⟨(R u32 Z1219 32),Z5166,Z7819,(R u32 Z1219 32)⟩,⟨Z2022,Z5697,Z2022,Z2022⟩,⟨Z2781,Z6356,Z2781,Z2781⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4745,(R Z7360 u123 123),(R (R Z560 u67 67) u73 73)⟩,⟨Z1486,Z5274,Z1486,Z1486⟩,⟨Z2242,Z5792,Z2242,Z2242⟩,⟨(R u122 (R Z2994 u121 121) 122),Z6566,(R u122 (R Z2994 u121 121) 122),(R u122 (R Z2994 u121 121) 122)⟩⟩,⟨⟨Z777,Z4879,Z7455,Z777⟩,⟨(R u96 Z1648 96),Z5394,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2386 112),Z5906,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3253,(R Z6769 u68 68),Z3253,Z3253⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5054,Z7617,(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R Z1866 u68 68),Z5529,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u122 (R u113 Z2557 113) 122),Z6176,(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩,⟨Z3528,(R Z6857 u68 68),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z3635,Z7054,(R u3 (R u1 Z90 1) 3)⟩,⟨Z1128,Z5082,Z7667,Z1128⟩,⟨Z1927,Z5562,Z1927,Z1927⟩,⟨Z2670,Z6260,Z2670,Z2670⟩⟩,⟨⟨(R Z349 u67 67),Z3875,Z7169,(R Z349 u67 67)⟩,⟨(R Z1333 u58 58),Z5205,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u112 Z2067 112),Z5728,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2821,Z6414,Z2821,Z2821⟩⟩,⟨⟨Z647,Z4774,(R Z7386 u123 123),Z647⟩,⟨(R u32 Z1531 32),Z5307,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2300,Z5824,Z2300,Z2300⟩,⟨Z3098,Z6616,Z3098,Z3098⟩⟩,⟨⟨Z924,Z4927,Z7492,Z924⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5429,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2433 112),(R Z5996 u68 68),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3333,(R Z6792 u68 68),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z161,Z3707,Z7078,Z161⟩,⟨Z1173,Z5116,(R Z7752 u123 123),Z1173⟩,⟨(R u70 Z1960 70),Z5584,(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨(R u113 Z2719 113),Z6296,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4148,Z7307,(R (R Z483 u2 2) u9 9)⟩,⟨Z1394,Z5233,Z1394,Z1394⟩,⟨(R Z2159 u58 58),Z5751,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z2840,Z6456,Z2840,Z2840⟩⟩,⟨⟨(R Z697 u6 6),Z4818,(R Z7409 u123 123),(R Z697 u6 6)⟩,⟨(R u32 Z1576 32),Z5338,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2332,Z5848,Z2332,Z2332⟩,⟨Z3141,Z6672,Z3141,Z3141⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z4971,Z7551,(R (R Z983 u67 67) u81 81)⟩,⟨Z1770,Z5478,Z1770,Z1770⟩,⟨(R u112 Z2474 112),Z6108,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3436,(R Z6813 u68 68),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u70 Z283 70),Z3794,Z7106,(R u70 Z283 70)⟩,⟨Z1197,Z5146,Z7782,Z1197⟩,⟨Z2006,Z5676,Z2006,Z2006⟩,⟨Z2764,Z6332,Z2764,Z2764⟩⟩,⟨⟨(R u3 Z517 3),Z4628,Z7333,(R u3 Z517 3)⟩,⟨(R u96 Z1445 96),Z5260,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2205,Z5777,Z2205,Z2205⟩,⟨Z2892,Z6492,Z2892,Z2892⟩⟩,⟨⟨Z748,Z4861,Z7429,Z748⟩,⟨(R u32 Z1628 32),Z5376,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2351 48),Z5866,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u122 Z3202 122),(R Z6738 u68 68),(R u122 Z3202 122),(R u122 Z3202 122)⟩⟩,⟨⟨Z1024,Z5025,Z7600,Z1024⟩,⟨Z1834,Z5501,Z1834,Z1834⟩,⟨(R u113 Z2511 113),Z6144,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3495,(R Z6842 u68 68),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u70 Z299 70),Z3830,Z7140,(R u70 Z299 70)⟩,⟨(R u96 Z1235 96),Z5178,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2026,Z5704,Z2026,Z2026⟩,⟨Z2785,Z6368,Z2785,Z2785⟩⟩,⟨⟨Z567,Z4753,Z7365,Z567⟩,⟨(R u89 Z1499 89),Z5283,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u48 Z2254 48),Z5801,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u122 Z2998 122),Z6574,(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4896,Z7461,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1652 96),Z5405,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2390 112),Z5951,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R Z3262 u123 123),(R Z6773 u68 68),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨Z1082,Z5059,Z7622,Z1082⟩,⟨Z1873,Z5536,Z1873,Z1873⟩,⟨(R u113 Z2605 113),Z6206,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3536,(R Z6862 u68 68),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z3649,Z7059,(R u3 (R u1 Z100 1) 3)⟩,⟨(R u70 Z1137 70),Z5096,(R Z7680 u123 123),(R u70 Z1137 70)⟩,⟨Z1941,Z5566,Z1941,Z1941⟩,⟨Z2674,Z6268,Z2674,Z2674⟩⟩,⟨⟨(R Z377 u6 6),Z3879,(R Z7225 u123 123),(R Z377 u6 6)⟩,⟨(R u89 Z1338 89),Z5217,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u112 Z2074 112),Z5738,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2828,Z6422,Z2828,Z2828⟩⟩,⟨⟨Z660,Z4782,(R Z7393 u123 123),Z660⟩,⟨(R u32 Z1535 32),Z5312,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2310,Z5828,Z2310,Z2310⟩,⟨Z3108,Z6630,Z3108,Z3108⟩⟩,⟨⟨(R Z931 u81 81),Z4933,Z7500,(R Z931 u81 81)⟩,⟨Z1751,Z5455,Z1751,Z1751⟩,⟨(R u48 Z2456 48),(R Z6006 u68 68),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3340,(R Z6798 u68 68),Z3340,Z3340⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z3733,Z7088,(R u70 (R u65 Z227 65) 70)⟩,⟨Z1180,Z5127,(R Z7768 u123 123),Z1180⟩,⟨(R u70 Z1970 70),Z5603,(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨(R u113 Z2726 113),Z6304,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z500,Z4216,Z7313,Z500⟩,⟨Z1403,Z5242,Z1403,Z1403⟩,⟨Z2167,Z5758,Z2167,Z2167⟩,⟨Z2852,Z6464,Z2852,Z2852⟩⟩,⟨⟨Z707,Z4825,Z7414,Z707⟩,⟨(R u32 Z1582 32),Z5357,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2338,Z5854,Z2338,Z2338⟩,⟨(R Z3153 u121 121),Z6688,(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z989,Z4994,Z7571,Z989⟩,⟨Z1797,Z5483,Z1797,Z1797⟩,⟨(R u112 Z2478 112),Z6116,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3451,(R Z6819 u68 68),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u70 Z287 70),Z3811,Z7111,(R u70 Z287 70)⟩,⟨Z1201,Z5152,(R Z7789 u123 123),Z1201⟩,⟨Z2013,Z5684,Z2013,Z2013⟩,⟨Z2773,(R Z6342 u123 123),Z2773,Z2773⟩⟩,⟨⟨(R u3 Z521 3),Z4720,Z7337,(R u3 Z521 3)⟩,⟨(R u96 Z1452 96),Z5264,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2224,Z5781,Z2224,Z2224⟩,⟨(R u122 Z2984 122),Z6540,(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z765,Z4866,Z7446,Z765⟩,⟨(R u32 Z1636 32),Z5380,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2362 48),Z5870,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3222,(R Z6743 u68 68),Z3222,Z3222⟩⟩,⟨⟨(R Z1039 u68 68),Z5036,Z7605,(R Z1039 u68 68)⟩,⟨Z1844,Z5506,Z1844,Z1844⟩,⟨(R u113 Z2549 113),Z6154,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3501,(R Z6848 u68 68),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z309,Z3854,(R Z7150 u123 123),Z309⟩,⟨(R u96 Z1242 96),Z5184,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2035 48),Z5711,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2796,Z6378,Z2796,Z2796⟩⟩,⟨⟨Z591,Z4759,Z7370,Z591⟩,⟨(R u89 Z1505 89),Z5290,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u48 Z2261 48),Z5807,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3005,Z6584,Z3005,Z3005⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4902,Z7470,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1656 96),Z5409,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2405 48),(R Z5966 u68 68),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6778 u68 68),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z1091 u81 81),Z5063,(R Z7628 u123 123),(R Z1091 u81 81)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5540,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R Z2626 u123 123),Z6230,(R Z2626 u123 123),(R Z2626 u123 123)⟩,⟨Z3591,(R (R Z6867 u68 68) u123 123),Z3591,Z3591⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42627 ok42627)
