import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s10016 : Store4 := (node (node (node (node (node (lf 13490266257) (lf 1957999) (lf 91264163282982) (lf 13490266257)) (node (lf 161631833538599) (lf 3195179) (lf 161631833538599) (lf 161631833538599)) (node (lf 1564855) (lf 9298140911126400680014) (lf 1564855) (lf 1564855)) (node (lf 61028197556295) (lf 738668409717555214) (lf 61028197556295) (lf 61028197556295))) (node (node (lf 113261375783055) (lf 942163) (lf 1107978974740906026) (lf 113261375783055)) (node (lf 11678351531) (lf 3293515) (lf 11678351531) (lf 11678351531)) (node (lf 855787295844155546) (lf 765703206922960934) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1744981) (lf 90170288537626) (lf 1744981) (lf 1744981))) (node (node (lf 14362787998) (lf 8523849787) (lf 135247849668676) (lf 14362787998)) (node (lf 131403519221903) (lf 3506545) (lf 131403519221903) (lf 131403519221903)) (node (lf 2105535) (lf 141303216980038) (lf 2105535) (lf 2105535)) (node (lf 6241869853) (lf 91270471270436) (lf 6241869853) (lf 6241869853))) (node (node (lf 8191210140627843104910) (lf 3350935) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 11879653521) (lf 7527046280379342618640) (lf 11879653521) (lf 11879653521)) (node (lf 179226167328839) (lf 747674508655378444) (lf 179226167328839) (lf 179226167328839)) (node (lf 1777873) (lf 11006459940) (lf 1777873) (lf 1777873)))) (node (node (node (lf 1638568) (lf 13503584176538449985582) (lf 1107976775717650470) (lf 1638568)) (node (lf 1384489) (lf 3440961) (lf 1384489) (lf 1384489)) (node (lf 3825639465) (lf 9372063002007264231514) (lf 3825639465) (lf 3825639465)) (node (lf 131406606491791) (lf 765690006676520974) (lf 131406606491791) (lf 131406606491791))) (node (node (lf 11879456911) (lf 13798705064518622036022) (lf 93463991894058) (lf 11879456911)) (node (lf 24741897609229) (lf 3318163) (lf 24741897609229) (lf 24741897609229)) (node (lf 12685107373) (lf 141298384912422) (lf 12685107373) (lf 12685107373)) (node (lf 135254830153943) (lf 10335338522) (lf 135254830153943) (lf 135254830153943))) (node (node (lf 119857371906203) (lf 13946306035956746764346) (lf 5503533126) (lf 119857371906203)) (node (lf 131403384971407) (lf 3277175) (lf 131403384971407) (lf 131403384971407)) (node (lf 2105529) (lf 141303753916490) (lf 2105529) (lf 2105529)) (node (lf 14832804045) (lf 765702102109732900) (lf 14832804045) (lf 14832804045))) (node (node (lf 1319069) (lf 3457297) (lf 1319069) (lf 1319069)) (node (lf 1523894) (lf 9371873826633658515502) (lf 1523894) (lf 1523894)) (node (lf 127557846040777) (lf 93467883945996) (lf 127557846040777) (lf 127557846040777)) (node (lf 9445732885817342951584) (lf 11006525476) (lf 9445732885817342951584) (lf 9445732885817342951584)))) (node (node (node (lf 94568470151309) (lf 1144046262788145326) (lf 11140743206) (lf 94568470151309)) (node (lf 15637749927) (lf 3342661) (lf 15637749927) (lf 15637749927)) (node (lf 16711622837) (lf 1157516373229092878) (lf 16711622837) (lf 16711622837)) (node (lf 130856783569038) (lf 9530015758) (lf 130856783569038) (lf 130856783569038))) (node (node (lf 679963) (lf 136356019486902) (lf 1107978974740955178) (lf 679963)) (node (lf 1433647) (lf 3195235) (lf 1433647) (lf 1433647)) (node (lf 12819325111) (lf 1107976776456257574) (lf 12819325111) (lf 12819325111)) (node (lf 16711885015) (lf 1107970178647998490) (lf 16711885015) (lf 16711885015))) (node (node (lf 12684861595) (lf 1153061708313116862) (lf 135247849734214) (lf 12684861595)) (node (lf 8781505959783715618958) (lf 3244411) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 46734412161093) (lf 17248977012) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967038111) (lf 90164920090660) (lf 14967038111) (lf 14967038111))) (node (node (lf 160532187643941) (lf 3309861) (lf 160532187643941) (lf 160532187643941)) (node (lf 1548469) (lf 8043744288718243676218) (lf 1548469) (lf 1548469)) (node (lf 1486246157188972619) (lf 9395814412) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 136355549880488) (lf 134151425392676) (lf 136355549880488) (lf 136355549880488)))) (node (node (node (lf 1171471) (lf 958579) (lf 93463454973994) (lf 1171471)) (node (lf 1342130966160048171) (lf 3342663) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 12685107355) (lf 141297579540506) (lf 12685107355) (lf 12685107355)) (node (lf 14027399313) (lf 9530064910) (lf 14027399313) (lf 14027399313))) (node (node (lf 14228553884) (lf 136905775554793) (lf 4966629444) (lf 14228553884)) (node (lf 61026049777679) (lf 3342691) (lf 61026049777679) (lf 61026049777679)) (node (lf 12819292335) (lf 1157555957527330858) (lf 12819292335) (lf 12819292335)) (node (lf 6107521051) (lf 747687702794911780) (lf 6107521051) (lf 6107521051))) (node (node (lf 8117414157133615939724) (lf 2105593) (lf 1108013059601662034) (lf 8117414157133615939724)) (node (lf 11879702701) (lf 119858847760436) (lf 11879702701) (lf 11879702701)) (node (lf 47834058006599) (lf 84671790792716) (lf 47834058006599) (lf 47834058006599)) (node (lf 2105567) (lf 90165456977956) (lf 2105567) (lf 2105567))) (node (node (lf 1368103) (lf 3260711) (lf 1368103) (lf 1368103)) (node (lf 2007221) (lf 9372062992111659581512) (lf 2007221) (lf 2007221)) (node (lf 14765654221) (lf 134149814779916) (lf 14765654221) (lf 14765654221)) (node (lf 7449960491) (lf 765703200681836582) (lf 7449960491) (lf 7449960491))))) (node (node (node (node (lf 1376400) (lf 69826572574767) (lf 1044926379994939430) (lf 1376400)) (node (lf 100067236446375) (lf 3244331) (lf 100067236446375) (lf 100067236446375)) (node (lf 1499303) (lf 9371927887421373104206) (lf 1499303) (lf 1499303)) (node (lf 43435743043599) (lf 90169483231246) (lf 43435743043599) (lf 43435743043599))) (node (node (lf 113261375897743) (lf 13724918087124272185396) (lf 93463454990378) (lf 113261375897743)) (node (lf 12483657899) (lf 3457357) (lf 12483657899) (lf 12483657899)) (node (lf 4094124085) (lf 1157518573862993958) (lf 4094124085) (lf 4094124085)) (node (lf 64327135158341) (lf 10335322138) (lf 64327135158341) (lf 64327135158341))) (node (node (lf 3959660571) (lf 8389353531) (lf 671812) (lf 3959660571)) (node (lf 96218744414351) (lf 3178869) (lf 96218744414351) (lf 96218744414351)) (node (lf 1548465) (lf 17247649866) (lf 1548465) (lf 1548465)) (node (lf 6241820749) (lf 9076545771971115532324) (lf 6241820749) (lf 6241820749))) (node (node (lf 270365) (lf 3482023) (lf 270365) (lf 270365)) (node (lf 12483739828) (lf 7527055302971760164908) (lf 12483739828) (lf 12483739828)) (node (lf 1646665) (lf 91268860657676) (lf 1646665) (lf 1646665)) (node (lf 2105561) (lf 1071946878650236964) (lf 2105561) (lf 2105561)))) (node (node (node (lf 13423149200) (lf 139654084813006) (lf 11140644902) (lf 13423149200)) (node (lf 26940786663461) (lf 3178821) (lf 26940786663461) (lf 26940786663461)) (node (lf 12416639157) (lf 76970377617420) (lf 12416639157) (lf 12416639157)) (node (lf 130856783577295) (lf 765690006944956430) (lf 130856783577295) (lf 130856783577295))) (node (node (lf 11879456909) (lf 13798732086116386258998) (lf 1044928579018244138) (lf 11879456909)) (node (lf 97318390292621) (lf 3473761) (lf 97318390292621) (lf 97318390292621)) (node (lf 12685107357) (lf 17248337958) (lf 12685107357) (lf 12685107357)) (node (lf 5973385289) (lf 1098962979258941466) (lf 5973385289) (lf 5973385289))) (node (node (lf 119859250970779) (lf 2089087) (lf 134148203823174) (lf 119859250970779)) (node (lf 7010555477762724118670) (lf 3449251) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 2105521) (lf 141303216980050) (lf 2105521) (lf 2105521)) (node (lf 14832803997) (lf 8781415881189735350308) (lf 14832803997) (lf 14832803997))) (node (node (lf 1319057) (lf 3490065) (lf 1319057) (lf 1319057)) (node (lf 1482805) (lf 8043708259921224646714) (lf 1482805) (lf 1482805)) (node (lf 50033081294923) (lf 9002776796880513089548) (lf 50033081294923) (lf 50033081294923)) (node (lf 23757471850) (lf 1071946878650302500) (lf 23757471850) (lf 23757471850)))) (node (node (node (lf 112160656195725) (lf 111225898279995991730552880) (lf 134151559610406) (lf 112160656195725)) (node (lf 15637749925) (lf 3211591) (lf 15637749925) (lf 15637749925)) (node (lf 1531963) (lf 1157518572252381198) (lf 1531963) (lf 1531963)) (node (lf 5436448841) (lf 78070292201486) (lf 5436448841) (lf 5436448841))) (node (node (lf 1474716) (lf 139654554370230) (lf 11409178666) (lf 1474716)) (node (lf 25841409253391) (lf 3228003) (lf 25841409253391) (lf 25841409253391)) (node (lf 12819325103) (lf 1157560355305472038) (lf 12819325103) (lf 12819325103)) (node (lf 1794139) (lf 134150754304026) (lf 1794139) (lf 1794139))) (node (node (lf 14832345243) (lf 1056881) (lf 671818) (lf 14832345243)) (node (lf 8781505959233624260750) (lf 119858042454056) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 178125984563269) (lf 17248993398) (lf 178125984563269) (lf 178125984563269)) (node (lf 106390194915959185433296928) (lf 90165456961572) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 160532187676709) (lf 3326245) (lf 160532187676709) (lf 160532187676709)) (node (lf 16443220149) (lf 9298122885732774887482) (lf 16443220149) (lf 16443220149)) (node (lf 1679437) (lf 9395847180) (lf 1679437) (lf 1679437)) (node (lf 136355079848104) (lf 135250937036836) (lf 136355079848104) (lf 136355079848104)))) (node (node (node (lf 1216014783430770703) (lf 7852679251) (lf 1044928579018194986) (lf 1216014783430770703)) (node (lf 1342130966965354539) (lf 3162443) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 12819325099) (lf 141297579606042) (lf 12819325099) (lf 12819325099)) (node (lf 6107603027) (lf 9530130446) (lf 6107603027) (lf 6107603027))) (node (node (lf 1491102) (lf 9445854496202495295672) (lf 5503500356) (lf 1491102)) (node (lf 97318524510351) (lf 3211631) (lf 97318524510351) (lf 97318524510351)) (node (lf 96718788214909369626001440) (lf 2105412) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14899970267) (lf 747687703063347236) (lf 14899970267) (lf 14899970267))) (node (node (lf 1302559) (lf 2105585) (lf 16375513170) (lf 1302559)) (node (lf 11879702697) (lf 139651667968076) (lf 11879702697) (lf 11879702697)) (node (lf 1468220762757857351) (lf 738667310205927436) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1826977) (lf 11006427172) (lf 1826977) (lf 1826977))) (node (node (lf 30239724216359) (lf 3309863) (lf 30239724216359) (lf 30239724216359)) (node (lf 1499191) (lf 8043744299713359953998) (lf 1499191) (lf 1499191)) (node (lf 1695823) (lf 84671925010446) (lf 1695823) (lf 1695823)) (node (lf 876619) (lf 765703200816054310) (lf 876619) (lf 876619))))) (node (node (node (node (lf 1638544) (lf 62129856700463) (lf 11140628518) (lf 1638544)) (node (lf 12215189671) (lf 3309867) (lf 12215189671) (lf 12215189671)) (node (lf 16577388711) (lf 9298140915524447191126) (lf 16577388711) (lf 16577388711)) (node (lf 61028197556239) (lf 91268994875406) (lf 61028197556239) (lf 61028197556239))) (node (node (lf 10035389090458612408334) (lf 138555110105268) (lf 93463991861290) (lf 10035389090458612408334)) (node (lf 12483674283) (lf 3277139) (lf 12483674283) (lf 12483674283)) (node (lf 4094074909) (lf 141298384814118) (lf 4094074909) (lf 4094074909)) (node (lf 1761367) (lf 84667361968154) (lf 1761367) (lf 1761367))) (node (node (lf 120409073885339) (lf 8523767899) (lf 134148203888708) (lf 120409073885339)) (node (lf 105015105904783) (lf 3211639) (lf 105015105904783) (lf 105015105904783)) (node (lf 2105533) (lf 2105418) (lf 2105533) (lf 2105533)) (node (lf 14832853197) (lf 765702101170208804) (lf 14832853197) (lf 14832853197))) (node (node (lf 270353) (lf 3293453) (lf 270353) (lf 270353)) (node (lf 1491124) (lf 8855355984270085161004) (lf 1491124) (lf 1491124)) (node (lf 57729259987013) (lf 9076545758776975998988) (lf 57729259987013) (lf 57729259987013)) (node (lf 1777825) (lf 1107975676206071844) (lf 1777825) (lf 1777825)))) (node (node (node (lf 1207006484530069517) (lf 139654084812974) (lf 1107976775717666854) (lf 1207006484530069517)) (node (lf 57727112241189) (lf 3195205) (lf 57727112241189) (lf 57727112241189)) (node (lf 12416639145) (lf 76974471544844) (lf 12416639145) (lf 12416639145)) (node (lf 122059751022734) (lf 765690007481827342) (lf 122059751022734) (lf 122059751022734))) (node (node (lf 14027202705) (lf 139654621749462) (lf 11409113130) (lf 14027202705)) (node (lf 846773498580123812) (lf 3514795) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 12685058221) (lf 1157555957258895398) (lf 12685058221) (lf 12685058221)) (node (lf 14564384981) (lf 10335371290) (lf 14564384981) (lf 14564384981))) (node (node (lf 10478164998020239958042) (lf 8523800687) (lf 671814) (lf 10478164998020239958042)) (node (lf 8781505959783715651750) (lf 3187075) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 2105505) (lf 17248878696) (lf 2105505) (lf 2105505)) (node (lf 14967070935) (lf 9002776810074652622884) (lf 14967070935) (lf 14967070935))) (node (node (lf 29140078370853) (lf 3473693) (lf 29140078370853) (lf 29140078370853)) (node (lf 1515701) (lf 9298086856935755857978) (lf 1515701) (lf 1515701)) (node (lf 1486246156383649867) (lf 76970512121868) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1908841) (lf 1107975676206137380) (lf 1908841) (lf 1908841)))) (node (node (node (lf 112161729937549) (lf 132507192074417) (lf 9076897053841562697766) (lf 112161729937549)) (node (lf 15637815465) (lf 3227975) (lf 15637815465) (lf 15637815465)) (node (lf 3959775259) (lf 141296774201358) (lf 3959775259) (lf 3959775259)) (node (lf 7583965201) (lf 9530032142) (lf 7583965201) (lf 7583965201))) (node (node (lf 1736860) (lf 2039929) (lf 1098971775352061994) (lf 1736860)) (node (lf 61026049810471) (lf 3260771) (lf 61026049810471) (lf 61026049810471)) (node (lf 12819325087) (lf 141298653249578) (lf 12819325087) (lf 12819325087)) (node (lf 6107586635) (lf 135250265948186) (lf 6107586635) (lf 6107586635))) (node (node (lf 103914386186381) (lf 2105599) (lf 134148203888714) (lf 103914386186381)) (node (lf 3288719401) (lf 119858310889516) (lf 3288719401) (lf 3288719401)) (node (lf 178126521434181) (lf 1157560360137310318) (lf 178126521434181) (lf 178126521434181)) (node (lf 1827037) (lf 11006410788) (lf 1827037) (lf 1827037))) (node (node (lf 12080971941) (lf 3211559) (lf 12080971941) (lf 12080971941)) (node (lf 1482917) (lf 9371909862027747311674) (lf 1482917) (lf 1482917)) (node (lf 42336231399437) (lf 9395912716) (lf 42336231399437) (lf 42336231399437)) (node (lf 909419) (lf 9003083054849314373668) (lf 909419) (lf 909419)))) (node (node (node (lf 95668115996815) (lf 974963) (lf 11409063978) (lf 95668115996815)) (node (lf 1342130966965370923) (lf 3195211) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 12819325083) (lf 1157555956453589018) (lf 12819325083) (lf 12819325083)) (node (lf 6107619411) (lf 134149948997646) (lf 6107619411) (lf 6107619411))) (node (node (lf 1753246) (lf 8523849843) (lf 573508) (lf 1753246)) (node (lf 131403519221931) (lf 3285391) (lf 131403519221931) (lf 131403519221931)) (node (lf 1564857) (lf 17247584326) (lf 1564857) (lf 1564857)) (node (lf 14765744282) (lf 747687703600218148) (lf 14765744282) (lf 14765744282))) (node (node (lf 10671579279) (lf 3252619) (lf 16509747282) (lf 10671579279)) (node (lf 11879686313) (lf 139654083887216) (lf 11879686313) (lf 11879686313)) (node (lf 179225630408775) (lf 90169349013516) (lf 179225630408775) (lf 179225630408775)) (node (lf 1810649) (lf 90165457010724) (lf 1810649) (lf 1810649))) (node (node (lf 161631296618535) (lf 3326247) (lf 161631296618535) (lf 161631296618535)) (node (lf 1515703) (lf 9298122896727891165262) (lf 1515703) (lf 1515703)) (node (lf 44535523139655) (lf 6125057700878335901710) (lf 44535523139655) (lf 44535523139655)) (node (lf 876587) (lf 93469628776486) (lf 876587) (lf 876587))))) (node (node (node (node (lf 13423149200) (lf 69826438094895) (lf 1071947978161815590) (lf 13423149200)) (node (lf 12215238823) (lf 3326251) (lf 12215238823) (lf 12215238823)) (node (lf 2023607) (lf 9371927891819419615318) (lf 2023607) (lf 2023607)) (node (lf 61028197523471) (lf 765690006542303246) (lf 61028197523471) (lf 61028197523471))) (node (node (lf 9731956877) (lf 66528440148023) (lf 11409080362) (lf 9731956877)) (node (lf 1417261) (lf 3293523) (lf 1417261) (lf 1417261)) (node (lf 12685107381) (lf 141298384846886) (lf 12685107381) (lf 12685107381)) (node (lf 65426781003847) (lf 84667898839066) (lf 65426781003847) (lf 65426781003847))) (node (node (lf 102265185861787) (lf 8523571259) (lf 16509747268) (lf 102265185861787)) (node (lf 131404458746027) (lf 3252619) (lf 131404458746027) (lf 131404458746027)) (node (lf 1515697) (lf 141303216980042) (lf 1515697) (lf 1515697)) (node (lf 14832853149) (lf 765702101572861988) (lf 14832853149) (lf 14832853149))) (node (node (lf 1319071) (lf 3293455) (lf 1319071) (lf 1319071)) (node (lf 1523892) (lf 9298086850338686091310) (lf 1523892) (lf 1523892)) (node (lf 15638077641) (lf 765688907164893196) (lf 15638077641) (lf 15638077641)) (node (lf 2105553) (lf 1044925280483426340) (lf 2105553) (lf 2105553)))) (node (node (node (lf 1207006484530167821) (lf 131957436039342) (lf 11140677670) (lf 1207006484530167821)) (node (lf 10920940896786848227366) (lf 3293509) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 12416622761) (lf 17248124940) (lf 12416622761) (lf 12416622761)) (node (lf 130855844044942) (lf 9076563774274997141518) (lf 130855844044942) (lf 130855844044942))) (node (node (lf 7674638256168252850316) (lf 139654621749430) (lf 1098971775351996458) (lf 7674638256168252850316)) (node (lf 846773498580074636) (lf 3162467) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 4228341807) (lf 1107976775717404705) (lf 4228341807) (lf 4228341807)) (node (lf 14564384969) (lf 10335436826) (lf 14564384969) (lf 14564384969))) (node (node (lf 10537361549) (lf 1153061708849987774) (lf 134148203888710) (lf 10537361549)) (node (lf 8781442908838841073806) (lf 3219847) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 9445588753034933305504) (lf 17248927854) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587351) (lf 9076563786369625047076) (lf 17114587351) (lf 17114587351))) (node (node (lf 160531650773029) (lf 3178789) (lf 160531650773029) (lf 160531650773029)) (node (lf 16443187381) (lf 9371873833230728282170) (lf 16443187381) (lf 16443187381)) (node (lf 1486246157188956235) (lf 76971317444620) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 136355549880520) (lf 130852890460196) (lf 136355549880520) (lf 136355549880520)))) (node (node (node (lf 112161730035853) (lf 7986913395) (lf 93463186538538) (lf 112161730035853)) (node (lf 1400875) (lf 3293511) (lf 1400875) (lf 1400875)) (node (lf 12685107371) (lf 1157555955648282638) (lf 12685107371) (lf 12685107371)) (node (lf 14027432081) (lf 1098956382189174798) (lf 14027432081) (lf 14027432081))) (node (node (lf 1736884) (lf 66528440393833) (lf 1107978974741020714) (lf 1736884)) (node (lf 61026049810447) (lf 3309923) (lf 61026049810447) (lf 61026049810447)) (node (lf 17114325179) (lf 17248370730) (lf 17114325179) (lf 17114325179)) (node (lf 6107586587) (lf 747687702660694052) (lf 6107586587) (lf 6107586587))) (node (node (lf 12684861581) (lf 2105597) (lf 135247849734218) (lf 12684861581)) (node (lf 7583703087) (lf 113261375242286) (lf 7583703087) (lf 7583703087)) (node (lf 178126521466949) (lf 78074720927756) (lf 178126521466949) (lf 178126521466949)) (node (lf 1827025) (lf 1071946878650187812) (lf 1827025) (lf 1827025))) (node (node (lf 12081004709) (lf 3227943) (lf 12081004709) (lf 12081004709)) (node (lf 16443154597) (lf 9298276015816687157320) (lf 16443154597) (lf 16443154597)) (node (lf 12249052440094493409292) (lf 1107962482066604044) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 7449960523) (lf 9076870031144286797860) (lf 7449960523) (lf 7449960523)))) (node (node (node (lf 113260302041231) (lf 7986896979) (lf 1071950177185071146) (lf 113260302041231)) (node (lf 102266259734699) (lf 3244363) (lf 102266259734699) (lf 102266259734699)) (node (lf 12550758555) (lf 17248321572) (lf 12550758555) (lf 12550758555)) (node (lf 12470512453668972429395) (lf 738675006787321882) (lf 12470512453668972429395) (lf 12470512453668972429395))) (node (node (lf 1753270) (lf 8523849819) (lf 130849266286660) (lf 1753270)) (node (lf 97318524477583) (lf 3482023) (lf 97318524477583) (lf 97318524477583)) (node (lf 1564849) (lf 2105414) (lf 1564849) (lf 1564849)) (node (lf 14899962010) (lf 8560036937906308562980) (lf 14899962010) (lf 14899962010))) (node (node (lf 122606218076303) (lf 3318163) (lf 1108016358136594514) (lf 122606218076303)) (node (lf 11879686289) (lf 139654889193596) (lf 11879686289) (lf 11879686289)) (node (lf 179226167279687) (lf 747674508521160716) (lf 179226167279687) (lf 179226167279687)) (node (lf 2105565) (lf 1044925280483360804) (lf 2105565) (lf 2105565))) (node (node (lf 161631833489447) (lf 3424553) (lf 161631833489447) (lf 161631833489447)) (node (lf 16577405111) (lf 9371909873022863589454) (lf 16577405111) (lf 16577405111)) (node (lf 52232104534087) (lf 738668409180684302) (lf 52232104534087) (lf 52232104534087)) (node (lf 7181262891) (lf 9076563787469136674854) (lf 7181262891) (lf 7181262891))))))
set_option maxRecDepth 524288 in
private def p10016 : Prog := (q (q (ReplayFast.packedGroup 6 0x78c1a6801504ae000200ac24100f201041a2825b04aa079c0ec814b0282063406582110276052405c8063067100060208145029602b40f1834504b6079c0ef801900fa04ec0008179002a08f418f82e305c20b6c17280d704060654109826b004901f612081e3016207bc03e834c83df090403c814b00820504066825b04aa05ec105400184b609640f8800103dd02e603c80b900fb01f419f4149868a052417f831684af096c12c809303e1090609d8499065504ee0f1834c8173025c09d80b8847f06e408a848a847b0cec0ba830e846f11f4138422d890601c2112c17508d50816027801680370274133801a83c708941a282cb06a208f40f181e703da05a41128351068a010419b82cb04b2095c12a81a5045a0d4c11b82f9040a0bda11ec21900820cdc0ff8269067d02e605c8316840b08f411f824103f6096c12a82b7057211c40bd8261040a027423f834e85970cfc0b2833a83a7074c15742c7842e037a161c0fb01d6039215fc21b0346067a102c283053e0274102817085170a2c0aa416d830207dc244816c829306140c0831480c701040a58149028a050403182bf06260c8405c807c857f0b9c09dc0b7016a0c42031c13b00c60b9a15bc23d047e1202137c0a904dd04ae0e5812b00b108a611a8228856706040b642b1825a03640a74279857a09e2155c18302d90aa60d3815e854703dc072427f816609fc143425188e2037c14f828f04a10a860cd815684cf099c1424289830205820adc18102b509fe089847484eb02cc040426988e6057a132c47101660a0c04c425182ae066c0b7424f80ba0072124c237055a0b14114424581f60c22121c09b0226039c07580728477013c01c4177838605da031c04104d10136031804c844f0aa413241eb857e0a8a0e9c2cd0585037e15b81ea80cb0aac0e9402580ca0092035c06b01bd01a603582de805f01ac017405980d20162103c25904750186033806083af0954128419184aa093a09dc0410669023e047813b05120b2c13f4015804e00520c7c08d00fd062e0fd81fd0859034e0fd81a7036a11ea068c19103ae063a067c0cf027e034a061c1a505dd010619f83290082090c0ef81d90376079c18d818b03c606a412b825501860c1c0fa82270302081c08f82fb0606091406881ea844f0d240d3834281a30ac416782750492034410382fb040a060404082270691092615982c705a20adc15482a103ea044c08f82fb0492093423083488487077c0ec81bb03c606a418d830105d6047c121426f84de01ba157c2af03d5053608f80a48187077c0ec81bb03c606a418c832703020bca020c1e303b206a40a68103010e01040618491063b047c074430783be07640dd825505e60bac0c0811f06920bec126830684a701fc07d80e484870c6c18e40d1829605040684207840e090c129432984b20954249425384ae0954129432582ca0c8e0d1815484cf0aa4133431b83ce095412d820b03b20834064818c859307ec0b842bd857a0b22180c30106a90c6618d833285ff0c6417f834081730c8c05980b906710c8e196832286370c940d38328850305841498280863306140c3833c861303d407243018682069c1a542ff83060d1a17ec07304df07ac24a826e81a3029402580d085f70bec24b831a85f706dc0da831885eb047c025422784b20954126822706110916122823d06010bce12b825505fa0bfc11f82fa85d7095c12a82eb04860bd411f82f2893707d410e824d04b9121e145815685e307ec0dc817085d7095c12a82eb05e10976124825d05a111fe0588210860b0a5c0b042ef80ba0102176c10701d10ad615a81ea85d3121c03f42e783fe095c12a82e905ce090411f847e8047017401142bb859e0aea14cc29901010bae1828241060d0b76243808085730ae40f542ad856207aa121c24704860ab2025c05d0095094e103830304820c02103c25704aa0bac177823f05d9054e0b28152840b081c10282dc81bf037c0174135820203a409a803a8427094c10942df833200ba0bbc151032605da160c0f509350ab612a825705bd09ae16082ad04d5127607c80e685bb095412d82dc865b02dc1964269864a0cd405a834084c7098c13442c5859e0b1224dc10301c9126612d8259012207c216dc25505b511ce23981ea88d707ac235816c892f06e41a1446f88de026a147c2a9051d0a2e0f5828b092b0b34157431f866e0c3c054831e8927041c117404980ba0122248c14103b20182247c069025604c40a7432186420c8c0a7429785520a5a246c1a500810a1e059809c84c30984143448b83fe11fe0b8847f0139122623c815c84fb098413e429984fa0584130829880fb096c12c81ef03e2058c044815d00fa0a5c154827a890312040f5429f858e0a7a18ec31d00620d2a139c26104e50a9e15482a6854b0af4152448783d609d416782b0890b02340384483859a09ba12fc25f02dd11ae235829e8043009c0104481856e11f40b8447f850a11f615482a084bf0a840f5825f056d11d623a80e888f705c40b0847985260a7214dc16f02ae0a6c23bc2cd051511d607d8080844b096412b80f9044911ce1588293859e0a4a236c1eb08da0272141c2c7050511a6234809c84bb0974238c2b303d511be0f5846d850611ae16382b288d30204233c28108cb0b3c13a4463816a0202230c18102e1) (ReplayFast.packedGroup 6 0xa540d2813501fa056c031816300b6073a002c1990206014400e803f00760a1c0d480b302920784103800481bb017412c81110075006e1e883c703560eec06e810705da044c00d837f04ea041c0e840dd84ea06ac1dd83e5034e03741bf805d007603ec0df827908c506ae0fc810300a202441f281ab07bd05c60da815907e90276141829f02e206cc0258113013a02d40da83bc8397047412041c783960f3a0dfc1a7037d071601880ed0741067601883ac833300c403d419582ea09420c9c1750029026e054809a800b077400240d5838a071c06a418f83f607d20a8c1750445043e10f8150820b045c08240db81b6043a08ac1b9022a126a0c2c471055e0a0c241821282ef069407d82ee8223069407d81108283013c06a4111830202d414c410d855a1204149819d02c1038614e8163034a119407040af842a02ba038c0fb01d2039408980eb00e211b2079c1a502c60382077c201030e033c06882d681c300240cc803e813b07fc04e40658326019206ec187060a037202dc0950011006e0fc8187042e016c00d40dd850a09ec0fc827e818b032405040a5855a0abc2328483031d000600080a4817b03bc0704087818a0ae203ec1fb0572098415682bb016e01f412a818502ed00be07d802e80f7065403d83af075a021c0fd81b504420bb4086811304960972043c2a9032901ee1d183af00f60652042c1b502b101ee1d6807b03f602140da8221076605641d440858472080c176808701e603bc08d80bd00c6021406e80a080f70eb403d8221076607ec10182ed020e03ac0938111045e08d40a0407b8472080c176810700f5056606f828f054e0c8c2408159057d01ee0798111045d01c603d8070810f0bb40838086821b080c083810d0465072e0c080d281070b14041419587460ed40ca83ae835b12140758210832b0eb40d683a902a307ec15a82a5036a069c14d819f02a200520a9c17502a5020e114808282bf02340f5815281070a4c232815f03b201fa02fc1a70105007e02f801e8283068c0e9413b827602840a0813f015d04ce0ca814a818b09f40e540bb817603140008133014506ae0b2829a821b0434117418f8356063a0e1c2af0572120c13e81c281e303c40f44217830e0a0403e42138152090a087c10f026507c608780e4820b046c07f806281c303f407240bf8432116a042c21503e1020e10b8248802b07ec00a407d83f2095a017c21d04c50016002802f01c201f2028c213020a021200ec10300ba09b402380e9023a018c04180bf01c20072023c0510232011a104c3e9043e086c1f982a907e107ae1488273051a11940e1c07f03570b0c0384011809e00420bbc247041101960e181ab00ca07ac0bb41cf876e0efc0b283b8826f040c09b4195853a0a4c144413781ca021604280e8810f08c41178137039d02160428087032a04ca07ac04f006500b607a802c80cf07ec0c18066855303e4101426781f203920b3c0f901ce039408980fb02cd08f610c82210889016e02d848c810702fc041415d830605720dbc0a9036d088e0fd823c833303ec13341698012000c0cc816883a7074c11142a381ce01dc000407580ea0a8a099c1270266018a00ac2210029019e11080668537087c23982a883a3017401d41a983a206a2143c1d1007509d601883a0829b01740234139885a05d420e40ed863a082c08f814d01da028c09c800084b3017401e41f3815201ca0d6c22104b102ce0d681a880cf06d4240401b8166006a016c067005901d60338074817b019c05e41e580ce07ca03ec06700f9035e03380d68277019c09d400180ce0002031c06700c5076e0d1829a82df06d40b741b181f600ea033c1b103ca076c03381a9007907560ff84688397098413f416782ce0a1a0d8c067036106de0ff80988363041c01d416788ce09d2088c1370241021604280db010d04360d8811080c301841d281b7089101860da81b9074d016603081d500b103de06d800280eb03dc03a40ff81fe03b407240b981ca039c08680b8818f00cc01b81cb00b100b603a80e4801700b404a8167001502f606380bc8467041c119426d81fa00ea04fc11f013d064608d819080eb01d4073418d82ea05ba049c0930319001e0138006817b02f40314091812202120fac1f507c509ae13c81be84c707d41314267811201fa12bc0b70139075e1108256839f073c0eb4263856a0af40df425b843a115a12cc21d0761095e10e843684ab07dc0c2848081ab009c009404180820082047c0d5011d06be0d7800884a7094c1574069800601a4004425388ee054a126c0270021081e0278034825b04b405641118222081a120c13901d108f60dc825e845702e40194213820a03920b8c1ff02e1084615c827d04a5082e08f80e683e7045c06b41bf843a07ca0dec1bf03aa06f2101c10701c907ce126822a83df088417e41e98232039a0f3c0a900dd078e0b2826883bf0324052410b83f2037a06bc0c50176018a03bc0e7021603a203ac13100ee035c03a41d982c602240f94195821e042c042418d81ea01d20a7c0e5024e03a203ec009000606bc0cc807c829707dc1594149835e06a20a2c1d100c1050605281290141035e08680d68277029405080d781ba04a4031400180020ac205cc001091d01f600081e880c700040a7404182f6057200cc26304d900560da825e8003)) (q (ReplayFast.packedGroup 6 0x9cc01f408d826e0234063819908210236046841081330154209408d8826086c205840f036a007404c8031070a01ec046840f081606040bd80230192101a02ac17500a901960328160814b00041b2408584360212051c22d0091019e0ba80668143103c04dc0210845019623c82c880ab068c10d8054807f00fc032400d807e003204cc03f01ad021601f8084812f00fc04d4091807e0652046c03f0219022e01f828a80bf00fc02f4087807e070a03bc03f04dd01c601f818c80cf00fc129405b807e078a02ac03f090d014e01f825e809f00fc15c4049807e0aba020c03f08e100ee01f8098800300b40004035835e05a2015c03f04d1009e01f82e8803f02ec0f280e680230b64169806d05a9001e01f82dc8003001c00080270075000600880e901ce040400f80010145007e003807b006200d400f4011803e00ac0088035807e0102015c11b022e018c01580ab01ee028200fc00700f600c400cc137082100460cc8007800e0044009c137081d004609b8007080a00fc0038137002203b407a80f90026104c0b98052802304dc2088007807e007c03380ed000e004400c838b07120e341c3810f04060e3a00cc0ed003200d401f80ed0083001c2194035807e03b40728035000e030c01cc10b0552075a01ac03f01f6001c214842304420294156842b020e10c40d38082803300fc003842680230064076804f0022004c01a81970165006607580ed003e019c00c803f000e029c020804900e608dc01c4049807e07bc1c64041807e07bc214401f808203b409b81cb00aa051c06580cd003e01240e5813701da051c065807700b6036c05c4055839603b409b80710196018c08c805505460932038c02b01b2004202bc03f01bd0136156803f83f6114c0268198807704f407e803f028a00ea026c0ed0315009e01380fd03e2000a023c1a501dd010e04480eb012201a201cc11f05561092017c21f04361052012c421004307f40034017815e083a003c02f000e008401280470086005c04b803104ce03e424e8131022600e423781a1014e121c0b9820500f50106013824e807308ec0208038808f001c22640178086011c22584490062068c1d68487009e05cc00b80a704ca05041c940478086011c2278031002a0eac0b98205014e09940a08396808f010c22680310346121c0b98087072a05041d4404380fa0dc2020c05702410096016800707b500860038021043a0884154845080430884088401982e6004a007c221008d003614282710425001e046800d0032001c0074013809e0814009802b0081003e00780198442040c154825a800f021c03880070731003e03e8372801b00bc04680b504ce03ec24e811303aa02c407c8167001e003400c8031021a05ec010835701ea0dea010c02100460d6200cc0bf000e0e6a007c221016a0aa410e845c801b0abc24184710506037c23e8227015209bc1128175001a003c0c6809b00e6022c0be8025008607040928019009902d605a80d5010e0e6c00e839c81ab02d406a8071000d035605f8195003a0de205fc07d06e902d611080be80e30abc2418070815b08841cd408d805a00bc04680ad07c200b41f4803107421274089819508de00541ae80a702e60812056c02d005e0f8401683e9003a0fc2046c02d041100be0178391010e00bc1c881670479019604681ac805f0524017843c808302b4096812901cd00be2218127008211040d38031075a019421f80b5005e020602e81b080cb00c41d680970096074408c811d01fa018c014814c8083110c0938221012e0194040804101d10196110844701a600c40bd807b004602c4069817f034e06d415c80df002a0a6c13082a7033e06dc186830b00c9007e0de80d5003e06ea093c0970406041c17681270269020607d80068083053c09a4007855a0ba414984650112020400380b102c601020a6c12100c603041274135826a07440904149805a0f5208fc1fb02dd007e0138189003d014e0da81da8097012c02e814d00a606ec0e6803c822b10640c0841e81e703cc0ae41118432113a081c221020501660d081a5006a016401e40a5811a0884052410b8442086421a41038432115200ec1fb0039019e1c183db07d2019c1f040ef820e00fa071c0ed033103760e283e881af060c24040d181f6038a067c1370781031e07c820a813f02c4053809e8187060c08640b783060bc2059c1c902f102760ba843c8123050c0634085858e0564147810d02d60a8203ec1fd0309001600283d880b7009c0014051843a1162023c21d06ed00be1358080803705d40b6400587de0fa4002818f006201ec110801b021a047c17683e5034e00ba00dc11f02f6006c02e802300ee011c06b402f823e00bc074401b8302061c1bf4005800a0f2c00d83eb00a2086c10f83f505520fda028c1ff07ae01441fb820301f205c2028c10f07ad006e1f18005800a0f2400d839f00a20ef405a83dd030208fa028c0050792006c1cf805107da04541ee401b800a0f241e9801b00b60ef405a807d01de0e0203ec181013a0a5413b828902ee118a02dc10300a202441f683e7043a0594085807d052e0e04061815a80370f74002c01b000a0f140fb81c7040603e41e6801d84420212002c199003600140c0801d01a2033c02d80b505ad016e1be80b701dd00760c0805d01ba027412c80470076) (q (ReplayFast.packedGroup 5 0x4ec0014007811a001c11080ed075e02b4004825b016e060c0dc829d00ca0a4c23280f28013001c11080ed075e02b41548103030606e40238064800f013c13e80490906015c1478007011a0004009801701460224004806902c604fc0a1815500b200aa003c04909060234003820a8017002c0168015078d002e2198137001e00e4005801d003210bc0d1808b02c600240448086801704dc0078039006201ec00080f904ce127405e803f01e20404031801b0832106c0da800b012a000c019802900d60114008401b84ce03ec07c8137001e009c0448009006e058c0d0808a8033015420c401781d601b401b803300fe04ac068401380e6010c037400f801e00041b1400f801e02341fe400f80fa0884208400d801a04dc205400d8042003c0068425044200040098091082d004e0068367026e00841b0400f8026026c006c001001a11341b880ed00c20884020829f00e20672006c439087608840254005800a02340078019026e003420683fb0772087c000807d06c1003600b8019026e0014207800f011a006c10f83ff07860294204800d02a5006e00b8019026e0014207800f0036029402b828f02a6102200dc137011a00040f6803100f6023c1af805d07f20edc01e8077011200d200cc017001e0014160801900ea00bc2098057051e006c04683250049006e03a8413048a017a00cc0050582103c00780010035005e09b8005081e005c000800f0036008c05280190811008e03a8413010a024c201401b86c2100400cc0750131005e000800f000a04dc2078017081a0d8410f840102ea02a40294017800a04dc207808d001e005c1ff83c306620cbc052840902ea027c01d4017826e003c002840f021e1012007c019000b00840118005002a10a2002c0230886114c0028451000208741b7817502a2014c1d781b305e90016229802d001e00141f68001002e08741ad806707cd003e016804d0002003c0ba815f00a2005c0ba821d0036117a00bc0c503be03240948017014e06240c8401b803604cc070814a809b000407683af02a20dd2025c00106da06d404e80528047025c071821f004201e4011804b0142069c02d804d0856066404080828097008400a4023804210640108417004200c403d80d302f6045402a8023009602f413380f9018208aa04bc02101c60054218400d851e0032047c1a700b50096012840880770a1413881e703e6025c01d8109024604bc04740a9836a103a04fc28f08fa055c0cd8070802b10cc00083690272005202ac433003b000420e809f00aa00741b3409f83260daa01dc0a90075001e18e80eb01f601cc04f8006814f02bc106403f809e) (ReplayFast.packedGroup 1 0x1026e003c01680cf00030084000819901da002a000c443001600b406e800d000e00141768001005a03fc082801f0052))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10016 : (runProg 5 (evenMask 217) (s10016,get4 s10016 0) p10016).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 58] [63] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  intro h9 h50 h51 h54 h61 h68 h69 h74 h75 h89 h118 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have u67 := (R u75 (R u68 (R u65 Z116 65) 68) 75)
  have u4 := (R u68 Z141 68)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u76 := (R u75 (R u74 (R u68 Z593 68) 74) 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u61 Z3105 61)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u81 81)
  have u98 := (R u113 (R u97 (R u65 Z1695 65) 97) 113)
  have u99 := (R u113 (R u97 (R u65 Z1701 65) 97) 113)
  have u101 := (R u113 (R u97 (R u65 Z1704 65) 97) 113)
  have u105 := (R u113 (R u97 (R u65 Z1705 65) 97) 113)
  have u114 := (R u113 (R u97 Z2509 97) 113)
  have u115 := (R u113 (R u97 Z2513 97) 113)
  have u117 := (R u113 (R u97 Z2516 97) 113)
  have good : Claims4 f s10016 := ⟨⟨⟨⟨⟨(R u68 Z186 68),Z2787,(R (R Z7588 u98 98) u99 99),(R u68 Z186 68)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z3519,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u89 (R u75 Z1398 75) 89),Z5830,(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,⟨Z1989,(R Z7088 u105 105),Z1989,Z1989⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R u61 (R u49 Z2910 49) 61),(R Z7650 u98 98),(R (R Z349 u67 67) u69 69)⟩,⟨(R (R (R Z1091 u69 69) u81 81) u117 117),Z3668,(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,⟨(R Z1516 u125 125),Z6402,(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨Z2136,(R (R Z7406 u54 54) u118 118),Z2136,Z2136⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),(R u61 Z3109 61),(R (R Z7746 u98 98) u101 101),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨Z1184,Z3831,Z1184,Z1184⟩,⟨(R u96 Z1647 96),(R Z6588 u99 99),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2352 48),(R (R Z7496 u54 54) u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩⟩,⟨⟨Z774,Z3328,Z774,Z774⟩,⟨(R u96 Z1244 96),Z4804,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6962 u99 99),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2481 112),(R (R (R Z7541 u54 54) u101 101) u118 118),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩⟩,⟨⟨⟨(R (R u68 (R (R Z191 u66 66) u67 67) 68) u76 76),(R Z2813 u51 51),(R Z7595 u98 98),(R (R u68 (R (R Z191 u66 66) u67 67) 68) u76 76)⟩,⟨Z989,Z3616,Z989,Z989⟩,⟨(R u32 Z1424 32),Z5867,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2023,(R Z7109 u99 99),Z2023,Z2023⟩⟩,⟨⟨(R u68 Z385 68),(R Z3023 u51 51),(R (R Z7660 u101 101) u105 105),(R u68 Z385 68)⟩,⟨Z1101,Z3756,Z1101,Z1101⟩,⟨(R u96 Z1547 96),(R Z6424 u105 105),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R (R Z2236 u99 99) u105 105),(R (R (R Z7456 u54 54) u99 99) u118 118),(R (R Z2236 u99 99) u105 105),(R (R Z2236 u99 99) u105 105)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R u61 Z3131 61),(R (R (R Z7769 u99 99) u101 101) u105 105),(R (R Z666 u69 69) u73 73)⟩,⟨Z1190,Z3855,Z1190,Z1190⟩,⟨(R u96 Z1654 96),(R Z6624 u101 101),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2385 112),(R Z7505 u105 105),(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z3395,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5565,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R (R Z1865 u98 98) u99 99),(R (R Z6977 u54 54) u118 118),(R (R Z1865 u98 98) u99 99),(R (R Z1865 u98 98) u99 99)⟩,⟨(R u112 Z2487 112),(R (R (R Z7547 u54 54) u105 105) u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z2838 u115 115),(R (R (R Z7613 u54 54) u105 105) u118 118),(R (R Z294 u66 66) u69 69)⟩,⟨(R u68 Z1025 68),Z3641,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u96 Z1452 96),Z6120,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R (R Z2029 u99 99) u101 101),(R (R (R Z7132 u54 54) u98 98) u118 118),(R (R Z2029 u99 99) u101 101),(R (R Z2029 u99 99) u101 101)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),(R (R Z3049 u115 115) u121 121),(R Z7665 u101 101),(R u9 (R u1 Z424 1) 9)⟩,⟨Z1148,Z3767,Z1148,Z1148⟩,⟨(R u96 Z1599 96),Z6443,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2274 112),(R Z7472 u105 105),(R u112 Z2274 112),(R u112 Z2274 112)⟩⟩,⟨⟨(R u74 Z703 74),(R Z3261 u125 125),(R (R Z7780 u99 99) u105 105),(R u74 Z703 74)⟩,⟨Z1199,Z3869,Z1199,Z1199⟩,⟨Z1723,(R (R Z6680 u54 54) u118 118),Z1723,Z1723⟩,⟨(R u112 Z2434 112),(R (R Z7523 u98 98) u101 101),(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z3495,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u89 (R u74 Z1339 74) 89),Z5738,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R (R Z7004 u54 54) u99 99) u118 118),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R (R Z2676 u114 114) u115 115),(R (R Z7558 u54 54) u118 118),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩⟩⟩,⟨⟨⟨Z300,(R u61 (R u49 Z2898 49) 61),(R (R Z7644 u98 98) u101 101),Z300⟩,⟨(R (R Z1065 u5 5) u17 17),Z3651,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R u89 Z1498 89),(R Z6320 u101 101),(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u112 Z2074 112),(R (R (R Z7147 u54 54) u101 101) u118 118),(R u112 Z2074 112),(R u112 Z2074 112)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z3080,(R (R (R Z7733 u98 98) u99 99) u101 101),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z1167,Z3774,Z1167,Z1167⟩,⟨(R u96 Z1603 96),Z6480,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u61 Z2315 61),(R Z7492 u99 99),(R u61 Z2315 61),(R u61 Z2315 61)⟩⟩,⟨⟨Z721,(R u112 (R u96 Z3309 96) 112),(R Z7821 u105 105),Z721⟩,⟨(R u96 Z1229 96),(R u97 Z4452 97),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1770,(R (R Z6941 u54 54) u118 118),Z1770,Z1770⟩,⟨(R u112 Z2475 112),(R (R Z7532 u99 99) u105 105),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z936,Z3503,Z936,Z936⟩,⟨(R u89 (R u74 Z1343 74) 89),Z5787,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨(R (R (R Z1971 u98 98) u101 101) u118 118),(R (R Z7028 u54 54) u118 118),(R (R (R Z1971 u98 98) u101 101) u118 118),(R (R (R Z1971 u98 98) u101 101) u118 118)⟩,⟨(R u49 Z2694 49),(R Z7568 u98 98),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u68 (R (R Z188 u66 66) u67 67) 68) u76 76),Z2796,(R Z7591 u98 98),(R (R u68 (R (R Z188 u66 66) u67 67) 68) u76 76)⟩,⟨(R (R Z983 u67 67) u81 81),Z3521,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u89 (R u75 Z1400 75) 89),Z5831,(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,⟨Z1990,(R (R Z7090 u54 54) u118 118),Z1990,Z1990⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R Z2970 u50 50),(R (R Z7652 u99 99) u101 101),(R (R Z352 u67 67) u69 69)⟩,⟨(R (R (R Z1093 u69 69) u81 81) u117 117),Z3675,(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,⟨(R u32 Z1520 32),Z6404,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2144,(R (R (R Z7448 u54 54) u98 98) u118 118),Z2144,Z2144⟩⟩,⟨⟨(R u9 Z624 9),(R u61 Z3115 61),(R (R (R (R Z7749 u54 54) u98 98) u105 105) u118 118),(R u9 Z624 9)⟩,⟨Z1186,Z3842,Z1186,Z1186⟩,⟨(R u96 Z1649 96),(R (R Z6604 u101 101) u105 105),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2359 48),Z7499,(R u48 Z2359 48),(R u48 Z2359 48)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z3335,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5422,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z1818,(R (R Z6966 u54 54) u118 118),Z1818,Z1818⟩,⟨(R u112 Z2482 112),(R Z7542 u101 101),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u76 76),(R (R Z2834 u115 115) u117 117),(R (R (R Z7600 u54 54) u99 99) u118 118),(R (R u68 (R Z193 u66 66) 68) u76 76)⟩,⟨Z990,Z3632,Z990,Z990⟩,⟨(R u96 Z1440 96),(R Z6061 u98 98),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R (R Z2024 u99 99) u101 101),(R Z7110 u101 101),(R (R Z2024 u99 99) u101 101),(R (R Z2024 u99 99) u101 101)⟩⟩,⟨⟨(R u68 Z391 68),(R Z3025 u51 51),(R Z7661 u101 101),(R u68 Z391 68)⟩,⟨Z1124,Z3761,Z1124,Z1124⟩,⟨(R u96 Z1548 96),(R (R Z6432 u54 54) u118 118),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2253 48),(R Z7458 u99 99),(R u48 Z2253 48),(R u48 Z2253 48)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z3211,(R (R Z7773 u99 99) u101 101),(R (R Z670 u69 69) u73 73)⟩,⟨Z1195,Z3861,Z1195,Z1195⟩,⟨(R u96 Z1656 96),(R Z6640 u105 105),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2387 112),Z7508,(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z3397,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1307,Z5727,Z1307,Z1307⟩,⟨Z1873,Z6979,Z1873,Z1873⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R Z7548 u105 105),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z2865,(R (R Z7624 u54 54) u118 118),(R (R Z295 u66 66) u69 69)⟩,⟨(R u68 Z1031 68),Z3644,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1466,Z6124,Z1466,Z1466⟩,⟨(R u48 Z2041 48),(R (R Z7137 u99 99) u101 101),(R u48 Z2041 48),(R u48 Z2041 48)⟩⟩,⟨⟨(R (R u74 (R (R Z506 u66 66) u73 73) 74) u76 76),(R (R Z3051 u115 115) u121 121),(R (R (R Z7668 u54 54) u105 105) u118 118),(R (R u74 (R (R Z506 u66 66) u73 73) 74) u76 76)⟩,⟨Z1160,Z3769,Z1160,Z1160⟩,⟨(R u96 Z1600 96),Z6444,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2295,(R (R Z7480 u54 54) u118 118),Z2295,Z2295⟩⟩,⟨⟨(R u74 Z704 74),(R u48 (R u32 Z3284 32) 48),(R (R (R (R Z7798 u54 54) u101 101) u105 105) u118 118),(R u74 Z704 74)⟩,⟨Z1200,(R u97 Z4296 97),Z1200,Z1200⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z6684 u54 54) u118 118),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2471 48),(R (R Z7524 u98 98) u105 105),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z3496,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u89 Z1340 89),Z5741,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z1924,(R (R (R Z7011 u54 54) u101 101) u118 118),Z1924,Z1924⟩,⟨(R (R Z2678 u114 114) u115 115),(R (R Z7559 u54 54) u118 118),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R u49 Z2901 49),(R Z7646 u98 98),(R (R Z326 u3 3) u5 5)⟩,⟨(R (R Z1067 u5 5) u17 17),Z3661,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R u89 Z1503 89),(R Z6324 u105 105),(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u9 Z2090 9),(R (R (R Z7153 u54 54) u105 105) u118 118),(R u9 Z2090 9),(R u9 Z2090 9)⟩⟩,⟨⟨(R (R u75 (R (R Z559 u67 67) u73 73) 75) u76 76),Z3104,(R (R (R Z7734 u98 98) u99 99) u105 105),(R (R u75 (R (R Z559 u67 67) u73 73) 75) u76 76)⟩,⟨Z1177,Z3820,Z1177,Z1177⟩,⟨(R u32 Z1642 32),(R (R (R Z6552 u54 54) u98 98) u118 118),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R (R (R Z2342 u101 101) u105 105) u125 125),(R Z7493 u101 101),(R (R (R Z2342 u101 101) u105 105) u125 125),(R (R (R Z2342 u101 101) u105 105) u125 125)⟩⟩,⟨⟨Z724,(R u112 (R u96 Z3310 96) 112),(R (R (R Z7824 u54 54) u105 105) u118 118),Z724⟩,⟨(R u96 Z1232 96),(R u97 Z4620 97),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6952 u105 105),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2476 112),(R (R (R Z7534 u54 54) u99 99) u118 118),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z941,Z3505,Z941,Z941⟩,⟨Z1360,Z5823,Z1360,Z1360⟩,⟨Z1977,(R (R Z7077 u54 54) u118 118),Z1977,Z1977⟩,⟨(R u61 (R u49 Z2698 49) 61),(R Z7569 u99 99),(R u61 (R u49 Z2698 49) 61),(R u61 (R u49 Z2698 49) 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u68 (R (R Z189 u66 66) u67 67) 68) u76 76),Z2797,(R (R (R Z7592 u54 54) u98 98) u118 118),(R (R u68 (R (R Z189 u66 66) u67 67) 68) u76 76)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z3524,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u89 Z1401 89),Z5855,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z1993,(R (R Z7102 u54 54) u118 118),Z1993,Z1993⟩⟩,⟨⟨(R Z378 u4 4),(R (R Z2994 u114 114) u121 121),(R (R Z7653 u99 99) u105 105),(R Z378 u4 4)⟩,⟨(R (R (R Z1094 u69 69) u81 81) u117 117),Z3703,(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,⟨(R u32 Z1531 32),(R Z6416 u99 99),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2189,(R (R Z7453 u99 99) u101 101),Z2189,Z2189⟩⟩,⟨⟨Z654,(R u61 Z3117 61),(R (R Z7751 u98 98) u105 105),Z654⟩,⟨Z1188,Z3852,Z1188,Z1188⟩,⟨(R u96 Z1651 96),(R (R (R Z6612 u54 54) u101 101) u118 118),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2376 112),(R Z7502 u98 98),(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z3378,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5477,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z1821,Z6969,Z1821,Z1821⟩,⟨(R u112 Z2483 112),(R Z7544 u101 101),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R (R Z2835 u115 115) u117 117),(R Z7603 u99 99),(R (R Z270 u2 2) u5 5)⟩,⟨Z993,Z3633,Z993,Z993⟩,⟨(R u96 Z1444 96),(R Z6063 u98 98),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R (R Z2025 u99 99) u101 101),(R Z7111 u105 105),(R (R Z2025 u99 99) u101 101),(R (R Z2025 u99 99) u101 101)⟩⟩,⟨⟨(R u68 Z398 68),(R (R Z3046 u115 115) u121 121),(R (R (R Z7662 u54 54) u101 101) u118 118),(R u68 Z398 68)⟩,⟨(R Z1143 u118 118),Z3763,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨(R u96 Z1556 96),Z6436,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2269 112),(R (R (R Z7463 u54 54) u101 101) u118 118),(R u112 Z2269 112),(R u112 Z2269 112)⟩⟩,⟨⟨(R Z694 u10 10),(R u61 Z3222 61),(R (R (R (R Z7777 u54 54) u99 99) u105 105) u118 118),(R Z694 u10 10)⟩,⟨Z1196,Z3866,Z1196,Z1196⟩,⟨(R u96 Z1657 96),(R (R Z6656 u54 54) u118 118),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2428 112),Z7509,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z894,Z3455,Z894,Z894⟩,⟨(R u89 (R u74 Z1336 74) 89),Z5730,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R Z6992 u98 98) u99 99),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2628,(R Z7550 u105 105),Z2628,Z2628⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z2873,Z7630,(R (R Z296 u66 66) u69 69)⟩,⟨(R u68 Z1034 68),Z3645,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u61 Z1486 61),(R Z6136 u99 99),(R u61 Z1486 61),(R u61 Z1486 61)⟩,⟨(R u48 Z2050 48),(R (R (R Z7140 u54 54) u99 99) u118 118),(R u48 Z2050 48),(R u48 Z2050 48)⟩⟩,⟨⟨(R (R u74 (R (R Z507 u66 66) u73 73) 74) u76 76),Z3052,(R Z7670 u105 105),(R (R u74 (R (R Z507 u66 66) u73 73) 74) u76 76)⟩,⟨Z1161,Z3771,Z1161,Z1161⟩,⟨(R u96 Z1601 96),(R Z6460 u99 99),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u61 Z2312 61),(R (R Z7481 u54 54) u118 118),(R u61 Z2312 61),(R u61 Z2312 61)⟩⟩,⟨⟨Z705,(R u112 (R u96 Z3300 96) 112),(R (R Z7800 u101 101) u105 105),Z705⟩,⟨(R u32 Z1206 32),(R u97 Z4352 97),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6696,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2472 112),(R (R (R Z7526 u54 54) u98 98) u118 118),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z3500,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u89 (R u74 Z1341 74) 89),Z5742,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨Z1931,(R (R (R Z7017 u54 54) u105 105) u118 118),Z1931,Z1931⟩,⟨(R u61 (R u49 Z2692 49) 61),Z7561,(R u61 (R u49 Z2692 49) 61),(R u61 (R u49 Z2692 49) 61)⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R u61 (R u49 Z2904 49) 61),(R (R (R Z7647 u54 54) u98 98) u118 118),(R (R Z347 u67 67) u69 69)⟩,⟨(R (R Z1068 u5 5) u17 17),Z3663,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R u89 Z1504 89),Z6336,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u9 Z2096 9),(R (R Z7164 u54 54) u118 118),(R u9 Z2096 9),(R u9 Z2096 9)⟩⟩,⟨⟨(R (R u75 (R (R Z560 u67 67) u73 73) 75) u76 76),(R u61 Z3106 61),(R (R (R (R Z7736 u54 54) u98 98) u99 99) u118 118),(R (R u75 (R (R Z560 u67 67) u73 73) 75) u76 76)⟩,⟨Z1178,Z3823,Z1178,Z1178⟩,⟨(R u96 Z1644 96),(R (R Z6572 u99 99) u101 101),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R (R Z2346 u101 101) u105 105) u125 125),(R Z7494 u105 105),(R (R (R Z2346 u101 101) u105 105) u125 125),(R (R (R Z2346 u101 101) u105 105) u125 125)⟩⟩,⟨⟨(R u75 Z761 75),Z3322,(R (R (R Z7825 u54 54) u105 105) u118 118),(R u75 Z761 75)⟩,⟨(R u96 Z1238 96),(R u97 Z4720 97),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z6954 u54 54) u118 118),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2477 112),(R (R Z7539 u101 101) u105 105),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z3506,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u89 (R u75 Z1389 75) 89),Z5826,(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,⟨Z1978,Z7082,Z1978,Z1978⟩,⟨(R u61 (R u49 Z2699 49) 61),(R (R Z7573 u54 54) u118 118),(R u61 (R u49 Z2699 49) 61),(R u61 (R u49 Z2699 49) 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R (R Z190 u66 66) u67 67) 68),Z2807,(R Z7593 u98 98),(R u68 (R (R Z190 u66 66) u67 67) 68)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z3525,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u89 (R u75 Z1402 75) 89),Z5856,(R u89 (R u75 Z1402 75) 89),(R u89 (R u75 Z1402 75) 89)⟩,⟨Z1996,(R Z7108 u98 98),Z1996,Z1996⟩⟩,⟨⟨(R u68 Z380 68),Z3009,(R (R (R Z7655 u54 54) u99 99) u118 118),(R u68 Z380 68)⟩,⟨Z1095,Z3704,Z1095,Z1095⟩,⟨(R u96 Z1546 96),(R Z6420 u101 101),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2203,(R (R Z7454 u99 99) u105 105),Z2203,Z2203⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R u61 Z3121 61),(R (R (R Z7761 u54 54) u98 98) u118 118),(R (R Z665 u69 69) u73 73)⟩,⟨Z1189,Z3854,Z1189,Z1189⟩,⟨(R u96 Z1652 96),(R Z6616 u101 101),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2378 112),(R Z7504 u101 101),(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z3388,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5564,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u68 Z1863 68),(R Z6973 u99 99),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u112 Z2484 112),(R Z7546 u105 105),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R (R Z2836 u115 115) u117 117),(R (R (R Z7607 u54 54) u101 101) u118 118),(R (R Z272 u2 2) u5 5)⟩,⟨(R Z1014 u4 4),Z3639,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u96 Z1450 96),(R (R Z6084 u54 54) u118 118),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R (R Z2026 u99 99) u101 101),Z7116,(R (R Z2026 u99 99) u101 101),(R (R Z2026 u99 99) u101 101)⟩⟩,⟨⟨Z403,(R (R Z3047 u115 115) u121 121),(R Z7664 u101 101),Z403⟩,⟨(R Z1147 u118 118),Z3765,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u32 Z1574 32),Z6441,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2273 112),(R (R (R Z7469 u54 54) u105 105) u118 118),(R u112 Z2273 112),(R u112 Z2273 112)⟩⟩,⟨⟨(R u74 Z702 74),(R Z3260 u125 125),(R (R Z7779 u99 99) u105 105),(R u74 Z702 74)⟩,⟨Z1197,Z3868,Z1197,Z1197⟩,⟨(R u96 Z1658 96),(R (R Z6676 u54 54) u118 118),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2433 112),Z7510,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z3488,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u89 Z1337 89),Z5731,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R Z7002 u99 99) u105 105),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R (R Z2675 u114 114) u115 115),(R (R Z7557 u54 54) u118 118),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R u49 Z2895 49),(R (R Z7643 u98 98) u99 99),(R (R Z298 u66 66) u69 69)⟩,⟨Z1042,Z3649,Z1042,Z1042⟩,⟨(R u89 Z1497 89),Z6156,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u112 Z2071 112),(R Z7142 u99 99),(R u112 Z2071 112),(R u112 Z2071 112)⟩⟩,⟨⟨(R (R u74 (R (R Z509 u66 66) u73 73) 74) u76 76),Z3054,(R Z7671 u105 105),(R (R u74 (R (R Z509 u66 66) u73 73) 74) u76 76)⟩,⟨Z1164,Z3773,Z1164,Z1164⟩,⟨(R u96 Z1602 96),(R (R Z6476 u54 54) u118 118),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u61 Z2314 61),(R Z7491 u98 98),(R u61 Z2314 61),(R u61 Z2314 61)⟩⟩,⟨⟨(R u74 Z714 74),(R u112 (R u96 Z3306 96) 112),(R (R Z7801 u101 101) u105 105),(R u74 Z714 74)⟩,⟨(R u32 Z1210 32),(R u97 Z4392 97),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z6896 u54 54) u118 118),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2474 112),(R Z7527 u98 98),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z3501,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u89 Z1342 89),Z5786,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R Z1950 u54 54),(R Z7020 u105 105),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u49 Z2693 49),Z7562,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R u49 Z2907 49),(R Z7648 u98 98),(R (R Z348 u67 67) u69 69)⟩,⟨(R (R Z1089 u69 69) u81 81),Z3665,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R u89 Z1509 89),(R (R Z6384 u54 54) u118 118),(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R Z2104 u33 33),(R Z7404 u105 105),(R Z2104 u33 33),(R Z2104 u33 33)⟩⟩,⟨⟨(R (R u75 (R (R Z562 u67 67) u73 73) 75) u76 76),(R u61 Z3108 61),(R (R Z7744 u98 98) u101 101),(R (R u75 (R (R Z562 u67 67) u73 73) 75) u76 76)⟩,⟨Z1180,Z3830,Z1180,Z1180⟩,⟨(R u96 Z1645 96),(R (R (R Z6584 u54 54) u99 99) u118 118),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R (R Z2347 u101 101) u105 105) u125 125),Z7495,(R (R (R Z2347 u101 101) u105 105) u125 125),(R (R (R Z2347 u101 101) u105 105) u125 125)⟩⟩,⟨⟨Z765,Z3326,(R Z7828 u105 105),Z765⟩,⟨(R u96 Z1241 96),(R u97 Z4732 97),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6961 u98 98),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2479 112),(R Z7540 u101 101),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z3510,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u89 Z1390 89),Z5827,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z1988,(R Z7087 u101 101),Z1988,Z1988⟩,⟨(R u49 Z2700 49),Z7576,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10016 ok10016)
