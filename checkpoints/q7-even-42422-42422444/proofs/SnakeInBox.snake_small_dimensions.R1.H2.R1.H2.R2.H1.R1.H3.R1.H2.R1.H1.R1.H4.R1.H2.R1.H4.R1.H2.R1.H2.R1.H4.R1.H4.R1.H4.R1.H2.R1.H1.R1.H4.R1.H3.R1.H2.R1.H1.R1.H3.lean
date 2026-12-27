import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s35492 : Store4 := (node (node (node (node (node (node (lf 1122313) (lf 6715398554930970476572) (lf 1122313) (lf 1122313)) (node (lf 97318524477583) (lf 909820594022334506) (lf 97318524477583) (lf 97318524477583)) (node (lf 100949364644900102929432590) (lf 1071934784021905422) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1153054011328954544) (lf 7248429082) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 7674638256168252833928) (lf 7896044219945569435678) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3825655849) (lf 882780298318872584) (lf 3825655849) (lf 3825655849)) (node (lf 122060287959238) (lf 1125977980356362254) (lf 122060287959238) (lf 122060287959238)) (node (lf 16980598973) (lf 882796791933206566) (lf 16980598973) (lf 16980598973))) (node (node (lf 122056529404046) (lf 137449759055994) (lf 122056529404046) (lf 122056529404046)) (node (lf 8523341855) (lf 8560199052099731406856) (lf 8523341855) (lf 8523341855)) (node (lf 6375989279) (lf 1126008766681628692) (lf 6375989279) (lf 6375989279)) (node (lf 3547567) (lf 9224281871739832057924) (lf 3547567) (lf 3547567))) (node (node (lf 6789194545579406164104) (lf 10805411860) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128107132035271) (lf 7305658327697637818380) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835899561) (lf 108858899480598) (lf 136904835899561) (lf 136904835899561)) (lf 6641602564839673528336))) (node (node (node (lf 1155085) (lf 8855274910680699322396) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715651726) (lf 909835987185123398) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8781587041621250719886) (lf 7453223274187839537166) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 138553767657652) (lf 8781397866791225835556) (lf 138553767657652) (lf 138553767657652))) (node (node (lf 47282624118807) (lf 9150566932148176764958) (lf 47282624118807) (lf 47282624118807)) (node (lf 16711622825) (lf 738665108095582216) (lf 16711622825) (lf 16711622825)) (node (lf 1794139) (lf 93461307146260) (lf 1794139) (lf 1794139)) (node (lf 2105599) (lf 1044926379995054118) (lf 2105599) (lf 2105599))) (node (node (lf 99517413531813) (lf 738667307118895116) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564849) (lf 6051171644292049518604) (lf 1564849) (lf 1564849)) (node (lf 729121) (lf 90162369609750) (lf 729121) (lf 729121)) (node (lf 3539297) (lf 1044943972181098566) (lf 3539297) (lf 3539297))) (node (node (lf 128655344107691) (lf 141302814277654) (lf 128655344107691) (lf 128655344107691)) (node (lf 1663051) (lf 7453367388276404027404) (lf 1663051) (lf 1663051)) (node (lf 1126030764498567338) (lf 137447141638166) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 8043699229632225706000))) (node (node (node (lf 918828892453732493) (lf 8855419025868775440412) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16174686381) (lf 1126010968322555978) (lf 16174686381) (lf 16174686381)) (node (lf 14027432137) (lf 7305676343195658960910) (lf 14027432137) (lf 14027432137)) (node (lf 1693423836756377656) (lf 9224254832549881741348) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 50031738740763) (lf 9298077842039919706156) (lf 50031738740763) (lf 50031738740763)) (node (lf 16845889723) (lf 738665111182671880) (lf 16845889723) (lf 16845889723)) (node (lf 137453853442267) (lf 90167201529876) (lf 137453853442267) (lf 137453853442267)) (node (lf 3473689) (lf 9224254835848416624682) (lf 3473689) (lf 3473689))) (node (node (lf 100067236446375) (lf 88520215674894) (lf 100067236446375) (lf 100067236446375)) (node (lf 125907840344261) (lf 76973061865484) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892581) (lf 90165456699414) (lf 1892581) (lf 1892581)) (node (lf 3416479) (lf 9224416983027188301898) (lf 3416479) (lf 3416479))) (node (node (lf 97318390292645) (lf 747687708901818404) (lf 97318390292645) (lf 97318390292645)) (node (lf 42336231399437) (lf 1044912086343893004) (lf 42336231399437) (lf 42336231399437)) (node (lf 61580100878382) (lf 91264968343578) (lf 61580100878382) (lf 61580100878382)) (lf 8043492068447412797464))) (node (node (node (lf 113261375897743) (lf 6862972508620426952734) (lf 113261375897743) (lf 113261375897743)) (node (lf 1548469) (lf 8559919828922833928200) (lf 1548469) (lf 1548469)) (node (lf 48933972254741) (lf 8560181040999756775438) (lf 48933972254741) (lf 48933972254741)) (node (lf 8255135803) (lf 1044925280752042020) (lf 8255135803) (lf 8255135803))) (node (node (lf 120958896832669) (lf 8855419042361449857082) (lf 120958896832669) (lf 120958896832669)) (node (lf 16980091067) (lf 8560054936911655288840) (lf 16980091067) (lf 16980091067)) (node (lf 14832853197) (lf 1044928579017981972) (lf 14832853197) (lf 14832853197)) (node (lf 3506479) (lf 1044928579286925354) (lf 3506479) (lf 3506479))) (node (node (lf 89464347826477860678565896) (lf 10804707348) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 126457663258823) (lf 76971317084172) (lf 126457663258823) (lf 126457663258823)) (node (lf 16040911015) (lf 909820588183601174) (lf 16040911015) (lf 16040911015)) (lf 6641530507245635469328)) (node (node (lf 61026184060967) (lf 882796797234806822) (lf 61026184060967) (lf 61026184060967)) (node (lf 8117504253868195217548) (lf 891790796242714638) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9372026984762366017742) (lf 1044942872669356058) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 6862900449926877265948)))) (node (node (node (node (lf 40134926082057) (lf 8043564128240474112028) (lf 40134926082057) (lf 40134926082057)) (node (lf 96218744414351) (lf 93467146076202) (lf 96218744414351) (lf 96218744414351)) (node (lf 131405666967751) (lf 882783596853805070) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980582613) (lf 1071984262045827098) (lf 16980582613) (lf 16980582613))) (node (node (lf 46732801187861) (lf 9297996769550045495326) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120639541) (lf 1044909887320129544) (lf 8120639541) (lf 8120639541)) (node (lf 8120901705) (lf 91262015422484) (lf 8120901705) (lf 8120901705)) (node (lf 14093889002893577273406) (lf 9224254833649393369126) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 270367) (lf 747686057956655112) (lf 270367) (lf 270367)) (node (lf 17114325179) (lf 1044909887320637448) (lf 17114325179) (lf 17114325179)) (node (lf 17114587355) (lf 1071967769371164692) (lf 17114587355) (lf 17114587355)) (node (lf 3539285) (lf 1126007667170099268) (lf 3539285) (lf 3539285))) (node (node (lf 8560118009301034123400) (lf 90170758299670) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128106595147913) (lf 747674511205515276) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789159081) (lf 1044946171204288534) (lf 132506789159081) (lf 132506789159081)) (lf 7822194185559232315408))) (node (node (node (lf 42334217805837) (lf 8043681221830785957916) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719401) (lf 108860309078086) (lf 3288719401) (lf 3288719401)) (node (lf 5436465229) (lf 8781388847497343172622) (lf 5436465229) (lf 5436465229)) (node (lf 16711999671) (lf 7453250307880231714852) (lf 16711999671) (lf 16711999671))) (node (node (lf 48929945346069) (lf 9372026940224896368670) (lf 48929945346069) (lf 48929945346069)) (node (lf 67624059232283) (lf 891787497707880456) (lf 67624059232283) (lf 67624059232283)) (node (lf 52232909905947) (lf 5503139860) (lf 52232909905947) (lf 52232909905947)) (node (lf 3416479) (lf 1044926380263669798) (lf 3416479) (lf 3416479))) (node (node (lf 125355869667493) (lf 882794047046451212) (lf 125355869667493) (lf 125355869667493)) (node (lf 1548449) (lf 7305550241306580729868) (lf 1548449) (lf 1548449)) (node (lf 1827025) (lf 108856348983318) (lf 1827025) (lf 1827025)) (node (lf 3506545) (lf 1044943972449714246) (lf 3506545) (lf 3506545))) (node (node (lf 59926672416811) (lf 90170758299674) (lf 59926672416811) (lf 59926672416811)) (node (lf 6040436811) (lf 8781532961585907662860) (lf 6040436811) (lf 6040436811)) (node (lf 68177238007884) (lf 882795691481792538) (lf 68177238007884) (lf 68177238007884)) (lf 9298140877041540218896))) (node (node (node (lf 43433863553039) (lf 6420223629252828135454) (lf 43433863553039) (lf 43433863553039)) (node (lf 1499317) (lf 127552006717522) (lf 1499317) (lf 1499317)) (node (lf 14027399313) (lf 765690009226657806) (lf 14027399313) (lf 14027399313)) (node (lf 2040025) (lf 891802893421166628) (lf 2040025) (lf 2040025))) (node (node (lf 49481915809819) (lf 8043708253324154880046) (lf 49481915809819) (lf 49481915809819)) (node (lf 4094124085) (lf 9224110701968642834440) (lf 4094124085) (lf 4094124085)) (node (lf 1810525) (lf 882796790993436692) (lf 1810525) (lf 1810525)) (node (lf 3391773) (lf 891806191956049962) (lf 3391773) (lf 3391773))) (node (node (lf 126456052433063) (lf 765700456868823054) (lf 126456052433063) (lf 126456052433063)) (node (lf 125358554316997) (lf 891789696731103244) (lf 125358554316997) (lf 125358554316997)) (node (lf 1908965) (lf 1125990074983677974) (lf 1908965) (lf 1908965)) (node (lf 3383707) (lf 127550597431378) (lf 3383707) (lf 3383707))) (node (node (lf 103915460059277) (lf 891802896977936420) (lf 103915460059277) (lf 103915460059277)) (node (lf 59929625468997) (lf 1044912086612508684) (lf 59929625468997) (lf 59929625468997)) (node (lf 140203907735783) (lf 1125991174495322138) (lf 140203907735783) (lf 140203907735783)) (lf 7895963151853741735960))) (node (node (node (lf 82209907429036952849072140) (lf 9150368773764572102686) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 31339772698647) (lf 6051171642093026263048) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564368581) (lf 909805195557945358) (lf 14564368581) (lf 14564368581)) (node (lf 139105067032763) (lf 1125990074984267812) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 34636696870935) (lf 8043699260418551283784) (lf 34636696870935) (lf 34636696870935)) (node (lf 12684992669) (lf 882780299258789896) (lf 12684992669) (lf 12684992669)) (node (lf 16980353237) (lf 891820483057057812) (lf 16980353237) (lf 16980353237)) (node (lf 3359031) (lf 1125993373519151146) (lf 3359031) (lf 3359031))) (node (node (lf 128104447402149) (lf 90168610816020) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535120453701) (lf 1125976880844062732) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908841) (lf 1071950177184858134) (lf 1908841) (lf 1908841)) (lf 7895909104260166680592)) (node (node (lf 61026049810471) (lf 909818394999078950) (lf 61026049810471) (lf 61026049810471)) (node (lf 990906280989720716) (lf 1071934784021889038) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1974385) (lf 909835981346619418) (lf 1974385) (lf 1974385)) (lf 7822131141761518780444)))) (node (node (node (node (lf 39585103151113) (lf 7527091322972686172188) (lf 39585103151113) (lf 39585103151113)) (node (lf 131403384971407) (lf 1071950180607967274) (lf 131403384971407) (lf 131403384971407)) (node (lf 113813078204559) (lf 1044913185855062030) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980418773) (lf 1126030756914511898) (lf 16980418773) (lf 16980418773))) (node (node (lf 46182978256917) (lf 8043699237328807100446) (lf 46182978256917) (lf 46182978256917)) (node (lf 12416639157) (lf 747672307484508168) (lf 12416639157) (lf 12416639157)) (node (lf 14564384969) (lf 111055640641556) (lf 14564384969) (lf 14564384969)) (node (lf 17114816703) (lf 891803992932794406) (lf 17114816703) (lf 17114816703))) (node (node (lf 1319071) (lf 909801900177178632) (lf 1319071) (lf 1319071)) (node (lf 12819226783) (lf 8781695088973470040072) (lf 12819226783) (lf 12819226783)) (node (lf 14967038111) (lf 130849266352148) (lf 14967038111) (lf 14967038111)) (node (lf 3359067) (lf 1071964470836559940) (lf 3359067) (lf 3359067))) (node (node (lf 3087368235) (lf 93467145748502) (lf 3087368235) (lf 3087368235)) (node (lf 128106595131529) (lf 7305676342096147333132) (lf 128106595131529) (lf 128106595131529)) (node (lf 8855486620552901755048) (lf 127550328815638) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 8043564121643404345360))) (node (node (node (lf 41784394874893) (lf 8855355975473992138780) (lf 41784394874893) (lf 41784394874893)) (node (lf 3288670225) (lf 1126008767151816774) (lf 3288670225) (lf 3288670225)) (node (lf 5436448841) (lf 7305658328797149446158) (lf 5436448841) (lf 5436448841)) (node (lf 17114521783) (lf 8781415881189735350308) (lf 17114521783) (lf 17114521783))) (node (node (lf 84628054252200188107194376) (lf 7896107275837910876200) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 11585104751533025091626) (lf 74774038659080) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 50033349713947) (lf 137447140966420) (lf 50033349713947) (lf 50033349713947)) (node (lf 3547567) (lf 1125991174495895590) (lf 3547567) (lf 3547567))) (node (node (lf 30239724216359) (lf 88520081948684) (lf 30239724216359) (lf 30239724216359)) (node (lf 9445588753034933305504) (lf 8781289767206029213708) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1810641) (lf 7247970326) (lf 1810641) (lf 1810641)) (node (lf 3375481) (lf 1126008766681940038) (lf 3375481) (lf 3375481))) (node (node (lf 59927477723179) (lf 108862456250394) (lf 59927477723179) (lf 59927477723179)) (node (lf 119860593524939) (lf 8560181039900245147660) (lf 119860593524939) (lf 119860593524939)) (node (lf 68177036410924) (lf 1044925280483049498) (lf 68177036410924) (lf 68177036410924)) (lf 6198808653873847435288))) (node (node (node (lf 42884040622095) (lf 6420241643651337650206) (lf 42884040622095) (lf 42884040622095)) (node (lf 1482805) (lf 137447141425185) (lf 1482805) (lf 1482805)) (node (lf 6107619411) (lf 7453367389375915655182) (lf 6107619411) (lf 6107619411)) (node (lf 8523849851) (lf 8560199067492894195748) (lf 8523849851) (lf 8523849851))) (node (node (lf 51129237069845) (lf 8855392018564662329398) (lf 51129237069845) (lf 51129237069845)) (node (lf 4094074925) (lf 747672310437429256) (lf 4094074925) (lf 4094074925)) (node (lf 6241869853) (lf 1044926379994693652) (lf 6241869853) (lf 6241869853)) (node (lf 3522845) (lf 8560199070791429079082) (lf 3522845) (lf 3522845))) (node (node (lf 22542605918217) (lf 909815644944941070) (lf 22542605918217) (lf 22542605918217)) (node (lf 47284235075655) (lf 76973061881868) (lf 47284235075655) (lf 47284235075655)) (node (lf 1876133) (lf 909818389160312854) (lf 1876133) (lf 1876133)) (node (lf 3539327) (lf 137447141638226) (lf 3539327) (lf 3539327))) (node (node (lf 846773498580123812) (lf 90165456699425) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 114912724082885) (lf 1125976880844734476) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507191861423) (lf 93463991631898) (lf 132507191861423) (lf 132507191861423)) (lf 8043618169236979400728))) (node (node (node (lf 97316511015053) (lf 8043591150937750011934) (lf 97316511015053) (lf 97316511015053)) (node (lf 12416639143) (lf 7453124191697502322696) (lf 12416639143) (lf 12416639143)) (node (lf 48934106587159) (lf 9224281842053018107918) (lf 48934106587159) (lf 48934106587159)) (node (lf 1144052860663316666) (lf 7453250308979743342630) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 52231030431771) (lf 8043744299713359953998) (lf 52231030431771) (lf 52231030431771)) (node (lf 4228341807) (lf 9224254817156718952456) (lf 4228341807) (lf 4228341807)) (node (lf 16980353181) (lf 107759387836436) (lf 16980353181) (lf 16980353181)) (node (lf 3391803) (lf 8560181070686570725444) (lf 3391803) (lf 3391803))) (node (node (lf 128105521160359) (lf 107762944606228) (lf 128105521160359) (lf 128105521160359)) (node (lf 57730333745223) (lf 7453223273088327909388) (lf 57730333745223) (lf 57730333745223)) (node (lf 65978214719560) (lf 107757643005974) (lf 65978214719560) (lf 65978214719560)) (lf 6862900443329807499280)) (node (node (lf 61027123585063) (lf 91268123033638) (lf 61027123585063) (lf 61027123585063)) (node (lf 61028197556295) (lf 747675606019391502) (lf 61028197556295) (lf 61028197556295)) (node (lf 111225898279995991998988336) (lf 1071965570347876378) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 9150296715071022415900)))) (node (node (node (node (lf 109961364504713) (lf 7600896313666168111132) (lf 109961364504713) (lf 109961364504713)) (node (lf 131404458745999) (lf 1044942876494856260) (lf 131404458745999) (lf 131404458745999)) (node (lf 122609439662223) (lf 6125057700878335901710) (lf 122609439662223) (lf 122609439662223)) (node (lf 138555109966036) (lf 7453232293481722200100) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 47832447049751) (lf 8043735266125826129950) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416622761) (lf 74772293795848) (lf 12416622761) (lf 12416622761)) (node (lf 16711885013) (lf 130849265860628) (lf 16711885013) (lf 16711885013)) (node (lf 1056895) (lf 8560199068592405823526) (lf 1056895) (lf 1056895))) (node (node (lf 1351717) (lf 1125988426656464904) (lf 1351717) (lf 1351717)) (node (lf 516145) (lf 9224443968341068857352) (lf 516145) (lf 516145)) (node (lf 778321) (lf 1126027458379579412) (lf 778321) (lf 778321)) (node (lf 3440993) (lf 8560199086184591867974) (lf 3440993) (lf 3440993))) (node (node (lf 129205167038635) (lf 5503197206) (lf 129205167038635) (lf 129205167038635)) (node (lf 8560226109437932765320) (lf 765688909715030028) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943787) (lf 127550597431318) (lf 16040943787) (lf 16040943787)) (lf 9297996761853464100880))) (node (node (node (lf 94568470151309) (lf 8855392004271011168284) (lf 94568470151309) (lf 94568470151309)) (node (lf 11879702673) (lf 1044946175029739594) (lf 11879702673) (lf 11879702673)) (node (lf 14027448525) (lf 747675610717143054) (lf 14027448525) (lf 14027448525)) (node (lf 139654621479094) (lf 882795692421578788) (lf 139654621479094) (lf 139654621479094))) (node (node (lf 972878685320454280) (lf 7527055302971760164908) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12685107371) (lf 6272631650169745866760) (lf 12685107371) (lf 12685107371)) (node (lf 138003542139083) (lf 891802890870751252) (lf 138003542139083) (lf 138003542139083)) (node (lf 3490065) (lf 882798990956462122) (lf 3490065) (lf 3490065))) (node (node (lf 3624255527) (lf 76973061971980) (lf 3624255527) (lf 3624255527)) (node (lf 5100863557) (lf 765688905285664780) (lf 5100863557) (lf 5100863557)) (node (lf 2105561) (lf 765702099425329174) (lf 2105561) (lf 2105561)) (node (lf 3473785) (lf 1071967769371230282) (lf 3473785) (lf 3473785))) (node (node (lf 33538124849165) (lf 127554154201114) (lf 33538124849165) (lf 33538124849165)) (node (lf 1679437) (lf 909804096046317580) (lf 1679437) (lf 1679437)) (node (lf 62129856700463) (lf 765703198936973338) (lf 62129856700463) (lf 62129856700463)) (lf 6198817661073102192664))) (node (node (node (lf 95668115996815) (lf 8043555122140730982430) (lf 95668115996815) (lf 95668115996815)) (node (lf 11363464596172608667668) (lf 137449758998636) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 48933972369429) (lf 8781532962685419290638) (lf 48933972369429) (lf 48933972369429)) (node (lf 8389615675) (lf 1044925280483426340) (lf 8389615675) (lf 8389615675))) (node (node (lf 85837127663781805736280076) (lf 8043708259921224646714) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8389107741) (lf 7231889363602151653384) (lf 8389107741) (lf 8389107741)) (node (lf 8389369933) (lf 882798990016725012) (lf 8389369933) (lf 8389369933)) (node (lf 3522847) (lf 1044928579018309674) (lf 3522847) (lf 3522847))) (node (node (lf 57727112241161) (lf 1044923633766301710) (lf 57727112241161) (lf 57727112241161)) (node (lf 118211393167559) (lf 765688905285713932) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638257863) (lf 1071947978161569814) (lf 15638257863) (lf 15638257863)) (node (lf 7895891089861657165840) (lf 1126030756914511980) (lf 7895891089861657165840) (lf 7895891089861657165840))) (node (node (lf 846773498580074636) (lf 90167201529889) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 121509793849485) (lf 738668406630416398) (lf 121509793849485) (lf 121509793849485)) (node (lf 140203773452495) (lf 1125993373518610458) (lf 140203773452495) (lf 140203773452495)) (lf 6346391615862070296604))) (node (node (node (lf 114908697043081) (lf 7379535385880762466334) (lf 114908697043081) (lf 114908697043081)) (node (lf 1564855) (lf 9224011622776840503304) (lf 1564855) (lf 1564855)) (node (lf 52232641372183) (lf 1125977980356149262) (lf 52232641372183) (lf 52232641372183)) (node (lf 68727732019293) (lf 8781415882289246978086) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 86441664369572614550798350) (lf 88520216551438) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4228309023) (lf 891787500258377736) (lf 4228309023) (lf 4228309023)) (node (lf 6376087583) (lf 108857154650132) (lf 6376087583) (lf 6376087583)) (node (lf 3440961) (lf 909834882371895364) (lf 3440961) (lf 3440961))) (node (node (lf 101716168319113) (lf 127550328414228) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912455614661) (lf 8781388846397831544844) (lf 114912455614661) (lf 114912455614661)) (node (lf 132506789404873) (lf 1126007667169984534) (lf 132506789404873) (lf 132506789404873)) (lf 9297870661063897497616)) (node (node (lf 91277957943850287122137102) (lf 882798996258062378) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 61028197556239) (lf 909805195020648462) (lf 61028197556239) (lf 61028197556239)) (node (lf 1153054011731804368) (lf 111057922768922) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 8043537106642709839900))))) (node (node (node (node (node (lf 22541666230281) (lf 6862972507520915324956) (lf 22541666230281) (lf 22541666230281)) (node (lf 131403519221927) (lf 909820591874850858) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912858300615) (lf 1125977980355657742) (lf 114912858300615) (lf 114912858300615)) (node (lf 1007699) (lf 130849266352154) (lf 1007699) (lf 1007699))) (node (node (lf 29139004497941) (lf 8043618172535514284062) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825655833) (lf 891787497707831304) (lf 3825655833) (lf 3825655833)) (node (lf 5973401625) (lf 9224443971639603740686) (lf 5973401625) (lf 5973401625)) (node (lf 1153060609606779068) (lf 8560172046994641551398) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 122058542678175) (lf 88519813005320) (lf 122058542678175) (lf 122058542678175)) (node (lf 12819325111) (lf 909801898767892488) (lf 12819325111) (lf 12819325111)) (node (lf 8523603999) (lf 111056177938452) (lf 8523603999) (lf 8523603999)) (node (lf 3391821) (lf 1044942872669470788) (lf 3391821) (lf 3391821))) (node (node (lf 8560118009301034123428) (lf 8657928212) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912455614601) (lf 7453232280287582666764) (lf 114912455614601) (lf 114912455614601)) (node (lf 128108474212521) (lf 1071965570347876374) (lf 128108474212521) (lf 128108474212521)) (lf 6862963493724590800912))) (node (node (node (lf 24740957921293) (lf 9150422815860589019164) (lf 24740957921293) (lf 24740957921293)) (node (lf 8781505959783715618958) (lf 108862456348742) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8781650092566125297806) (lf 738668409717555214) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114800359) (lf 9224119724561060380708) (lf 17114800359) (lf 17114800359))) (node (node (lf 1253401) (lf 9298140884738121613342) (lf 1253401) (lf 1253401)) (node (lf 16711622809) (lf 747672307484540936) (lf 16711622809) (lf 16711622809)) (node (lf 51133398278171) (lf 107756703137812) (lf 51133398278171) (lf 51133398278171)) (node (lf 2105597) (lf 91266713534502) (lf 2105597) (lf 2105597))) (node (node (lf 125905692598437) (lf 738667313360044044) (lf 125905692598437) (lf 125905692598437)) (node (lf 1564833) (lf 6124958620587021942796) (lf 1564833) (lf 1564833)) (node (lf 106390194915959185433296928) (lf 91262015455254) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3375473) (lf 108858899578950) (lf 3375473) (lf 3375473))) (node (node (lf 128655344124075) (lf 10805411862) (lf 128655344124075) (lf 128655344124075)) (node (lf 50033081294923) (lf 882782498282045452) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727060930637) (lf 1126030756914511894) (lf 68727060930637) (lf 68727060930637)) (lf 9298077826646756917264))) (node (node (node (lf 1171471) (lf 9150566931048665137180) (lf 1171471) (lf 1171471)) (node (lf 11879653521) (lf 1126010966175072330) (lf 11879653521) (lf 11879653521)) (node (lf 16174948557) (lf 7453250295785603809294) (lf 16174948557) (lf 16174948557)) (node (lf 13872528070709319761976) (lf 7453376408669798318116) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 31887850700827) (lf 9371864818334892130348) (lf 31887850700827) (lf 31887850700827)) (node (lf 138001528610987) (lf 8560027915313891016712) (lf 138001528610987) (lf 138001528610987)) (node (lf 1126021967399051466) (lf 1071946878649925652) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3490073) (lf 7453376411968333201450) (lf 3490073) (lf 3490073))) (node (node (lf 1035927981531660455) (lf 88520215707662) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 116561924391109) (lf 738667307118805004) (lf 116561924391109) (lf 116561924391109)) (node (lf 1925349) (lf 1044925280483049494) (lf 1925349) (lf 1925349)) (node (lf 3506557) (lf 1071967769371443274) (lf 3506557) (lf 3506557))) (node (node (lf 97318390292621) (lf 765702099425329185) (lf 97318390292621) (lf 97318390292621)) (node (lf 59928551710733) (lf 76973062373388) (lf 59928551710733) (lf 59928551710733)) (node (lf 69276682272814) (lf 1044926379994693658) (lf 69276682272814) (lf 69276682272814)) (lf 8855148807692109463576))) (node (node (node (lf 1187857) (lf 7822203200455068467230) (lf 1187857) (lf 1187857)) (node (lf 1482917) (lf 9224002615577585745928) (lf 1482917) (lf 1482917)) (node (lf 51132995510293) (lf 891790798793261070) (lf 51132995510293) (lf 51132995510293)) (node (lf 140204713140459) (lf 8781695104366632828964) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 990895282853224588) (lf 9150566947541339553850) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12685058221) (lf 9224137723566407106568) (lf 12685058221) (lf 12685058221)) (node (lf 16980353243) (lf 93465736462356) (lf 16980353243) (lf 16980353243)) (node (lf 3391797) (lf 8781695107665167712298) (lf 3391797) (lf 3391797))) (node (node (lf 97318121824421) (lf 10804740116) (lf 97318121824421) (lf 97318121824421)) (node (lf 126458200129735) (lf 1044912086343434252) (lf 126458200129735) (lf 126458200129735)) (node (lf 1892551) (lf 93463991631894) (lf 1892551) (lf 1892551)) (lf 6715317483540607893520)) (node (node (lf 61026184060943) (lf 882796795087323174) (lf 61026184060943) (lf 61026184060943)) (node (lf 936861435992506508) (lf 78070828662798) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 9372026984762366017710) (lf 107759387836442) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 7379409283991684235292)))) (node (node (node (node (lf 21991843299337) (lf 6862999529118679597084) (lf 21991843299337) (lf 21991843299337)) (node (lf 131403384971431) (lf 1044928579017981985) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912858267791) (lf 891790796242763790) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980582581) (lf 1126027458379579418) (lf 16980582581) (lf 16980582581))) (node (node (lf 28589181566997) (lf 9371783745845017919518) (lf 28589181566997) (lf 28589181566997)) (node (lf 3825541145) (lf 74774038609928) (lf 3825541145) (lf 3825541145)) (node (lf 5973286937) (lf 93461307113492) (lf 5973286937) (lf 5973286937)) (node (lf 115457138711704186097745982) (lf 7453376409769309945894) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 270365) (lf 765686706262515720) (lf 270365) (lf 270365)) (node (lf 12819292335) (lf 74774039117832) (lf 12819292335) (lf 12819292335)) (node (lf 14967070879) (lf 1126010965704917012) (lf 14967070879) (lf 14967070879)) (node (lf 3359063) (lf 1044942872938086468) (lf 3359063) (lf 3359063))) (node (node (lf 8560118009301034107016) (lf 91270269943830) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128107132035269) (lf 8781397853597086302220) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835670185) (lf 111057922768918) (lf 136904835670185) (lf 136904835670185)) (lf 8043555114444149587984))) (node (node (node (lf 24191134990349) (lf 8855337961075482624028) (lf 24191134990349) (lf 24191134990349)) (node (lf 3288719377) (lf 1071965573770756166) (lf 3288719377) (lf 3288719377)) (node (lf 5436465225) (lf 9224110705267177717774) (lf 5436465225) (lf 5436465225)) (node (lf 16711868599) (lf 765702102109732900) (lf 16711868599) (lf 16711868599))) (node (node (lf 48929945346057) (lf 9372080983420424912926) (lf 48929945346057) (lf 48929945346057)) (node (lf 34638576050203) (lf 909801896485797896) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909840411) (lf 127550328356884) (lf 52232909840411) (lf 52232909840411)) (node (lf 3449251) (lf 8781695105466144456742) (lf 3449251) (lf 3449251))) (node (node (lf 125356406538405) (lf 891801246301208588) (lf 125356406538405) (lf 125356406538405)) (node (lf 1515697) (lf 639588118403596300) (lf 1515697) (lf 1515697)) (node (lf 2105567) (lf 111055640674326) (lf 2105567) (lf 2105567)) (node (lf 3391859) (lf 8781695123058330501190) (lf 3391859) (lf 3391859))) (node (node (lf 33538124898341) (lf 91270269943834) (lf 33538124898341) (lf 33538124898341)) (node (lf 120410416455883) (lf 9224254819355742208012) (lf 120410416455883) (lf 120410416455883)) (node (lf 68177238007852) (lf 891802890870751258) (lf 68177238007852) (lf 68177238007852)) (lf 9371927853336512643088))) (node (node (node (lf 43433863667727) (lf 6862945487022662680606) (lf 43433863667727) (lf 43433863667727)) (node (lf 1532085) (lf 10805411922) (lf 1532085) (lf 1532085)) (node (lf 16174948497) (lf 8781415869095107444750) (lf 16174948497) (lf 16174948497)) (node (lf 2039993) (lf 8781541981979301953572) (lf 2039993) (lf 2039993))) (node (node (lf 1286173) (lf 8855392014166615818286) (lf 1286173) (lf 1286173)) (node (lf 4094124077) (lf 7231871349203642138632) (lf 4094124077) (lf 4094124077)) (node (lf 6241869909) (lf 891803990382395412) (lf 6241869909) (lf 6241869909)) (node (lf 3440925) (lf 8781541985277836836906) (lf 3440925) (lf 3440925))) (node (node (lf 1384489) (lf 882794047180668942) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 909804095509020684) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 765703198936973334) (lf 15638241477) (lf 15638241477)) (node (lf 3408255) (lf 1071984262045827154) (lf 3408255) (lf 3408255))) (node (node (lf 97318390243469) (lf 909817289648668705) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132458639373) (lf 8781695091172493295628) (lf 51132458639373) (lf 51132458639373)) (node (lf 132507192058031) (lf 882798990016725018) (lf 132507192058031) (lf 132507192058031)) (lf 8043537104443686584344))) (node (node (node (lf 82209907429036952849072136) (lf 9297942726354516951070) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 34638307581975) (lf 6124958618387998687240) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832804037) (lf 8560199055398266290190) (lf 14832804037) (lf 14832804037)) (node (lf 140204578791611) (lf 9224443983734231646244) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 52228882915351) (lf 8855392028460266979400) (lf 52228882915351) (lf 52228882915351)) (node (lf 16980091053) (lf 8560172030501967134728) (lf 16980091053) (lf 16980091053)) (node (lf 14832803997) (lf 909834881834975252) (lf 14832803997) (lf 14832803997)) (node (lf 3473719) (lf 9224443987032766529578) (lf 3473719) (lf 3473719))) (node (node (lf 97318121824393) (lf 91270269943828) (lf 97318121824393) (lf 97318121824393)) (node (lf 48933166964805) (lf 6125057699778824273932) (lf 48933166964805) (lf 48933166964805)) (node (lf 66528037642313) (lf 1125993373518610454) (lf 66528037642313) (lf 66528037642313)) (lf 8043483056850111528976)) (node (node (lf 34637770743823) (lf 91270270304294) (lf 34637770743823) (lf 34637770743823)) (node (lf 1695823) (lf 1125977980355641358) (lf 1695823) (lf 1695823)) (node (lf 62129856946281) (lf 108857154650138) (lf 62129856946281) (lf 62129856946281)) (lf 7895918118056491204636)))) (node (node (node (node (lf 324281165013975049) (lf 8043600157037493141532) (lf 324281165013975049) (lf 324281165013975049)) (node (lf 105015105872015) (lf 891820489163980868) (lf 105015105872015) (lf 105015105872015)) (node (lf 122609439694991) (lf 78072573542414) (lf 122609439694991) (lf 122609439694991)) (node (lf 16980418741) (lf 6272640672762163413028) (lf 16980418741) (lf 16980418741))) (node (node (lf 30238650343447) (lf 8043708244528061857822) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416639145) (lf 882780298318888968) (lf 12416639145) (lf 12416639145)) (node (lf 16711885015) (lf 5503107092) (lf 16711885015) (lf 16711885015)) (node (lf 140204578824383) (lf 8781541983078813581350) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1319069) (lf 74772293885960) (lf 1319069) (lf 1319069)) (node (lf 17114325167) (lf 9224416946743304585224) (lf 17114325167) (lf 17114325167)) (node (lf 17114587343) (lf 137447141425172) (lf 17114587343) (lf 17114587343)) (node (lf 3539291) (lf 1126007667170312260) (lf 3539291) (lf 3539291))) (node (node (lf 3892674603) (lf 107762944606230) (lf 3892674603) (lf 3892674603)) (node (lf 128107668906121) (lf 7453250294686092181516) (lf 128107668906121) (lf 128107668906121)) (node (lf 9150634525732254580904) (lf 7248429078) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 6862999522521609830416))) (node (node (node (lf 112710479126669) (lf 9298077833243826683932) (lf 112710479126669) (lf 112710479126669)) (node (lf 7583703057) (lf 111056177938465) (lf 7583703057) (lf 7583703057)) (node (lf 5436448785) (lf 7453232281387094294542) (lf 5436448785) (lf 5436448785)) (node (lf 15503909047) (lf 9224137738959569895460) (lf 15503909047) (lf 15503909047))) (node (node (lf 101165808427144) (lf 8855337967672552390696) (lf 101165808427144) (lf 101165808427144)) (node (lf 11585104751533025091610) (lf 1071931485487054856) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 67626072694811) (lf 747687700647411732) (lf 67626072694811) (lf 67626072694811)) (node (lf 3408145) (lf 9224443984833743274022) (lf 3408145) (lf 3408145))) (node (node (lf 29689901285415) (lf 76974471659532) (lf 29689901285415) (lf 29689901285415)) (node (lf 1613893) (lf 76967290503180) (lf 1613893) (lf 1613893)) (node (lf 2105565) (lf 130849265893398) (lf 2105565) (lf 2105565)) (node (lf 3408249) (lf 9224444002425929318470) (lf 3408249) (lf 3408249))) (node (node (lf 59926403964941) (lf 111061479538714) (lf 59926403964941) (lf 59926403964941)) (node (lf 128656686547147) (lf 891789699281633292) (lf 128656686547147) (lf 128656686547147)) (node (lf 1957999) (lf 90167201529882) (lf 1957999) (lf 1957999)) (lf 6862891440528599253016))) (node (node (node (lf 42884040736783) (lf 6862963501421172195358) (lf 42884040736783) (lf 42884040736783)) (node (lf 31339638464533) (lf 137449758998610) (lf 31339638464533) (lf 31339638464533)) (node (lf 49483795300435) (lf 882783597793673230) (lf 49483795300435) (lf 49483795300435)) (node (lf 69827377979483) (lf 909817291930681380) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 33537051025421) (lf 8043744286519220420662) (lf 33537051025421) (lf 33537051025421)) (node (lf 4094074909) (lf 747672312182259720) (lf 4094074909) (lf 4094074909)) (node (lf 6241820749) (lf 91266713174036) (lf 6241820749) (lf 6241820749)) (node (lf 3359007) (lf 909820590465564714) (lf 3359007) (lf 3359007))) (node (node (lf 57727112241189) (lf 78070828769294) (lf 57727112241189) (lf 57727112241189)) (node (lf 5235081287) (lf 1125976880844029964) (lf 5235081287) (lf 5235081287)) (node (lf 15369543845) (lf 91264968343574) (lf 15369543845) (lf 15369543845)) (node (lf 5756068777307456864272) (lf 1126030756914511954) (lf 5756068777307456864272) (lf 5756068777307456864272))) (node (node (lf 792728653582860428) (lf 90170758676516) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912724082829) (lf 9224443970540092112908) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203773485263) (lf 1044928579017981978) (lf 140203773485263) (lf 140203773485263)) (lf 7896107267041817853976))) (node (node (node (lf 114908697059469) (lf 8855247890182446678046) (lf 114908697059469) (lf 114908697059469)) (node (lf 1515703) (lf 639585919380340744) (lf 1515703) (lf 1515703)) (node (lf 48934106488855) (lf 1044913185855520782) (lf 48934106488855) (lf 48934106488855)) (node (lf 1135045110511911098) (lf 765703201621360678) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 34636696838159) (lf 8855401042256591503444) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228341791) (lf 7453376393276635529224) (lf 4228341791) (lf 4228341791)) (node (lf 6376087639) (lf 1071964470836232212) (lf 6376087639) (lf 6376087639)) (node (lf 3506491) (lf 891820485607211076) (lf 3506491) (lf 3506491))) (node (node (lf 128104447402121) (lf 108862456250388) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259986953) (lf 738667310205927436) (lf 57729259986953) (lf 57729259986953)) (node (lf 65978214719528) (lf 1044942872669356054) (lf 65978214719528) (lf 65978214719528)) (lf 7526983229984559317008)) (node (node (lf 61026049777679) (lf 1071947981584711718) (lf 61026049777679) (lf 61026049777679)) (node (lf 43435743043599) (lf 765690004797308942) (lf 43435743043599) (lf 43435743043599)) (node (lf 111225898279995991730552880) (lf 1126008766681628698) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 9297870667660967264284)))) (node (node (node (node (lf 109962438246537) (lf 7822257242551085383708) (lf 109962438246537) (lf 109962438246537)) (node (lf 7010555477762724118670) (lf 107762944933956) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 131405532684431) (lf 6272631653468280750094) (lf 131405532684431) (lf 131405532684431)) (node (lf 138555109966004) (lf 747687703600218148) (lf 138555109966004) (lf 138555109966004))) (node (node (lf 29688827412503) (lf 8855392005370522796062) (lf 29688827412503) (lf 29688827412503)) (node (lf 12416622745) (lf 74774038626312) (lf 12416622745) (lf 12416622745)) (node (lf 14564368537) (lf 137447140933652) (lf 14564368537) (lf 14564368537)) (node (lf 1056893) (lf 909818391442309158) (lf 1056893) (lf 1056893))) (node (node (lf 2953117733) (lf 725157614727577612) (lf 2953117733) (lf 2953117733)) (node (lf 96718788214909369626001440) (lf 639588114242846732) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 761945) (lf 130849266565140) (lf 761945) (lf 761945)) (node (lf 3473761) (lf 909835983628353606) (lf 3473761) (lf 3473761))) (node (node (lf 129205167055019) (lf 10805198870) (lf 129205167055019) (lf 129205167055019)) (node (lf 8560262138234951729288) (lf 8781415867995595816972) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846250187) (lf 1071984262045827094) (lf 16846250187) (lf 16846250187)) (lf 9371783738148436525072))) (node (node (node (lf 112160656195725) (lf 8043744272225569259548) (lf 112160656195725) (lf 112160656195725)) (node (lf 16174686383) (lf 111061479817290) (lf 16174686383) (lf 16174686383)) (node (lf 14027448521) (lf 8781397854696597929998) (lf 14027448521) (lf 14027448521)) (node (lf 136354878636214) (lf 8560172045895129923620) (lf 136354878636214) (lf 136354878636214))) (node (node (lf 32437673631771) (lf 7822203208151649861676) (lf 32437673631771) (lf 32437673631771)) (node (lf 16845873339) (lf 7231862342004387381256) (lf 16845873339) (lf 16845873339)) (node (lf 138003676356811) (lf 909817289648668692) (lf 138003676356811) (lf 138003676356811)) (node (lf 3522833) (lf 8560172049193664806954) (lf 3522833) (lf 3522833))) (node (node (lf 100617059377319) (lf 88520082161676) (lf 100617059377319) (lf 100617059377319)) (node (lf 5637734469) (lf 882782497342128140) (lf 5637734469) (lf 5637734469)) (node (lf 1777825) (lf 882795691481792534) (lf 1777825) (lf 1777825)) (node (lf 3506553) (lf 1126010965704982602) (lf 3506553) (lf 3506553))) (node (node (lf 59927477723173) (lf 10805411866) (lf 59927477723173) (lf 59927477723173)) (node (lf 44535388921925) (lf 8560199054298754662412) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438094895) (lf 882796790993436698) (lf 69826438094895) (lf 69826438094895)) (lf 6420178589958019465240))) (node (node (node (lf 113260302041231) (lf 9297933719155262193694) (lf 113260302041231) (lf 113260302041231)) (node (lf 12416622757) (lf 1126030759531855982) (lf 12416622757) (lf 12416622757)) (node (lf 51132995625029) (lf 9224254820455253835790) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727731871803) (lf 90167201906724) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 85837127663781805736230924) (lf 8043735281518988918842) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12685107381) (lf 7305676339897124077576) (lf 12685107381) (lf 12685107381)) (node (lf 6241755165) (lf 891806189405683732) (lf 6241755165) (lf 6241755165)) (node (lf 3424553) (lf 93465736790058) (lf 3424553) (lf 3424553))) (node (node (lf 57727649128485) (lf 88520216379406) (lf 57727649128485) (lf 57727649128485)) (node (lf 127007486189767) (lf 882782497342177292) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638257831) (lf 1125991174495322134) (lf 15638257831) (lf 15638257831)) (lf 5829873768000938803216)) (node (node (lf 1433647) (lf 765703198936973345) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 747675606019375118) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203773452463) (lf 891820483057057818) (lf 140203773452463) (lf 140203773452463)) (lf 6420178592157042720796))) (node (node (node (lf 7674566190327676371080) (lf 7527109338470707314718) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1499303) (lf 74768267247624) (lf 1499303) (lf 1499303)) (node (lf 12617996333166656897046) (lf 1044913186124136462) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 68727732019261) (lf 9224137740059081523238) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 86441664369572614550765582) (lf 10805583892) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8523341879) (lf 8781541966586139164680) (lf 8523341879) (lf 8523341879)) (node (lf 8523604055) (lf 1044943972181000212) (lf 8523604055) (lf 8523604055)) (node (lf 3473729) (lf 8560199085085080240196) (lf 3473729) (lf 3473729))) (node (node (lf 128104447385737) (lf 127554154201108) (lf 128104447385737) (lf 128104447385737)) (node (lf 119310502125765) (lf 9224110704167666089996) (lf 119310502125765) (lf 119310502125765)) (node (lf 136904835915945) (lf 909835981346619414) (lf 136904835915945) (lf 136904835915945)) (lf 9371657637358869921808)) (node (node (lf 97318524510375) (lf 891806189405683745) (lf 97318524510375) (lf 97318524510375)) (node (lf 61029271330887) (lf 78070828679182) (lf 61029271330887) (lf 61029271330887)) (node (lf 1153054011731804336) (lf 1071967769371164698) (lf 1153054011731804336) (lf 1153054011731804336)) (lf 7527046286976412385308))))) (node (node (node (node (node (lf 40133852274697) (lf 7527055294175667142684) (lf 40133852274697) (lf 40133852274697)) (node (lf 131403519221903) (lf 93463991631905) (lf 131403519221903) (lf 131403519221903)) (node (lf 131405666967755) (lf 738668406630465550) (lf 131405666967755) (lf 131405666967755)) (node (lf 24831279186) (lf 137447141425178) (lf 24831279186) (lf 24831279186))) (node (node (lf 46731190542357) (lf 8855274911780210950174) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825639465) (lf 909801896485748744) (lf 3825639465) (lf 3825639465)) (node (lf 5973385289) (lf 1745010708) (lf 5973385289) (lf 5973385289)) (node (lf 2089087) (lf 882796793678037030) (lf 2089087) (lf 2089087))) (node (node (lf 999903581619609742) (lf 88519813021704) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 12819325103) (lf 8781559980984648679432) (lf 12819325103) (lf 12819325103)) (node (lf 14967070935) (lf 1044946171204288532) (lf 14967070935) (lf 14967070935)) (node (lf 3359055) (lf 107759387951172) (lf 3359055) (lf 3359055))) (node (node (lf 8560081976655523119240) (lf 130852689133588) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 128107668906183) (lf 747674509460684812) (lf 128107668906183) (lf 128107668906183)) (node (lf 136905372803273) (lf 1126008766681628694) (lf 136905372803273) (lf 136905372803273)) (lf 7527046280379342618640))) (node (node (node (lf 42333143965709) (lf 9297996768450533867548) (lf 42333143965709) (lf 42333143965709)) (node (lf 8781505959233624260750) (lf 1044943976006484038) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8781650092566125265038) (lf 8560027918612425900046) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114800343) (lf 7231889378995314442276) (lf 17114800343) (lf 17114800343))) (node (node (lf 13745439023113) (lf 9371927861033094037534) (lf 13745439023113) (lf 13745439023113)) (node (lf 1531963) (lf 765686706262458376) (lf 1531963) (lf 1531963)) (node (lf 51133398212635) (lf 108856348983316) (lf 51133398212635) (lf 51133398212635)) (node (lf 2105593) (lf 1071947978161930278) (lf 2105593) (lf 2105593))) (node (node (lf 125906229502117) (lf 765700456734605324) (lf 125906229502117) (lf 125906229502117)) (node (lf 1548473) (lf 6272532573176966791180) (lf 1548473) (lf 1548473)) (node (lf 1827037) (lf 93461307146262) (lf 1827037) (lf 1827037)) (node (lf 3457393) (lf 1071965570347974726) (lf 3457393) (lf 3457393))) (node (node (lf 1417261) (lf 130852689133590) (lf 1417261) (lf 1417261)) (node (lf 5235114059) (lf 8560172032700990390284) (lf 5235114059) (lf 5235114059)) (node (lf 68727060930605) (lf 747687700647411738) (lf 68727060930605) (lf 68727060930605)) (lf 8043708236831480463376))) (node (node (node (lf 25840603766799) (lf 9298140883638609985564) (lf 25840603766799) (lf 25840603766799)) (node (lf 16174686377) (lf 127550328815649) (lf 16174686377) (lf 16174686377)) (node (lf 14027432081) (lf 765690007481827342) (lf 14027432081) (lf 14027432081)) (node (lf 13872528070709319761976) (lf 891802891676336164) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 49480036745243) (lf 8855401020266358947884) (lf 49480036745243) (lf 49480036745243)) (node (lf 16845856939) (lf 738665112927502344) (lf 16845856939) (lf 16845856939)) (node (lf 137453719216330) (lf 1125990074983677972) (lf 137453719216330) (lf 137453719216330)) (node (lf 3522841) (lf 891806190211219498) (lf 3522841) (lf 3522841))) (node (node (lf 126455515512999) (lf 738678859104550926) (lf 126455515512999) (lf 126455515512999)) (node (lf 125358017413317) (lf 747674506507763724) (lf 125358017413317) (lf 125358017413317)) (node (lf 1925351) (lf 90167201529878) (lf 1925351) (lf 1925351)) (node (lf 3539325) (lf 1126010965705195594) (lf 3539325) (lf 3539325))) (node (node (lf 103915460059301) (lf 882795697723179044) (lf 103915460059301) (lf 103915460059301)) (node (lf 59928820162629) (lf 1071933684510769164) (lf 59928820162629) (lf 59928820162629)) (node (lf 140203907735787) (lf 91266713174042) (lf 140203907735787) (lf 140203907735787)) (lf 6346436649659320827928))) (node (node (node (lf 9346855575561) (lf 8043564129339985739806) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416622757) (lf 639585915353808904) (lf 12416622757) (lf 12416622757)) (node (lf 12544200349672429731860) (lf 8781541969884674048014) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 140204713140411) (lf 9224416962136467374116) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 1302559) (lf 9298140900131284402234) (lf 1302559) (lf 1302559)) (node (lf 12685058205) (lf 7305793433487435923464) (lf 12685058205) (lf 12685058205)) (node (lf 14832853149) (lf 1071950177184858132) (lf 14832853149) (lf 14832853149)) (node (lf 3424565) (lf 9224416965435002257450) (lf 3424565) (lf 3424565))) (node (node (lf 101716168335525) (lf 90162369667092) (lf 101716168335525) (lf 101716168335525)) (node (lf 126458200178887) (lf 76973061914636) (lf 126458200178887) (lf 126458200178887)) (node (lf 1892519) (lf 1044928579017981974) (lf 1892519) (lf 1892519)) (lf 6862891436130552741904)) (node (node (lf 34637770743847) (lf 891803990382395425) (lf 34637770743847) (lf 34637770743847)) (node (lf 990906280989769868) (lf 1044913185855012878) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 8855513644349823500462) (lf 1071964470836232218) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 7526983236581629083676)))) (node (node (node (node (lf 39584029343753) (lf 8043591149838238384156) (lf 39584029343753) (lf 39584029343753)) (node (lf 105015105904783) (lf 1044928582843695146) (lf 105015105904783) (lf 105015105904783)) (node (lf 122609439695047) (lf 909805195020681230) (lf 122609439695047) (lf 122609439695047)) (node (lf 16711983285) (lf 130849266565146) (lf 16711983285) (lf 16711983285))) (node (node (lf 46181367611413) (lf 8043681222930297585694) (lf 46181367611413) (lf 46181367611413)) (node (lf 8120639529) (lf 1125974681820758024) (lf 8120639529) (lf 8120639529)) (node (lf 8120901657) (lf 107756703105044) (lf 8120901657) (lf 8120901657)) (node (lf 17114816751) (lf 891803991187963942) (lf 17114816751) (lf 17114816751))) (node (node (lf 270361) (lf 882794046778015752) (lf 270361) (lf 270361)) (node (lf 12819292319) (lf 1071931485487513608) (lf 12819292319) (lf 12819292319)) (node (lf 14967038159) (lf 127550328815636) (lf 14967038159) (lf 14967038159)) (node (lf 3424599) (lf 8781695121958818873412) (lf 3424599) (lf 3424599))) (node (node (lf 1400875) (lf 93461307203606) (lf 1400875) (lf 1400875)) (node (lf 114912455598217) (lf 9224119711366920847372) (lf 114912455598217) (lf 114912455598217)) (node (lf 9150666052579048063176) (lf 1071967769371164694) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 9297933711458680799248))) (node (node (node (lf 41783321034765) (lf 7896125283639350624284) (lf 41783321034765) (lf 41783321034765)) (node (lf 7583703087) (lf 1126008766681628705) (lf 7583703087) (lf 7583703087)) (node (lf 7583965263) (lf 6272640660667535507470) (lf 7583965263) (lf 7583965263)) (node (lf 17114652887) (lf 8560054952304818077732) (lf 17114652887) (lf 17114652887))) (node (node (lf 84628054252200188107210772) (lf 8855211866882985787432) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 67624193450011) (lf 74772293828616) (lf 67624193450011) (lf 67624193450011)) (node (lf 67626341195803) (lf 7247970324) (lf 67626341195803) (lf 67626341195803)) (node (lf 3482023) (lf 9224416963235979001894) (lf 3482023) (lf 3482023))) (node (node (lf 125356406571173) (lf 909815644810723340) (lf 125356406571173) (lf 125356406571173)) (node (lf 1515681) (lf 8559928838321111941132) (lf 1515681) (lf 1515681)) (node (lf 1826977) (lf 5503139862) (lf 1826977) (lf 1826977)) (node (lf 3424627) (lf 9224416980828165046342) (lf 3424627) (lf 3424627))) (node (node (lf 24741897609229) (lf 93469293232154) (lf 24741897609229) (lf 24741897609229)) (node (lf 129207314784459) (lf 7453376395475658784780) (lf 129207314784459) (lf 129207314784459)) (node (lf 61579966644268) (lf 909817289648668698) (lf 61579966644268) (lf 61579966644268)) (lf 9372080975723843518480))) (node (node (node (lf 25290780835855) (lf 7379454321087469649950) (lf 25290780835855) (lf 25290780835855)) (node (lf 1532087) (lf 130852689133650) (lf 1532087) (lf 1532087)) (node (lf 5839167571) (lf 9224137726864941989902) (lf 5839167571) (lf 5839167571)) (node (lf 16711884985) (lf 9224263839749136498724) (lf 16711884985) (lf 16711884985))) (node (node (lf 15944730714125) (lf 8043618184630142189620) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094124061) (lf 7305658325498614562824) (lf 4094124061) (lf 4094124061)) (node (lf 6241869901) (lf 909818389160312852) (lf 6241869901) (lf 6241869901)) (node (lf 3473693) (lf 9224263843047671382058) (lf 3473693) (lf 3473693))) (node (node (lf 26940786663461) (lf 882783600947789838) (lf 26940786663461) (lf 26940786663461)) (node (lf 47834058006599) (lf 76971317051404) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638241445) (lf 882796790993436694) (lf 15638241445) (lf 15638241445)) (node (lf 3441023) (lf 1126027458379579474) (lf 3441023) (lf 3441023))) (node (node (lf 103915460010125) (lf 909817295487451172) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928551661581) (lf 9224416948942327840780) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203907735759) (lf 891806189405683738) (lf 140203907735759) (lf 140203907735759)) (lf 8855193843688383250456))) (node (node (node (lf 82209907429036952849055752) (lf 9371729702649489375262) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1396149973103861798) (lf 7231763262812585050120) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 120960776315076) (lf 909805197302775822) (lf 120960776315076) (lf 120960776315076)) (node (lf 140204578660539) (lf 7231889380094826070054) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 34636696870927) (lf 8855392030659290234956) (lf 34636696870927) (lf 34636696870927)) (node (lf 16980091037) (lf 882780301003620360) (lf 16980091037) (lf 16980091037)) (node (lf 16980353229) (lf 107757643005972) (lf 16980353229) (lf 16980353229)) (node (lf 3506487) (lf 7453376426261984362564) (lf 3506487) (lf 3506487))) (node (node (lf 128104984289447) (lf 93461307203604) (lf 128104984289447) (lf 128104984289447)) (node (lf 57729259987013) (lf 7231862344203410636812) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642281) (lf 891820483057057814) (lf 66528037642281) (lf 66528037642281)) (lf 6198817656675055681552)) (node (node (lf 61026049810447) (lf 1044926383820439590) (lf 61026049810447) (lf 61026049810447)) (node (lf 44535523139655) (lf 78067070582798) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129856946257) (lf 1044943972181000218) (lf 62129856946257) (lf 62129856946257)) (lf 8043492070646436053020)))) (node (node (node (node (lf 110512261177481) (lf 7379535384781250838556) (lf 110512261177481) (lf 110512261177481)) (node (lf 131404458746023) (lf 909834887673495620) (lf 131404458746023) (lf 131404458746023)) (node (lf 131405532717199) (lf 1071934784021938190) (lf 131405532717199) (lf 131405532717199)) (node (lf 16980287669) (lf 7231871364596804927524) (lf 16980287669) (lf 16980287669))) (node (node (lf 47830836387863) (lf 8855364983772758523934) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416639129) (lf 891787497707847688) (lf 12416639129) (lf 12416639129)) (node (lf 14564384921) (lf 127550328324116) (lf 14564384921) (lf 14564384921)) (node (lf 17114718431) (lf 9224263840848648126502) (lf 17114718431) (lf 17114718431))) (node (node (lf 1319065) (lf 88519813513224) (lf 1319065) (lf 1319065)) (node (lf 17114325151) (lf 1071931485487726600) (lf 17114325151) (lf 17114325151)) (node (lf 14966972575) (lf 127550597431316) (lf 14966972575) (lf 14966972575)) (node (lf 3375457) (lf 9224444001326417690692) (lf 3375457) (lf 3375457))) (node (node (lf 3892690987) (lf 108862456250390) (lf 3892690987) (lf 3892690987)) (node (lf 8560262142083443769540) (lf 765688907970199564) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16846282987) (lf 130849266352150) (lf 16846282987) (lf 16846282987)) (lf 7527109330774125920272))) (node (node (node (lf 112711552868493) (lf 8043708243428550230044) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702701) (lf 111061479604298) (lf 11879702701) (lf 11879702701)) (node (lf 5436416017) (lf 747675608972312590) (lf 5436416017) (lf 5436416017)) (node (lf 139654621610198) (lf 7305793448880598712356) (lf 139654621610198) (lf 139654621610198))) (node (node (lf 118757994471560) (lf 8855392010868080934952) (lf 118757994471560) (lf 118757994471560)) (node (lf 94905178124558541550600218) (lf 1125974681820807176) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 67626072629275) (lf 765702099425329172) (lf 67626072629275) (lf 67626072629275)) (node (lf 3440913) (lf 7305793452179133595690) (lf 3440913) (lf 3440913))) (node (node (lf 3087335463) (lf 141296640081932) (lf 3087335463) (lf 3087335463)) (node (lf 46734412161093) (lf 738667307118788620) (lf 46734412161093) (lf 46734412161093)) (node (lf 1810593) (lf 137447140966422) (lf 1810593) (lf 1810593)) (node (lf 3424633) (lf 1044946171204354122) (lf 3424633) (lf 3424633))) (node (node (lf 26941055082509) (lf 10805198874) (lf 26941055082509) (lf 26941055082509)) (node (lf 128657491853515) (lf 8781541968785162420236) (lf 128657491853515) (lf 128657491853515)) (node (lf 69826572574799) (lf 1071946878649925658) (lf 69826572574799) (lf 69826572574799)) (lf 7526974227183351070744))) (node (node (node (lf 113811198713999) (lf 7527046288075924013086) (lf 113811198713999) (lf 113811198713999)) (node (lf 33538661720085) (lf 1071984265468428392) (lf 33538661720085) (lf 33538661720085)) (node (lf 1744981) (lf 8560172033800502018062) (lf 1744981) (lf 1744981)) (node (lf 69827377979451) (lf 8781559996377811468324) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 51129237069837) (lf 8043699252721969889338) (lf 51129237069837) (lf 51129237069837)) (node (lf 8389107765) (lf 8781397851398063046664) (lf 8389107765) (lf 8389107765)) (node (lf 8389369941) (lf 1071947978161569812) (lf 8389369941) (lf 8389369941)) (node (lf 3408159) (lf 8781559999676346351658) (lf 3408159) (lf 3408159))) (node (node (lf 57727649128487) (lf 88520216166414) (lf 57727649128487) (lf 57727649128487)) (node (lf 5771952199) (lf 738667307118837772) (lf 5771952199) (lf 5771952199)) (node (lf 16040927463) (lf 1044926379994693654) (lf 16040927463) (lf 16040927463)) (node (lf 6346364587667236257808) (lf 1126027458379612264) (lf 6346364587667236257808) (lf 6346364587667236257808))) (node (node (lf 846773498580123788) (lf 90168611192868) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 121509793849541) (lf 78066802130958) (lf 121509793849541) (lf 121509793849541)) (node (lf 140203773485231) (lf 93465736462362) (lf 140203773485231) (lf 140203773485231)) (lf 8855392002071987912728))) (node (node (node (lf 97316511015049) (lf 6863008537417445982238) (lf 97316511015049) (lf 97316511015049)) (node (lf 12416639143) (lf 639585921125171208) (lf 12416639143) (lf 12416639143)) (node (lf 52232641470487) (lf 78072574001166) (lf 52232641470487) (lf 52232641470487)) (node (lf 1144052309766652090) (lf 8560054953404329705510) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 52228882882575) (lf 8855419056655101018196) (lf 52228882882575) (lf 52228882882575)) (node (lf 8523341883) (lf 891787498513547272) (lf 8523341883) (lf 8523341883)) (node (lf 6376087631) (lf 1126007667169984532) (lf 6376087631) (lf 6376087631)) (node (lf 3375425) (lf 8781541999571487998020) (lf 3375425) (lf 3375425))) (node (node (lf 97318121808009) (lf 111061479538708) (lf 97318121808009) (lf 97318121808009)) (node (lf 57730333745221) (lf 8560027917512914272268) (lf 57730333745221) (lf 57730333745221)) (node (lf 61579698176040) (lf 107759387836438) (lf 61579698176040) (lf 61579698176040)) (lf 8043492064049366286352)) (node (node (lf 61027123585039) (lf 1125991177113255974) (lf 61027123585039) (lf 61027123585039)) (node (lf 61029271330891) (lf 882783596853772302) (lf 61029271330891) (lf 61029271330891)) (node (lf 111225898279994892218925104) (lf 111056177938458) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 9371657643955939688476)))) (node (node (node (node (lf 109962438312073) (lf 7896044218846057807900) (lf 109962438312073) (lf 109962438312073)) (node (lf 8781505959783715651750) (lf 1071964474259128388) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8781650092566125297862) (lf 7231862345302922264590) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 138555109834932) (lf 8560036937906308562980) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 47281013456919) (lf 8043744273325080887326) (lf 47281013456919) (lf 47281013456919)) (node (lf 16711622837) (lf 1071931485487022088) (lf 16711622837) (lf 16711622837)) (node (lf 14564270233) (lf 90162369609748) (lf 14564270233) (lf 14564270233)) (node (lf 1056889) (lf 8781559997477323096102) (lf 1056889) (lf 1056889))) (node (node (lf 3489988645) (lf 88520081457164) (lf 3489988645) (lf 3489988645)) (node (lf 1564861) (lf 639588114377064460) (lf 1564861) (lf 1564861)) (node (lf 1056861) (lf 137447141638164) (lf 1056861) (lf 1056861)) (node (lf 3490145) (lf 8781560015069509140550) (lf 3490145) (lf 3490145))) (node (node (lf 102266259734699) (lf 8657715222) (lf 102266259734699) (lf 102266259734699)) (node (lf 8560262142083443769480) (lf 9224137725765430362124) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16846250155) (lf 1126027458379579414) (lf 16846250155) (lf 16846250155)) (lf 7896107262643771342864))) (node (node (node (lf 112161729937549) (lf 8855401011470265925660) (lf 112161729937549) (lf 112161729937549)) (node (lf 11879686313) (lf 1071967772794011722) (lf 11879686313) (lf 11879686313)) (node (lf 16174948559) (lf 9224119712466432475150) (lf 16174948559) (lf 16174948559)) (node (lf 139653413519542) (lf 882795694166409252) (lf 139653413519542) (lf 139653413519542))) (node (node (lf 50029859676187) (lf 8855220876281263800364) (lf 50029859676187) (lf 50029859676187)) (node (lf 138001394393259) (lf 7305649318299359805448) (lf 138001394393259) (lf 138001394393259)) (node (lf 1126021967399051466) (lf 90165456699412) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3375385) (lf 882798992701292586) (lf 3375385) (lf 3375385))) (node (node (lf 127005338443943) (lf 1125988426924900364) (lf 127005338443943) (lf 127005338443943)) (node (lf 5637767237) (lf 891789696731086860) (lf 5637767237) (lf 5637767237)) (node (lf 1712289) (lf 891802890870751254) (lf 1712289) (lf 1712289)) (node (lf 3539321) (lf 1044946171472969802) (lf 3539321) (lf 3539321))) (node (node (lf 59926403915789) (lf 130852689133594) (lf 59926403915789) (lf 59926403915789)) (node (lf 51132458688581) (lf 909804097791148044) (lf 51132458688581) (lf 51132458688581)) (node (lf 69276749652046) (lf 891803990382395418) (lf 69276749652046) (lf 69276749652046)) (lf 6862900447727854010392))) (node (node (node (lf 113261375783055) (lf 9371720695450234617886) (lf 113261375783055) (lf 113261375783055)) (node (lf 1515701) (lf 5239505895649074839560) (lf 1515701) (lf 1515701)) (node (lf 51132995624981) (lf 7453376396575170412558) (lf 51132995624981) (lf 51132995624981)) (node (lf 8523833403) (lf 1071946878650302500) (lf 8523833403) (lf 8523833403))) (node (node (lf 103364831715468) (lf 8855392020763685584954) (lf 103364831715468) (lf 103364831715468)) (node (lf 12685107373) (lf 7453250292487068925960) (lf 12685107373) (lf 12685107373)) (node (lf 8389369885) (lf 909820588183601172) (lf 8389369885) (lf 8389369885)) (node (lf 3457321) (lf 1071950177185185834) (lf 3457321) (lf 3457321))) (node (node (lf 57727112224777) (lf 1071945231530573838) (lf 57727112224777) (lf 57727112224777)) (node (lf 1035945575865450695) (lf 891789696731136012) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1958119) (lf 882798990016725014) (lf 1958119) (lf 1958119)) (lf 6346382602065745772560)) (node (node (lf 26941189349391) (lf 765703206922960934) (lf 26941189349391) (lf 26941189349391)) (node (lf 121509793800333) (lf 765690004797292558) (lf 121509793800333) (lf 121509793800333)) (node (lf 131407143362735) (lf 909834881834975258) (lf 131407143362735) (lf 131407143362735)) (lf 6641539521041959993372))) (node (node (node (lf 7674638256168252850316) (lf 7600896314765679738910) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12819292327) (lf 74768535683080) (lf 12819292327) (lf 12819292327)) (node (lf 14564384967) (lf 8781695092272004923406) (lf 14564384967) (lf 14564384967)) (node (lf 14020102025499227422780) (lf 7305793449980110340134) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 122608365592719) (lf 10805583898) (lf 122608365592719) (lf 122608365592719)) (node (lf 4228243487) (lf 9224263824355973709832) (lf 4228243487) (lf 4228243487)) (node (lf 6376054815) (lf 108858899480596) (lf 6376054815) (lf 6376054815)) (node (lf 3506497) (lf 909834884116725828) (lf 3506497) (lf 3506497))) (node (node (lf 128104984289417) (lf 127552006717460) (lf 128104984289417) (lf 128104984289417)) (node (lf 128106595147973) (lf 6272640659568023879692) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108608430249) (lf 108857154650134) (lf 128108608430249) (lf 128108608430249)) (lf 7895963147455695224848)) (node (node (lf 97318524510351) (lf 891806195512819754) (lf 97318524510351) (lf 97318524510351)) (node (lf 52232104501263) (lf 1044913185855029262) (lf 52232104501263) (lf 52232104501263)) (node (lf 1153054011731607728) (lf 1126010965704917018) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 8043555121041219354652))))) (node (node (node (node (node (lf 40134926016521) (lf 7600842270470639566876) (lf 40134926016521) (lf 40134926016521)) (node (lf 105015105904807) (lf 93469293559850) (lf 105015105904807) (lf 105015105904807)) (node (lf 114912858300559) (lf 765690004797341710) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980582629) (lf 127550597431322) (lf 16980582629) (lf 16980582629))) (node (node (lf 46732801155093) (lf 9150422816960100646942) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825639449) (lf 74772293779464) (lf 3825639449) (lf 3825639449)) (node (lf 5973385241) (lf 90162369576980) (lf 5973385241) (lf 5973385241)) (node (lf 14093889002893577404478) (lf 8781532975879558823974) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 1318945) (lf 88519813054472) (lf 1318945) (lf 1318945)) (node (lf 12819325087) (lf 9224281838754483224584) (lf 12819325087) (lf 12819325087)) (node (lf 14967070927) (lf 111057922768916) (lf 14967070927) (lf 14967070927)) (node (lf 3391829) (lf 1071964470836346948) (lf 3391829) (lf 3391829))) (node (node (lf 8560118005452542083208) (lf 10804740118) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 119310502125705) (lf 8560036924712169029644) (lf 119310502125705) (lf 119310502125705)) (node (lf 136905372803241) (lf 111056177938454) (lf 136905372803241) (lf 136905372803241)) (lf 7600833256674315042832))) (node (node (node (lf 42334217707533) (lf 9371783744745506291740) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288719405) (lf 108862456561734) (lf 3288719405) (lf 3288719405)) (node (lf 8781650092016033906830) (lf 738668411462385678) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114800311) (lf 7305676355290286866468) (lf 17114800311) (lf 17114800311))) (node (node (lf 31337759301653) (lf 9298239963929923944478) (lf 31337759301653) (lf 31337759301653)) (node (lf 33539064422427) (lf 882780298318921736) (lf 33539064422427) (lf 33539064422427)) (node (lf 67626206978075) (lf 111055640674324) (lf 67626206978075) (lf 67626206978075)) (node (lf 2105585) (lf 1125991174495682598) (lf 2105585) (lf 2105585))) (node (node (lf 98967590600869) (lf 765688911124316172) (lf 98967590600869) (lf 98967590600869)) (node (lf 1548465) (lf 7231763265011608305676) (lf 1548465) (lf 1548465)) (node (lf 1827033) (lf 107756703137814) (lf 1827033) (lf 1827033)) (node (lf 3482023) (lf 1126008766681727046) (lf 3482023) (lf 3482023))) (node (node (lf 26941055131685) (lf 137449758998550) (lf 26941055131685) (lf 26941055131685)) (node (lf 6040420427) (lf 882782500026875916) (lf 6040420427) (lf 6040420427)) (node (lf 62129722466349) (lf 765702099425329178) (lf 62129722466349) (lf 62129722466349)) (lf 8855419019271705673744))) (node (node (node (lf 43432789811215) (lf 9371927859933582409756) (lf 43432789811215) (lf 43432789811215)) (node (lf 16174686353) (lf 127554154201170) (lf 16174686353) (lf 16174686353)) (node (lf 16174948553) (lf 8560054940210190172174) (lf 16174948553) (lf 16174948553)) (node (lf 2040041) (lf 8560181053094384680996) (lf 2040041) (lf 2040041))) (node (node (lf 49481915793435) (lf 8043618181331607306286) (lf 49481915793435) (lf 49481915793435)) (node (lf 1126004373065261226) (lf 8781388844198808289288) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 137453853434058) (lf 765703198936973332) (lf 137453853434058) (lf 137453853434058)) (node (lf 3375389) (lf 8560181056392919564330) (lf 3375389) (lf 3375389))) (node (node (lf 126456052383911) (lf 747686058359308302) (lf 126456052383911) (lf 126456052383911)) (node (lf 125358554284229) (lf 882782497342144524) (lf 125358554284229) (lf 125358554284229)) (node (lf 15705358564) (lf 1071946878649925654) (lf 15705358564) (lf 15705358564)) (node (lf 3359103) (lf 9224444004624952574026) (lf 3359103) (lf 3359103))) (node (node (lf 95119232770189) (lf 1157532867380150308) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388872717) (lf 1125976880844521484) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192090799) (lf 1071947978161569818) (lf 132507192090799) (lf 132507192090799)) (lf 7379454317788934766616))) (node (node (node (lf 44533509398537) (lf 8855220868584682405918) (lf 44533509398537) (lf 44533509398537)) (node (lf 1499191) (lf 639585915622244360) (lf 1499191) (lf 1499191)) (node (lf 12544200349672429617172) (lf 9224263827654508593166) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 139105067163835) (lf 1071946878650515492) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 17044242358287) (lf 9371927876426256826426) (lf 17044242358287) (lf 17044242358287)) (node (lf 16980091061) (lf 7453367386077380771848) (lf 16980091061) (lf 16980091061)) (node (lf 14832804045) (lf 1125993373518610452) (lf 14832804045) (lf 14832804045)) (node (lf 3473717) (lf 1071950177185398826) (lf 3473717) (lf 3473717))) (node (node (lf 92919941079177) (lf 90170758299668) (lf 92919941079177) (lf 92919941079177)) (node (lf 1646665) (lf 1071933684510310412) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 93465736462358) (lf 15503777959) (lf 15503777959)) (lf 7600761199080276983824)) (node (node (lf 25841409253391) (lf 891803996489564198) (lf 25841409253391) (lf 25841409253391)) (node (lf 990904631520952460) (lf 78072573493262) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9372022478413690945710) (lf 1126007667169984538) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 7600770212876601507868)))) (node (node (node (node (lf 39585103085577) (lf 6863008536317934354460) (lf 39585103085577) (lf 39585103085577)) (node (lf 131404458746027) (lf 93469293772842) (lf 131404458746027) (lf 131404458746027)) (node (lf 131405532717255) (lf 78070828711950) (lf 131405532717255) (lf 131405532717255)) (node (lf 16711852213) (lf 137447141638170) (lf 16711852213) (lf 16711852213))) (node (node (lf 46182978224149) (lf 7600977379558972555294) (lf 46182978224149) (lf 46182978224149)) (node (lf 8120639513) (lf 738665108095549448) (lf 8120639513) (lf 8120639513)) (node (lf 14564384981) (lf 108856348950548) (lf 14564384981) (lf 14564384981)) (node (lf 17114816735) (lf 8560181054193896308774) (lf 17114816735) (lf 17114816735))) (node (node (lf 270353) (lf 891801246032773128) (lf 270353) (lf 270353)) (node (lf 17114325175) (lf 1125974681821265928) (lf 17114325175) (lf 17114325175)) (node (lf 17114587351) (lf 7248429076) (lf 17114587351) (lf 17114587351)) (node (lf 3539287) (lf 9224416979728653418564) (lf 3539287) (lf 3539287))) (node (node (lf 32438747504683) (lf 93469293232150) (lf 32438747504683) (lf 32438747504683)) (node (lf 119310502109321) (lf 7231889365801174908940) (lf 119310502109321) (lf 119310502109321)) (node (lf 9150666052579048063144) (lf 1126010965704917014) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 7527055287578597376016))) (node (node (node (lf 41784394776589) (lf 8043699236229295472668) (lf 41784394776589) (lf 41784394776589)) (node (lf 3288702993) (lf 1126008769299300422) (lf 3288702993) (lf 3288702993)) (node (lf 5436465169) (lf 7231871352502177021966) (lf 5436465169) (lf 5436465169)) (node (lf 17114652855) (lf 765702103854563364) (lf 17114652855) (lf 17114652855))) (node (node (lf 84628054252200188107210760) (lf 8043618178033072422952) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 67623924883483) (lf 1044909887320178696) (lf 67623924883483) (lf 67623924883483)) (node (lf 67626072694859) (lf 130849265893396) (lf 67626072694859) (lf 67626072694859)) (node (lf 3514795) (lf 1071947978162143270) (lf 3514795) (lf 3514795))) (node (node (lf 1368103) (lf 76971317141516) (lf 1368103) (lf 1368103)) (node (lf 1450145) (lf 639588120148426764) (lf 1450145) (lf 1450145)) (node (lf 1810649) (lf 127550328356886) (lf 1810649) (lf 1810649)) (node (lf 3539315) (lf 1071965570348187718) (lf 3539315) (lf 3539315))) (node (node (lf 59926403964965) (lf 107762944606234) (lf 59926403964965) (lf 59926403964965)) (node (lf 129207314800843) (lf 891789697536802828) (lf 129207314800843) (lf 129207314800843)) (node (lf 558507933760585772) (lf 90165456699418) (lf 558507933760585772) (lf 558507933760585772)) (lf 5829873772398985314328))) (node (node (node (lf 42882966880271) (lf 8043537107742221467678) (lf 42882966880271) (lf 42882966880271)) (node (lf 12483739828) (lf 130850541650002) (lf 12483739828) (lf 12483739828)) (node (lf 6107603027) (lf 7305793436785970806798) (lf 6107603027) (lf 6107603027)) (node (lf 2056315) (lf 909817290185850916) (lf 2056315) (lf 2056315))) (node (node (lf 33537051025429) (lf 8043618185729653817398) (lf 33537051025429) (lf 33537051025429)) (node (lf 8389107771) (lf 7453232278088559411208) (lf 8389107771) (lf 8389107771)) (node (lf 8389369947) (lf 91264968343572) (lf 8389369947) (lf 8389369947)) (node (lf 3490077) (lf 909820588720734250) (lf 3490077) (lf 3490077))) (node (node (lf 31338833174565) (lf 891801246435426318) (lf 31338833174565) (lf 31338833174565)) (node (lf 47284235075655) (lf 1044912086343401484) (lf 47284235075655) (lf 47284235075655)) (node (lf 1876165) (lf 891803990382395414) (lf 1876165) (lf 1876165)) (node (lf 3506559) (lf 130849266565202) (lf 3506559) (lf 3506559))) (node (node (lf 6936768500368374268044) (lf 909817293339967524) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939109294114947084) (lf 1071933684510982156) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203907735727) (lf 909820588183601178) (lf 140203907735727) (lf 140203907735727)) (lf 8855211858086892765208))) (node (node (node (lf 79724190736521) (lf 6862999530218191224862) (lf 79724190736521) (lf 79724190736521)) (node (lf 1396149973103861782) (lf 7305550239107557474312) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 1761367) (lf 8781559984283183562766) (lf 1761367) (lf 1761367)) (node (lf 1144052860663447738) (lf 7305676356389798494246) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 52228882915343) (lf 9298140910026889052236) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228341815) (lf 8781532959386884407304) (lf 4228341815) (lf 4228341815)) (node (lf 14832738461) (lf 1044942872669356052) (lf 14832738461) (lf 14832738461)) (node (lf 3359035) (lf 891820483862380612) (lf 3359035) (lf 3359035))) (node (node (lf 101716168335497) (lf 93469293232148) (lf 101716168335497) (lf 101716168335497)) (node (lf 40136939708425) (lf 7305649320498383061004) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129453998121) (lf 909834881834975254) (lf 62129453998121) (lf 62129453998121)) (lf 6346391609265000529936)) (node (node (lf 34637770711055) (lf 91270270517286) (lf 34637770711055) (lf 34637770711055)) (node (lf 52232104534087) (lf 738668406630432782) (lf 52232104534087) (lf 52232104534087)) (node (lf 62129856946225) (lf 108858899480602) (lf 62129856946225) (lf 62129856946225)) (lf 8855148809891132719132)))) (node (node (node (node (lf 92369178460297) (lf 7527109337371195686940) (lf 92369178460297) (lf 92369178460297)) (node (lf 131403384938639) (lf 107762944720964) (lf 131403384938639) (lf 131403384938639)) (node (lf 131406606491847) (lf 1125977980355690510) (lf 131406606491847) (lf 131406606491847)) (node (lf 15369674933) (lf 7305658340891777351716) (lf 15369674933) (lf 15369674933))) (node (node (lf 47832447000599) (lf 9298086841542593069086) (lf 47832447000599) (lf 47832447000599)) (node (lf 16711622839) (lf 909801896485765128) (lf 16711622839) (lf 16711622839)) (node (lf 14564368585) (lf 7247937556) (lf 14564368585) (lf 14564368585)) (node (lf 9445881521099197104318) (lf 909818389697478694) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1319057) (lf 74775448403976) (lf 1319057) (lf 1319057)) (node (lf 516153) (lf 1125974681821478920) (lf 516153) (lf 516153)) (node (lf 17114587295) (lf 1071984262045827092) (lf 17114587295) (lf 17114587295)) (node (lf 3408225) (lf 909835981883523142) (lf 3408225) (lf 3408225))) (node (node (lf 102816082665643) (lf 111061479538710) (lf 102816082665643) (lf 102816082665643)) (node (lf 7969930299079227113608) (lf 8560054939110678544396) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040943819) (lf 137447141425174) (lf 16040943819) (lf 16040943819)) (lf 8043618164838932889616))) (node (node (node (lf 112711552966797) (lf 8043735265026314502172) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702697) (lf 111059332120650) (lf 11879702697) (lf 11879702697)) (node (lf 7583965201) (lf 8560036925811680657422) (lf 7583965201) (lf 7583965201)) (node (lf 139654621610166) (lf 7453367401470543560740) (lf 139654621610166) (lf 139654621610166))) (node (node (lf 118759605141657) (lf 8855419032465845207080) (lf 118759605141657) (lf 118759605141657)) (node (lf 11585104751532957843482) (lf 6125057697579801018376) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 104576584825608357357895706) (lf 882795691481792532) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3457297) (lf 7453367404769078444074) (lf 3457297) (lf 3457297))) (node (node (lf 3624206375) (lf 1044923633632083980) (lf 3624206375) (lf 3624206375)) (node (lf 46184589230149) (lf 747674506507747340) (lf 46184589230149) (lf 46184589230149)) (node (lf 1777873) (lf 747687700647411734) (lf 1777873) (lf 1777873)) (node (lf 3449251) (lf 111057922834506) (lf 3449251) (lf 3449251))) (node (node (lf 59926672416805) (lf 17247649818) (lf 59926672416805) (lf 59926672416805)) (node (lf 128657491869899) (lf 9224263826554996965388) (lf 128657491869899) (lf 128657491869899)) (node (lf 69826572574767) (lf 1125990074983677978) (lf 69826572574767) (lf 69826572574767)) (lf 8043483061248158040088))) (node (node (node (lf 113811198828687) (lf 7600833264370896437278) (lf 113811198828687) (lf 113811198828687)) (node (lf 1387141674337476628) (lf 1126027460996972648) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 48933972369477) (lf 882783599538503694) (lf 48933972369477) (lf 48933972369477)) (node (lf 8389615707) (lf 9224281854147646013476) (lf 8389615707) (lf 8389615707))) (node (node (lf 85837127663781805736280084) (lf 9298077849736501100602) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4094009373) (lf 9224119709167897591816) (lf 4094009373) (lf 4094009373)) (node (lf 6241820701) (lf 1125991174495322132) (lf 6241820701) (lf 6241820701)) (node (lf 3490079) (lf 9224281857446180896810) (lf 3490079) (lf 3490079))) (node (node (lf 57728185999399) (lf 78073983287310) (lf 57728185999399) (lf 57728185999399)) (node (lf 5772001351) (lf 747674506507796492) (lf 5772001351) (lf 5772001351)) (node (lf 1908967) (lf 91266713174038) (lf 1908967) (lf 1908967)) (node (lf 6862873421732043227152) (lf 9224444021117626990696) (lf 6862873421732043227152) (lf 6862873421732043227152))) (node (node (lf 846771849111306380) (lf 1044925284308811812) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 112713566560397) (lf 78067070566414) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407411798191) (lf 1071950177184858138) (lf 131407411798191) (lf 131407411798191)) (lf 8043744270026546003992))) (node (node (node (lf 97316510998665) (lf 8043600158137004769310) (lf 97316510998665) (lf 97316510998665)) (node (lf 12819292327) (lf 8781289765007005958152) (lf 12819292327) (lf 12819292327)) (node (lf 47834326425623) (lf 1071934784022396942) (lf 47834326425623) (lf 47834326425623)) (node (lf 2072701) (lf 765703203366191142) (lf 2072701) (lf 2072701))) (node (node (lf 86441664369572614550798358) (lf 9298239993616737894484) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4228309039) (lf 8560181037701221892104) (lf 4228309039) (lf 4228309039)) (node (lf 8523604059) (lf 909835981346619412) (lf 8523604059) (lf 8523604059)) (node (lf 3408193) (lf 9224263857341322543172) (lf 3408193) (lf 3408193))) (node (node (lf 128104984289445) (lf 10805198868) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729259970569) (lf 738667311950757900) (lf 57729259970569) (lf 57729259970569)) (node (lf 65977744687144) (lf 1071964470836232214) (lf 65977744687144) (lf 65977744687144)) (lf 8855148803294062952464)) (node (node (lf 91277957943850287122169870) (lf 882798990016725025) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 52232104534031) (lf 891790796242731022) (lf 52232104534031) (lf 52232104534031)) (node (lf 132507191877809) (lf 1044946171204288538) (lf 132507191877809) (lf 132507191877809)) (lf 6862945485923151052828)))) (node (node (node (node (lf 900812294652559497) (lf 8043618171436002656284) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 8781442908838841073806) (lf 1126007669787672644) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8191291231262545068174) (lf 7305649321597894688782) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 136354744402100) (lf 747687705345048612) (lf 136354744402100) (lf 136354744402100))) (node (node (lf 47282624069655) (lf 8855419026968287068190) (lf 47282624069655) (lf 47282624069655)) (node (lf 12416524441) (lf 1125974681820774408) (lf 12416524441) (lf 12416524441)) (node (lf 16711884953) (lf 91262015455252) (lf 16711884953) (lf 16711884953)) (node (lf 1056881) (lf 9224281855247157641254) (lf 1056881) (lf 1056881))) (node (node (lf 3490021413) (lf 88520081489932) (lf 3490021413) (lf 3490021413)) (node (lf 1564857) (lf 639588114645499916) (lf 1564857) (lf 1564857)) (node (lf 1056857) (lf 1126030756914511892) (lf 1056857) (lf 1056857)) (node (lf 3514795) (lf 9224281872839343685702) (lf 3514795) (lf 3514795))) (node (node (lf 128654538801323) (lf 127554154201110) (lf 128654538801323) (lf 128654538801323)) (node (lf 8560262142083443753096) (lf 7305793435686459179020) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15772246187) (lf 130849266565142) (lf 15772246187) (lf 15772246187)) (lf 7600977371862391160848))) (node (node (node (lf 112161730035853) (lf 9371909845535072895004) (lf 112161730035853) (lf 112161730035853)) (node (lf 11879686289) (lf 1126010965704917025) (lf 11879686289) (lf 11879686289)) (node (lf 14027448465) (lf 7231889366900686536718) (lf 14027448465) (lf 14027448465)) (node (lf 2039929) (lf 8781532974780047196196) (lf 2039929) (lf 2039929))) (node (node (lf 50031738724379) (lf 8043618180232095678508) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819325099) (lf 7453223270889304653832) (lf 12819325099) (lf 12819325099)) (node (lf 122060556427466) (lf 1044925280483049492) (lf 122060556427466) (lf 122060556427466)) (node (lf 3424537) (lf 8781532978078582079530) (lf 3424537) (lf 3424537))) (node (node (lf 127005875364007) (lf 88520215658510) (lf 127005875364007) (lf 127005875364007)) (node (lf 117111747322053) (lf 1044912086343385100) (lf 117111747322053) (lf 117111747322053)) (node (lf 9445732885817342951584) (lf 909817289648668694) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3391869) (lf 8781695125257353756746) (lf 3391869) (lf 3391869))) (node (node (lf 59927477723149) (lf 137449758998554) (lf 59927477723149) (lf 59927477723149)) (node (lf 59928551710789) (lf 9224281840953506480140) (lf 59928551710789) (lf 59928551710789)) (node (lf 69276749652014) (lf 909818389160312858) (lf 69276749652014) (lf 69276749652014)) (lf 7822131139562495524888))) (node (node (node (lf 927837191354318991) (lf 6641611579735509680158) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12685058213) (lf 630578720125583368) (lf 12685058213) (lf 12685058213)) (node (lf 46734814781461) (lf 891790797048430606) (lf 46734814781461) (lf 46734814781461)) (node (lf 69827243499579) (lf 1125990074984054820) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 120957017759884) (lf 8043744288718243676218) (lf 120957017759884) (lf 120957017759884)) (node (lf 12685107357) (lf 765686708946944008) (lf 12685107357) (lf 12685107357)) (node (lf 14832853205) (lf 93463991631892) (lf 14832853205) (lf 14832853205)) (node (lf 3457327) (lf 1125993373518938154) (lf 3457327) (lf 3457327))) (node (node (lf 89464347826477860678582280) (lf 1125988427059118094) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 117661570236615) (lf 909804095509053452) (lf 117661570236615) (lf 117661570236615)) (node (lf 16040911047) (lf 891806189405683734) (lf 16040911047) (lf 16040911047)) (lf 6420169578360718196752)) (node (node (lf 26941189316623) (lf 882796790993436705) (lf 26941189316623) (lf 26941189316623)) (node (lf 990906280989769924) (lf 882783596853755918) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 140203773255855) (lf 107757643005978) (lf 140203773255855) (lf 140203773255855)) (lf 6715326497336932417564))) (node (node (node (lf 7674638256168252850312) (lf 7822257243650597011486) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3825655861) (lf 738665108095533064) (lf 3825655861) (lf 3825655861)) (node (lf 14967038151) (lf 9224416950041839468558) (lf 14967038151) (lf 14967038151)) (node (lf 16980599005) (lf 7453367402570055188518) (lf 16980599005) (lf 16980599005))) (node (node (lf 104464343359630) (lf 93469293944874) (lf 104464343359630) (lf 104464343359630)) (node (lf 8523341871) (lf 909801897023062024) (lf 8523341871) (lf 8523341871)) (node (lf 8523604047) (lf 1071965570347876372) (lf 8523604047) (lf 8523604047)) (node (lf 3522881) (lf 8781560013969997512772) (lf 3522881) (lf 3522881))) (node (node (lf 128105521160329) (lf 7248027668) (lf 128105521160329) (lf 128105521160329)) (node (lf 110514274869385) (lf 7231871351402665394188) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789388489) (lf 1044943972181000214) (lf 132506789388489) (lf 132506789388489)) (lf 6420241635954756255760)) (node (node (lf 131403519221931) (lf 909820588183601185) (lf 131403519221931) (lf 131403519221931)) (node (lf 61028197523471) (lf 78072573509646) (lf 61028197523471) (lf 61028197523471)) (node (lf 9445818464106941382832) (lf 127550328815642) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 8855211860285916020764))))))
set_option maxRecDepth 524288 in
private def p35492 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19fc33950838bd21792840c065005d41fe0c8814b03b6051283ec1a5025941ee2ca855f0e4541e616e81d4a0ef1abc3a750758cee17a42d450398aa60d22817c1b3078616c2800c3eb07493fbe1d28f9986ce1d261dc83448e830dfc00c473787860e92397c251023d1cb61f983568e571c9438c46c982161b22393c2f51fdd1aa634d86a88a3b042c28e471f82163e62380c4872071190e34e864281b3042c06c40d78216035a06dc10b01b51a2634c86888d171a6434546878d321a1a320c69d0c8101b6087806c8163043405840ad821a02b2057c10d015d19f634d867c8be31a7c2f846d18e021b4236bc71f0dad1b7e39386de8e371cdc38d470d8e6e1c32390c7410e411c0e3a087028de31d0437847118e921c42302c72f0c091c8639586048e371cb430245238e42148a38cc71b0a451c5e38c85228e2b1c5c29146fd8e2a148a18dc6fd06351bee37d831a81ef042407b40f9821203e2035c10f00d503ee08480fa9ff704548174fe585ba3f92034c10f00d13fce34f90008d4f0a647f94081822e020203dc11700f501fe08b807e80fb045c03e40df8226037a06ec11301b9040e08881028bff1a9c2ff45fd8d4e17f22fdc6a70bf517e635385f8816b045405a40b7822a02da080c1110201041608881048d2f1a8434b46838d461a0a7f5c52b1ff53f3e2728fea8df3057c18d86f90db71cdc36d46ff8636148c7e786fea0e713bc1ef46f586360acc37786f4a0e31bd418d506f86361c0437f506d8abe106c1b2506b80de00f2213c06f00b510860f981ed1cdd089621385290841087e10f8321044941a60738892a0cf0824030506584120522831c5eb116d41862a48546a0bf054c08d505d838e0fa282dc4b507514166066802aa0af11dc1ab452b8a821a9435186a10a5618e4124861a8a5718cc295500787d60d5a295c5630d4a1a8429c852b200d41561578194a0a70fac1d4505188de0d5a827c5410689413632888e4a09707b40ca50498366064a823c36d067141160b38128a0870a940ca479f854a064a3c7c78f0f3e012c3b950418aca088a3c8d03f0eea012c3c8503f808e0124432503d896a0e9a81dc0e700a540e60858085051602c21cdc6110a8d0e661cc8537073540de22084e10a7d17ce34f85f281c7044c0714fe5832e3f92802c54b200940d6292852907c940ce2b3855f04451ade29186b701f540c6087802509b6036a817c495016d0a3610481a282c30a340b0502d87ae00ea35cc71f0d7101a6119843700d140ae2a4901ea0530dfc1a2502788aa1862367c71f0d9d40961bf801c91cf167c2a348478b3e3e12413c8e7108e209c06087f491cf409444580bd11cd3e4e2a3856704451b6619f83e88d631ac436c45f59f2617d2812c0bf01762292811c2af032540862dc8f948e7f158c2a346a985b2137433e86a90e7d407e2ab85468dbb1c9c36e4ffb8d4a3fea35fc7370d7d407637c831aa037153c23650198252405e0a581349fe33fc418d5015821a02c403690138d7e1cdc35a46e98e921ba2808c02107d11b0e38f86c2a01f148c03486ad0e351ade36987148d5b1ab435b46d38e921b4a806c1670e69402e01d81d88c8b148c3228fcd0e3140262a8861aa00f120431c500587220d1235dc6b10d751cd62a8812a8d570c6c37c86ab0e6a1902392c6ad0e49400e2a78346a00308cc21b85f49fff1d0439f4ffd88ca1c1c39946c58d621b127fdc6a10c6d3fe62ae85e09fef157c1b24ff5814a00427f9c23d024206027f8cfcd0df11b2636480da8e3b148c38e84669fdf1a64265865f1fdb148c34487470e293fae17280e1822603827f1c11309ca3f8a7f4c11305be0c0c1984fe78aa604aa7f2c23503a93f8e283853e9fa310ec2838fdb1fa214fc1d584970691180635384470c013f86295852d06613f7e2be85830a8d3f7635386009fb7137c27083488def1bdc18d4fd98bd617027e8c43b1fa214fa7ebc55b02913f563448fc99f920c6a7e9c12103153f461bd841e9f9f1ac43904fcd8d561cd2364c5230d921d0438b4fcb8b2e151a38ec7170e0f1d0438346af8d5e1c742914fc98dea1d1e3a487469f8f0eac25f4fc59cbe12c472b46e38e821b8a354c6a90e6619027e1c5290a6213024e3c9c7138a0cc27e0c54b068d3efe10381a29f7b0b0413b824e9f77159c2a34fb98aca151a372c7370dc93ede2ce8546816704540594fb58b2a3eb27d9c263049d3ec61dc83a48173045405c40ff82220c1c07f4faf8b2a3e9a7d6c55f0a8d3eae133809a9f5316647d3c55d0a8d3e960ed8f9e9f47167c1db4fa18d1a157431e4f9f8b3a3e7a377c7490ddd3e7e16281a29f3b16542a34f9b8c8e18ea7ccc69b09ba0c6c06d86f71f2f1d043644f958d3e17cc7c9c31b0e4a1c9c37d4f918d361a7c2d54f8f838e00e2391c5510a8d1c2e3a4870a8e0b1c8c365c7490e09147637186e50d521aac37b86cb0636147406d4f8d83ce06527c5c0e501913e2607380c89f0f0d9c1a94f858a9e151a7c1c3d706913e0606680c69eff052c2b94f7d83d206427bdc5eb02a60db44594f7983e604e27bbc36d06a5024606680909eeb01bc02e4f7383ce04d27b8c3b9074d3dbe19f83de9edb18dc7b5c26702713da60de83c31ecf03340184f65877e0cf27b1c3f106ad3d860f481949ebf0fc41d44f5d88de114a7adc5650c6d) (ReplayFast.packedGroup 6 0x15040bc8331038a0f9c0d041d787120d820e9c1d3064e075a915c3ff1eed48a611984370be5404e147848d015e404c0355227808a0bf407d43bd87760ef438b5225852608dc09d8188a4470a3c32041058a2e0412827c3d7209d48861308330a43f125c24783628397072c0e68330a43b159c1098059061a052290dc411076547968f291070bfd486630091071fb9485e2b391a906ca12441cf51ab847646ac8f291a8a42b165c20a83b2811702940455213887a17e2908c14706160a44295520f89c61a0a906c207066113b60e384eca41715348aac5571f6d13b60cf81a1231e455224fc4ed093d482611c805500f9481e29283e8a40b167c18983090345480e2cf830b0606068a24fc49f0d060b840d052018bc247fe2f391fd84763f7281cc55320720ed41a284970a0e137c21d853ea3f7167c1d98fa323f30d841b290378a0a40da8fbc5eb0b5947c61e08338a2ab071c8aa91e723e204b28fac1db033d47c616d91f0a3e716640cf51f1846e0cc2071c4ef01c547be1dc802ca3db13ac07151eb82f204aa8f4c3770671479e0e39155053204b28f2c4470bfd478e0b391dca3c3158410b8148a3bf139c29f51dd82520b8c09543e785b604b21f1c3e70a620f8a289c5130d2d476e16f8038a3b30dbc19c51d7854216040c551d582de05028e9c567029147462c5818aa39f0db419d51cd83460b740cf51cb83f609140a251c982e6051281bc491206d0af615e81a087ab0f541bd853ea38f167c8e2c567034605148e1c19f06060a4c8dc51c1834646e40cf51bf87f20ea28dec5150a2e179a8ddc59f034146e611e82dd066146de4c48905236b045c08a8167002d46ce08b81112363082402c51af87720cf28d6c15102691ee6088811506ae04dc04b80990f7146ae21e85d1047617fa8d4c56706c1469e22385f8a34b144408051a38a1a14fa8d0c55d0d1a18d28cfc3070a16040a8cec06f20d600ec8cdc2e901c146662cd83b4a32f1654892c55520c1148628d851f0a42195417a9124a32b167c0d1819f05ba08fc0ec449f85d61a0a05cc49f054602e22e5c261049d15fe24f80b68af315fc2e385470af2172c2ff45c78b8e17f22bfc57f1fb9464e7ee85fd0d0615e42ca9060a3230b9c2a385950d05463e0cf83050341445e01f803b047e01fa847c053211e02820b8c17104ea051a295c52b222d40de29590369fa314ac7e84fe38a563f8a7f4c52b1fd114fe295853e866314ac198518d87721bb61f583b28daf1b5c376518b8a72228a8c4c0bd10493fb60b381469fd710441db46a58a060c047f646a38b6a0e92295c52b0d4a1a8c30d82491fd5461e4178891017623528bad1750ff546163ec8859017e214a8c1c3eb00a5460642a917d0f0945fe0378018a2fb011c1d246cd81b201a435686cc814f029c37f517b83b604d28bcc3bf074945de1f88352a2cb06bc08d46a187d60d4a29cc8e501762112299c1db229d14ae350852b0a9e1a9435185390a66459431b5175817a21528b9c0b7003145c60b9821ca2df052c08e434186820f7a8b6cfcd0e2d45ae357873b0c81436e86d833aa2d30d9c19d5167877200fa8b2c46d049218728b1c88110ea025c3de516183b6014a8afc653111545760d78192a2b70f5c1d9515983a200e28abc46f06a93dfe2f58f7ea2ab071c0945153a1461c528a8c12103a1453e0a98134a29b054c09b514b83e604d28a4c1a50235451e7ff8714a28b07a409c514380c6003a8a0c1e9026944fe0d6811aa27b059c0a2513b85d2075289cc23b0bf944de10f8221046e051a89ac31102090d7624b848f06b944ce2a7846922630dec1a3512f86ce1642896c06100b644ae11c8080a123076c848512987e20e92893c513083926864d0899f0661449633e91239ffe1bda87ec54d02f60e2487e812906c2090486c51218aaa151a88fd07d0325447611e81d4a2370fac2f351198206018288bc2e3046a0cc288ac55f06c124d649a8931066126de4db89b50661444e30a8672a22314d429e8113022e0f7c01d510f87860efc5bf510d893602da885c2410bf944162ad9104a213099c09b5107887a0d82882c1690289440e7e4868aa2030ddc84f426584ca1cd287fc1b3005d43f62a6817b0712164287dc36721f311bc1b150f787720d2287ac54106c13f061c88fc0a1e7076c0ca509ba1360ce2878c1db2075102620490cca1df0fcc7f750ed86ce0d527f7cfef06a543ae01d823505d20742874c0c100a5439e2a5837d0689439622a833ca1370d9c84d50e386ce0d12870c29f0305437e2a78344a1bb3a040f38c52a1b70d9c1b050d9887a17f286bc391216943562ca8f84a1a717ac2ba50d180b608e410e50cf86fe0d1a866c37906c1432e2ac837d06c143260a8811aa18f07b40c850c18ab24302379c6d70de543160f38138a18704c408d50c186fa0d8a85fc54b0a8d42f61b38455068d42ee12882a5049d42e625083a6a16f079c0c850b580de006a859c37306a942c61dc85a7068a0d9c2ba50af87e60e9204fc0a5013d42b633b85b0a15709940b28734a153154c09650a789e20bb407150a58e66428e7ff867ca1430f741a4509f877e0ce284ec1af2125426e8008360a1330efc84bc45f067942560a5811aa127057408d509184ce0522847c46f211b0fac1b2508b829242260ed8190a10f0d9c1f58360a10b)) (q (ReplayFast.packedGroup 6 0x44c05788450d0604443f682f3022e1dac94a853d065e210c147848d09aa3f744208233086e19ec331868705960b243fe880d0c26151c09e87f9000615b4321873904c61ab40ec802100d904f61968329065e04840e88183027a068a343c113022e1dac119848d051e1a74083906f0e7a488a33dc113022e1dac197853d015e211494a8843051e123426a8fdd108208cc34e853506521a0c08887ed05e6019c0838675104e16742ca850309fa0a9c7ea44fd942228342f58a0e89ab044c421869d0a6a0ca434181110fda0bcc08b876b020e14f41978569232e152432185fd0e7a2104119906f05960b243fe880d095a19d42a2859d22a2163a256c663205502be08881130fda0bcc94a82cf015e210c147848d0d36044c08b876b00ce0444083853d095a15a432187310e7a1d1c837822f045608cc3fe88091082442c2e785b30d0e209a256c69b0226045c3b581070a7a0cbc7ee8835108102be167869b0cee044408987ed05e6045c3b5929500ce041c29e832f015e19c44138a59095a3f7452b88410bd608cc343874b0ea23ffc837867d050e1354406860f106d12b60338113022e1dac2538919000a000c414858b0ff1129e08b811524a2162c00b447b803e000c48c42a98b2a19ca057c2cf0d36044408987ed05e6045c3b5929500ce041c29e832f0c4e204c0498283134e1a342fe8841046641c4374826e80cf14b408983230c9e413434b855d0552189c3128067015e0abc94a84a7017620ec409809908f5129e0888877113a025c23dc98f049e166494940af8222045429a83290c9e1a0c08b8107022614f419788830f2e239440f87d111be233c34d84dd05b2120c27e828305f2191c7ee88e1046610dc37f40678c9e14b419186970a6a0ca43418111020e045425384b3095a402c33c87b70d36019c05e87b322c6220424187170e1a11ea033c69b0222045c08381130fc21d94407881d01260a0c17c848308f6268c387870b0cf61b1483886fd00ce02ba805c11102264622154d04d0a6a0ca432786830222044c154900b2313030405f865b0fe5402e327852d06461a5c08b81130f7a402c3d980bd0eca10dc21788210b9a2062805c679091a0a3c29a83290c9e1a0c3db869b095a129c443c10722d5208e08b81110ee208cc44247bd8222044c44380bd10451ede088811320151ece08b81110ee210dc21788850b9a21f233cc111022604543d980bd0f790aa6327853506521a0c08b8111020e14f419781150cf23f743db82a911061e5c47287d111c6238434d880185b20a3c246823310021aec362906f01da03a4156c069019a02b2154c1170222041c15482ad252a02ec45088a30eea462444f47b7822e041c0898115103e2114421876b0f6e210415482ad23131a6c147848d106b08cc35548018e7a190233cc64f0a5a0c8c82686970a6a0ca43418111022615a48c482a9055a19e4400884301762282400d295022e041c089869d051e123432187310e721cf4374872520de4a6c8c592290176140427e80eb0ed620d441d826f0456177c3188800a45316cc08b81110eea48a4115889f0b9e219294dc5b3022e044494d80bb0eea48a4217889f0b9a224a94dc5b3022e044c3b59229085e21042e688348cf30abc29a83290c9e1a0c0888113252e211433c8a0f2533166481552978176137445152958222044c08a87c101761eda8c5c69d0c8b0a3c2468644a31316cc08b8111020e044c08a88830f2e239440f87d111c61a6c26e828f091a190c39c873b0e4a48a447085cd11b2140421786ae8b0f14f419785871fb941360888113209a209a37dc06b0d5a1bea826c5350652193c341918b231241328c5c1110226197c32a918aa31304440898653201746244444ff9822e044c194832f201516064d9891f078626ea101c27b0ac216543468fa10c6e4a4424992951f7a05240a3854704060a842c083311fc23fec08b84810e46475c90c801906b23fe294ac27b0b2a1a342b08637252718342a35291857648bc173824ea51f0f5c8ad83b524363f441a2528d81120cf2945c4a1076d456619783290226045c8ac50418626176c8205289846a0762943c4e523354a1615c81a0a50714142405281821a042423b809ca4ff042c08480c4a4fb08240a2527b830a062c1499064a4f316642f2527783da170293ac511020549ce2cf83b2a4e308fc040526f88d211ac29f526d8b3208440d14ff79fee40dc88a526b876a10e41db526986fe0d8a933c20d03fa0cc214ec619053a1882932c3d70761498e2cb83b6a4c3155c85f46f39f3e0b148dd82350de60cc492fc27304ba093a379c59f0586481433a42b585e60ad437980f88b2315641be854b0b21497610e8058a4b706f408d5259822e044c01d525784f6474a92ac603145d494e3468ff88e6b098c39a5251822e045400c524f86ce052c2c9484d822e044402d47c78f8e0254426524d922a0dcc523524b822e045400b5249822e0444923c41100b5491608b8111022600ec1d5805a9fbf0cb408b832f022a005c00c8fdf0305490e323861aa483098c310523f822e044402c523d8d7e407291dc3b9067148e616c867ca46f155c91b46b58c863f3435a52378a9248ca91ac33b010e0472919c6470b2548c613d8146a45f0aec3375209887e4822916cae916120db457a429185320a440a343e78a8a) (ReplayFast.packedGroup 6 0x1d9403381110a7a0cbc06988210bfa3f742e385cd1006017c022919712bd034e0578113015a02f433c806701a603b406a87bd0c4e203c049868d134d03562d98117022602f43b28803008a10dc119869f09f219e4083848d01aa1abc37e86e10e521b4c0fc85f3244e15b4049813681ab044c08b8111065214d426784a3104a1a0c33180d50bb2017c4aa40ed815a02f408980d31006045c3b284f90cf214b4191869701da1ef424680ef099e209433180d5244618b43178731103a203c3698099244d034e05780ad09f202f433c852d02260cbc19180d30d2e03b43de848d01de133c412866301aa488c31690410c5e1cc440e8043101e1b4c04c80fa81df02b433c848d051e045c08980bd0eca10dc34f84f9110d03b61918113017a19e41968329065e189c4078093134626942f586471341034e08b8113017a1d9421b869f09f219e408385b30baa176c2ef8819008e035406987bd0c4e1894407881d0126120c35b40d3891a034a06ac113099e132c412839b1035034e08b81130eca10dc119869f0a76041c29e86af0dfa148c39486cb0d7617cc200806b0ad215ac1a58001073a2052057c117022602b405e87650cf2019c0888319060203b407482fd05f2209c401880f0b8e189c41087bd086e404c00187f70d7e04ec09986870d1a27d2056c111022602bc44180ad11c2034c18082fd104e171c46340d3822602bc40f8111110614f419780ad11c217f47ee80cf0a720b6426e85b3022a1f4409e88e3091a0a3c18b81170f2e019c08380d3104e140c345874f0ea21abc837842f045623642e888c681a714f419785fd022e1e5c0888883020e171c2e688c711b208ac280842f0dfd03468528642819f0ca429a91970d0502b608a80af0fa204f4471848d051e0c5c089881f022e1e5c0888883065a041c1948535065e08cc21b88010a721a0c06880ad05a60b5c06780d3119a22fc80a86130002000c45781210d4e062c0e8855b1f6d034608a87d1022e1e5c088888302260c0407680e905fa0be44139013118e233c25680010006489445740ad81de10dc11986ff0636034406a86b90d8601a407380ac81df08cc07880ef01d60c6c35c86c3055904f618b80af022a1f4408981170f2e04444418067066e04f41458283050e22bc46788cd0b0e189c4708827086e140c08a87d10226207c0888883020e183c30588db0a72135c2439152862f02bc088888300ce044c29e832f0d3e1a6434d890111c2209c29c81618cc617f47ee85c920c104f605784d5066e04f408a87d10226207c08b87970222220c033810706361bdc3618fff062e22bc001870102c2236a18bc0af09aa0cdc09e81170f2e019c2c38317086e238226ac1111106044c18082f9104e189c4674337822602bc40f811111060b4c16c88cd0c1614e218bc1150fa2044c40f81111106041c18d86f70d863ffc0b088db09ae121c04286ff01d602b2165c6c30d72122c2be41618c1214e426e867c827b045c3cb8231046622bc2c388e0815f019c08b8111020e4a5405780bb059a1dd409e851f0a36121c245848d11322234450816105960c5c83782310466213c2c4889e862f0444143860f10e10b2e08887450c1219ea0b0c11102260bbc17a88770c4e209a09ec111015e02ec08b8775059a4a540338107022604f4427800304620a2c18b8827066e227c34f843705960bbc43b8627114215b40b086b500d905861458231000604440898329065e008401180cd230a02c40ec86c102321b740b042cb851608c4001831b05961ae426a4337822e04443ba81070a7a0cbc2fe85cd0b8e224c02f8865085e40fc17888f90df50c5e94a828b022e044405d87750462000c16681070a7a0cbc34c82f5059641bc18d80cd0ea21ae40368519086e1a2c44f85b30bf904f608880af0176045c3ba929500ce041c0898337027a0c5c141828f050e21dc45088710b0e227c21b8627104e18ac44e84fb0d121d3c357860b252d04f605780bb0222019c089813d05e20bbc17a886510ee209c35f88a30222189c35488a08d0f14b419783230d0d1afe09d832d065214d419786830cc612b40c1862f0e451a1e34b821d0b9f167433945c78a7a0cbc2e785fc827b02bc05d8337022e04443ba8067020e044c194853d0a6a0cbc09e822b0466219444f85c70bfa16242d985d10b9e223444988270cea10d427f86830d164a5c83b413d815e02ec088813d10e24a5408b8775020e0cdc166901d0d7e0c6c35c857d0d9e41bc38487450d0e185444c84d708cd04f608380af01760cdc166901d0d7e4a54041813d0161119e04290310672119a343c0af059a02ec0338111252e19ee33e88a28b1314f419785891fb915f6002843501621356066806c866f044434f869d113e161c450413d822202bc05d81170eea4a54194853d0a6a0cbc002888d027a1a7c34d889f2326228a09ec0af022202ec94a81170eea0014446800101060b34033853b020e044c29e853520de0c6c38486cf2062461c09e8899066e0cfc50f839f07be160c2be82598b36151a09ec53d0a6a135c06d802107d20ccc23340afa52a0cb408b8111020e044c19787ed0ed60bcc0578845027a182c304880d106e0b241438087090e23ec16587f90b0e2104119901d0d7e1b9405882590002001408c91d110510b2e0018231247a02c209ec5350652))) (q (q (ReplayFast.packedGroup 6 0x1ebc069839b0fba1fa4043896280d3044408987ed0fc2019c33b865b055226fa033c11102260ca429a8067015a02bc06080bf01a201a42d980bd104e03c417a86830d161fcc3a584cf059e428a05ec0ad015e030405f80ef00d20344089811702221d6c05e87ef086e1a7c0338107065214d434686830fe6133c167915280d3044408980ad015e030405f80bd0fde04543d780690a8a0484316902b0c5e1fac3ef8097134a268c2f5899e824301a42a28113015a02bc0608117022202fc3ad80bd0fde08cc34f81150f5e019c08383290a6a209c33a82f50d06296452d87f30bd6133c167867d14ae1d142ad906f13ea0a2c141813681df044c08881150f5e120c24687eb0c4a1fc2034c0d1022602b405780c1022e044405f875b017a1fbc21b82330d3e04543d78067020e01a43f984cf059e19f43a186af090e120c24687e90fd61fc430786250fba209c143852080d3034408980ad015e030408b8111017e1d6c05e87ef086e08cc34f81150f5e041c19485350d0601a430586150c261fc43f485471f6e0a3c24684cb0cc61c5c35788271f9a0bd4321831b0ad20a9c27e40698a6a0ca434180d1022602b405780c1022e044405f875b017a1fbc119869f022a1ebc03381070a7a0cbc19187dd05920a1c07788270cea0bd42cd859d063641bc35c87510d1616dc3ed8221008601a401083e503aa1f94013918481df044c08887dd0a6a0ca434181170eb610dc08a87af020e198c2a3839b0c0e1fa43f884cb010e26048c585eb1309034605680af0182044c08880bf0a5a0c8c27984f7095612a43f5882701a21a5c318862d146a166c2a386730c26093a068c113015a02bc05f80c1022213d43f384f7104e14d42ec80d1059e0b243f987dd01a7184c8c840d1815e02b406080bf0222044c27b882709ea1f9c2ef87db05e216cc08a87af09e61fac31287f1051e045c3ad80bd0fde10dc1198067020e3e542b587e306b21a341a78a2e817b02b405780bf01820444089853d065e17f405e84f709ea209c2e687e6817b02b405780c1017e034405e8111022614f419785fd1fba033c3f982cf099e1a6c033810722a50346088811502261ebc245848d0fc6034c3f840bd815e044405680c1017e044c29e832f0bfa3f7406787f3059e1a6c2d981170eb604543d78067020e146421784350fce1f8c06a85d101a6209c3ed87f105ea08ac1479102815f02b403381170222041c08983290a7a14d41978679015e1f843b880ef017a1ef414780d10a3210dc2178435110a21f443c85fd01aa17448c985b3104e21843db82ff04560b6488140d1822202bc056867902261f8405e87bd091a03bc268810701a2209c27b86af0e76488a068c0ad0cf202f43de848d051e03bc0888113015e1f84268810722d602b405e87bd0222044c05787e109a219e403383290a6a0cbc27984ab095213d4440887d01aa221406881210ba6177c2ec868d0d06296452b87b70b4a068c2b691850a8e212c09181d08243123408881130fc214b419186970c5a28d42cd86730a8e184c308886f244621fc0418ffc81a302bc08880ad09ea21f406a882309e6220433c80bd0f7a123414781170ee2044c3f0852d0a7a0c8c2b480d10d2e190c39d82cb10f20d6489380ed8b3640aa068c569015e04440568679017a1ef4246828f02261f842688067019e1edc16c80d081ab14f419785cd0bf902f60778111015e02b408980d501da02f427984f71102189441340ef822202bc03381130a7a0cbc34f86990d362404442882702c22222076c111015e044c3f080ad0cf2121c241848b10fe220443c8625104e034c41180ed0c1e18ac304886f10ea1edc16a8083050e0bec38f40ed8222045c3b881130fc214f429a8021004a1b6443d40d38a7a0cbc06940d58222045c3b8853d065e10dc21a888510f2034e2c28fdc817b02b40888113015e1f8426881170ee219e4083853d065e1abc38a85230e863e5c38386bb0d8a02f44428fdd0b0e1614425887904620a2c2be40bd815a044408980af0fc2134408b87710cf2019c1198111022e1dc408987e124722224304860b10fe21bc14382d30afa119a057c0ad0cf2045c088810702260ca429a80bd09f21d9406988270d3203544108437015e1a0c33a859b01da1ef4304860b1036202c2658487010e1c544ba870709621192076c535065202bc34180d30cea166c2a18545022e044c05680bd0eca035441084370222209c34c84f90cf214f4147848d024204cc2b5881501da044c05680bd01aa03bc4104133820e28e432184a522d9048631f811702261d944108437020e14f429a85690b1a190c39d86af01db133426588171ede206a057c0af022e044c05680bd0eca035441084370222034c413869909f219e403381070f6e19c42678a5914b617ac52b80ed0c8a1ef2076c11702261d942538919000a000c40a858b0fed02be08b8113015a02f43b280d5104210dc08880d3104e1a6405784f90cf2019c08383290a6a16cc345874f01e21a0c3db84cf0d5e123407687bc81e3165433a40ed8e963ffc3a781070226133c33e86af05aa121c405860f10350356088811301a6209c0578117015a02f43b284f90cf2019c29e832f022a17f47ee85b30ad2033c34586710e9a3f3406a87bd0b0e161423d87f681ab0a3c246864281a7045c08980ad017a) (ReplayFast.packedGroup 6 0xb3406c86c70da603e611880f881a7035c01080bd00ce044c034811700821e0c3c5875d07720bcc27c80d309a20b3406c864f050f1b1c369871101f212dc118c161137a07e634680f081af02f403380ad135a26ec08b83290a7a14d4197891f03aa06cc06b83e50b021e1206bc11300ce02f4056832f065207544dd89ad123e06cc08b87830f16034c327875d059a134403484f9022a1d541d0859b096e1c4c36880d7010602143c091130f11034e08b83290a6a1a0c4df865b0f1902f60898067137602b44d68117017a06940d98039123d033e0898117205a14ec29e8115249245fc00b817b072902f603380ad135a02f44a180bf8322045c08881db00b102f603380ad135a01a40228190815b02fc05e811300ce02b40678117065214d40d28041123e034c011882f102e07e4327865b0d0620ca0fcc067034a26fc2ce81a081a7044c03389bb017a045c0d28041123e06f44d481bf015a033c0c680690a5a14f43ca87a109f207e44df82b501a6010c20f907b084507e608b83290a6a193c32d86830f45034e03481110226019c05680cf017a045c3d084f90f2a26ec0d28041123e06f44d481bf031a0cbc4df82b50b3a19d402180d30f1d04f62a88fa681a7410439140bf80ce02b406780bf0b9e26fc05e80d30cb2195c46a41218a92191c2c640ef8a92191c2c740d3817e173c03389bf017a02b406788d70cc223ba05fc067137602b406790ac817b044c03389bb015a033c08b853d0a6a0f9401c81a5017a26fc85685ce817b019c057c32d06520cbc1918603136d02b60338fa3015a26ec4de859f0346076c1f5852d0a7a02bc4d58209084a159c2a385491fb226e2057c9bd0a7a0cbc2fe859f03460fac4dd8117064604540978223249226c4057854706a60d9c00c890706e6155c4dc40af936204bc29d832d0a7a0cbc2a8854f0a9226a40c189af072a3dec4dc40ad8b3e0ed41dc81a31f46019c2ee840f1362151c2a78549135e411c4dc406980d202b405780bd00ce26ec05f89bd0bd612b44dc40cf822e044c1dc858100823e3c7fc40bf819e02ba034c069017e0b3405780bd00ce26ec06989bd0ce6166c2ce89b3135a03bc09e85a3024105861fc83a4827b14b408b8111065214f419788a30ef2216c26881d500421b3402183f90846225a077c2cd022e044419783230b4a063c0d988a30ef221ac26886cd00860882069c2a9015d033e34680ac817f02bc056868d00d2044444184d1022e1dc405680af017a019c4dd853d0a6a26f42f589b92056166c33189b311120b642d1887b074a0f941fc80210d9902b605780bd00ce044407886750ce226f42cd859d015a222c2db80cf10c102b60888067137602f405780f1137a17ac4dc83290cea16742cd86710c9e01a408b832f06460b3405f84d1015a1dec069822100861b34010802303aa2172069c9ad02220ca4197886d03d2063c4d5885d220a0742056c4d1137626f42f585ef0bda23f40888107022a0bd427b85b7019e1eec056885f0c16462c43440cf865e0c8c110884d065e0c8c10e89bb137a17ac4dc85430a8a17a4296853d083a033c1be85910b1a04ec305824e819f26cc4dd89af077e1a8a05fc9bd1366044445285b5075102be03381110a5a0c8c4df80bf015e1a5c067865b0caa2292067d15f110502be0888067137e26ec05f80bd0b4a168c194853d0a6a0cbc05780d3110621ec42988610ca6033c44540d382220ca429e8535065e196c32a889110b2219445280cf8bb617542ef85470a9e15441ef8fa303a102be0888067137e26ec05f80bd0b4a045c194832f03b6034c32d86550eea216445280af019e224a069c1db0222019c4df89bb017e02f42d2811706520cbc441877110a6194c057888b10fa033e2ec85d30a8e15440d181d0817f044403389bf0a6a0ca434188a30cc22222057c1db022e04441f580ae817b019c0888117065214f429a832f017a1a0c4df80bf0bfa034c45188890ef2197c45585c70b9a033c057886a81a70cbc29e81110a6a0ca405e868300ce26fc05f8fdd0bfa03bc441865301a6222a077c1110cb6195445280d38b8a40aa05fc885113e196c45340bd81de02fc0348067022214d408a813d017a033c3e18895114e176406940cf822214f41978fdd0b9a033c44b413d81de02fc03389bd0d0a16f2077c0bf00ce19d42cd89b3022e044c1d283b90076160205fc06900ce044429e832f06460fac05f80ef01e219d42fe89bd0b3a22a42dd8867109a0882077c53d065e03bc099c5fd232e3f72077c3eb022e04443bb80ef10ce02be02f80ae81df14d408888a7022a1f0c34281db0b7e26f42ed80d381a621cc0418962817f0fac0338677017a26f4339859b01de26ca05ec677055101a603381110226045c29e832f0fc21fb43ad80690fde17f47ee80cf0fe6196c4df86710b8e173405e40698222044c3f687e100ce26ec03489bd017e1fcc32d85a3137e19cc2cd89b302430e941f580ef87f203464268942817f04440898067137601a44de85eb1372045c3ad8437046604543d787ed0fc223f408383290a6a1a0c256864f0fea0bd427b80ad0fba182c30a87f10fd2123439340ad85920a1c37a40698226045c088875b00ce0ca429a80690fe61a0c07880ad0bb6176405ec7db00be1f9c057c049128502b629a83290d0616540898111022a)) (q (ReplayFast.packedGroup 6 0x17ce2f78c23183e2f646108bef180a17cc2a78c1c8be712c423b845f08a517be2a085490a9e17cc35f85ef1296314c62b860318b609ec0a486d30c1b18b461f45ef8a92150c3068c5f18e60db42f783eb069f0d3c19c46d986da434a306c5490a82180c306894f18c6319c13d81490da618b462046d384f6150c1628207049e068492f852a8c1b18341b686d30d8215045ff863117e51b5613d908a8da70db42a086c117fe25042e7827b1802051c368c14b21a518362a08c7b18fe09ec0a3814b023a046c12881af049e0b1462345f38a9e152435f85f31296314c6178c5518ae180c0a98c5b098a459461f44c58a86150426282c51f3e09743068249034218dc902852a8be715242f98c3518be31d463981530d9f0db408d90470d97169c2ba45f38c061b2c4a78c6118c630c45f08c6702a6117c2f99165188117ce2f984c48d97150c36586cd86da411c1dc86a107651b2e5f28bfd0d87117c35ac4770d6a0d5a360c47706a91afe61186bd983e2fbc6128c1d0d7311dc28f45cf8a82082c2e786b784e2052235ac3eb076e128422946a98416052201bc0e1006e1aa2358c1d1057e0cc2019c0e100661aa627283b48d4b02cc05b849d00351a8e247846c8d17150c0e49284898b150c1628f9f049e131433c830b04451a1e292852f090113be01c803d09de038233dc481250614341db467983860682336c3311fc214ec240465f89e614fc20183b28cb70efc84d465998ea0efc634465788720f7a32ac241048e00f2329c3b70766141427084c08c8b103427942e385c60742321c1af023d01a608980688c6309ec316c1af211518961d985070981185629884248c230b8c16d91ba8b0f0afc2c3460b834a46ea2fac46f0c7516062a085808be709442a1811f067a06941dc83b51f9e00fa2f7cf7718e517b623f84228bb70efc8ec45d9877e13ea2e9c3130c6d171e0d085d30b8e0f7c01f45d38342171c01f84450071173e2a185410b12082c0ff814903460c0c19844f387a613ca2e6d19b00791726181830523a5171e16f80e08b770edc93591a28b6f0c140a445b5866209d42d8c16f028d169628581008287099c0a145a386261a5a2c4c20b2399161e15c858503f60cc22c2c2b9033e070c19845818d1a18da2bfc5410c7618dc247857e892b150431d8637092a15fe28784808afb05cc00e4579881e0edc7fb83b28adb07a48a7456b855e3d8229ccf6b049d148626f84e70769147e1b68354880b10141e983b28a3706948fa451987d6075a281c079003113f61c4836289f712c41d344b79f3e0b1410784b7049d13e65fc83bf17fd0d361a683a889ab135462244f7854a076c0d142bd83920af2279c3d90a7d13768dd81c906623f8429a84d78982019a26ac1af18e9134681b83b6899f0ee41da44cd8196069401f44cb8772131e1b38338898b150c0ff81a32376093c10781c9096f09cc19841ff838607fc0cf40f7821e03da19bc551066d03e634f80f88463043c118423b847615e2256c1090d49129e2ac90fc85fb139c17e43d586f20f52251d1c523a50bce81c83b285ab10e4179422d845a0b52143c5b3050d12368e391d28243155c09040ef8aae03ba243c4dd2471061e2a89240830b061c195818489071654929447b852a02da0b8c55702e1119e0d9819088cb167c1da42ad86120ab221ac30d24e9075e2ac81d6820b0c5408242a3854615fa219c59f03450f3e2a98344869f0ee41d9433784c63ecc152911e86330ddc19d4163828e05240b2816324190c5e15c825f049d0c0614f80b685ff0efc82342fd88da14dc1f442fb85d613a434142bd8b3a0af2179c43b21bd0b5e26385250989073e16e8321057e073a16ac5b90be50b3e6308c7d07e231aa165c6e90d790ad62a2854107a20d1421d83b2855b19b4154c5090d2d0a3e2b183648517159431d4287825e0444089832f0646010c0f982230fb508c611984370be903e621b872b1fe503de21980250e2a1c0c1e740f1872a006206cc1db00bd035e08b81130f1600943fe40d58aaa42fa069c3f3075102f608b811111261e9402288c8815b105493140678226035c03381a500d3045c01c406781ae019c1dc925880cf02b4194832f01a6074405e8067022e14d40348683137e035406c80f10cb6194c3cd40f18f32197c3d640d981aa019c4df852d06461a5c2ae8067065a0ca419783230aa2151c2cb89b3095e26da06ac067137e14d41948683017a045c3cb87a90caa1eac2a882631f66189c30d406981a602b4194832f03a201a406c80f1017a045c03389bb0b360edc06a87a701ee26f42f5902b137103de2cd85d90e4503c60348067074e26ca06cc0bd00ce045c29e832f01e219d43d585fd137a166c07b87a680d3034c0568329065e074405e806700d2036207bc6a31365036608b81130eca04543ab89630106098c3c9406980d213e432780d7004202f40338113022e045417980f70ea61344166828701b103de03484f90c9e035c01080bd00ce03e44d9859b0cea03dc26882cd01b212dc38886c681ef0bcc27c864f022e044c11884b70e261ac407b809501261da43188762846326ec26785b081f302b4194832f01a6074405e823101f2045c08982c904c61d8207cc06909f201a4179864f00ce03e436a86f1056503e603380f900d108c603482f309f2035c010806709a2) (q (ReplayFast.packedGroup 6 0x1a8415680710a82104c20a8f25092a3b142a48f211e4606bc84e8f7d15ea3a34037908b04e209dc0818059027615fe3528016892b01c415684130d42150c2a486f31e4212541da84c10b0a1394037803f15ea069484944958a861bcc2098a230afd01c615686a10a861254038915b076e0ecc1dc86590a921d947828eb915d242747814765a3b248b419c4071892a0ab4350841500e2153c7828eb91e0e06bc7be871f1d011c3e0d78b0a80e3152438780708ea706bc38f470f87d610543a985430ed21dac38783b50772411c7a481af0e3e1d923b5cf770dd22c223b4c5431db63b6436c904702ba0ee456f870f076901c62a4854300e20ed41dc90471db237fc7a68f490ec706bc811407187d610542a487530826150c2a083ab0982161429084e509c601bc02a8071007e0b8c0d2861d23ae05143b18f770ecb3df475047639db639cc56f8ed902a21b623a9cf771e951ba61b78352892b0ab43508543092a1d4c8ad83b707661ba41ec84c10a16419c030805b1d02076c03791ad15d11d4e24a82ad0d42150c2a08407082610542a4854f0de617e47818a171e0a3c1c2f58753076a15fe24f84f30a8619242bf81a30342497c0e492668aff092c126857f0c391d4e6b88ced1e06104c26085850a5e01bc0388ae9016a49ec0ae874d814a1f3224ac5430a8212541db83b30dd20f6432984c10a16142402d80350342093431e471582a605745684495855a10542a485430de612522c2c3ab0982144e272803a892b0fac199854106ae0d4c237836706de48b48bf82a3092a18d4238c2790a250ab635085430a92153c2c282ad1de63bc42388eb50e2a0edc84e865915c91c560d784151dea3df438f8e7c88e3153c2a184710dd20f4a238c54f0a861bcc1e9c6031ded0ab62c286a108e2180c38a854307660f4c1ec83b7248a15043a68753097613cc3a186490eae18dc34882ad0206172c92f806100b608e4198475784f609e408190d100c11d4e26087530a16109a3a6c5490e9a1d0c79647158a860ecc1ec83b70e2a1ba4260850b00b601bc30187539a021d8457e46e987661ba41db47158a92180c38a44718c0611c2385c27b20c911c62c286a1082a11c43a98549082a1d343ab8549082a1d342a18cfd08be1d8457c870f0e151d5e20a87630eae1c3c386845f19fe336c0d7871f1efa332a3b1c761213a336a3b0c45f06311d5e57d8adb035e3df438f8acc8ea73b347988f33035e1c7c7be8e948e9b3cac7948ec7035e3df438f8e8e88e3105420984070a9e15242a186f308e23cb2379c2bd058a3e7c0d08055006e00ec1d584c980ce1bca238c5f90a863cc45168a311b0a3404799845f0bd61c2c1d584c1099214bc290868709ca138c1ca88ed11e620e447b88eb086211d42389147090d1c5651287091e5916162a785490d42150c3018585076e0ecc1e987150e9a1d443a98d751af235743a184bb035e17e46bb86e50e3e17ac5498399030a0dcc0ae88b28ea7180c2a183b307a61c543a6875107b20ee41db92450a9e1d4c25d84f30c921d0c372875715da1d761b986c08eaf1d5c36081af06e647dc57790891ee91d5e360836706e62b64037917f00b61254186c30d02051d562d6856f02351d4e7608f13098206bc285871f00c214cc74447518a9e15247858ebb1e1e06bc3a1871f1e1a3df4741474d8a860ecc1db86e90a860ecc1ec83b70a82194c260850b0a12018431a863d041a07f4325824d09b91c562a183b307a60ee43018715208e1d323a7c1db1ee91d362a4833d08be345468c8ce1035e1d0c68b871f1efa33423a1c5490e7b150c2a087278d1a47fc24147158a92411c84b87268b0b180c2a7854907d6105438a8585082a0fac342873b1aea35dc6ae81af0e3e35340f48fd88e770fac82b473986e61cae0ae8ff48d0b415c6b945858a9e1524394872b0b0a286c3848f128b0b153c2a185410bd63f642de81db0d0a3e7c0d18a1f049a0afc2c287318c9618da395ca1d0e123c52394ca190e123c3a38ac715089a401a393c97b0e12346238ac41507d6180c2a490570e2a3ddc6cc47178576172a38ac5490e2a1c5c8e78d65035e1c7c7be8d548e3f150436a47179eee366a38ad1cf133e1c246ce47138a92150c2a0821103fe3f742f2421980b6086408145ef8bde2bc2388c1a50deb018c01e434386ce0d0a374c4bb0de91a862a186e91c8a15242a78e590d9a38e21a7c6a1069d1bd61628f9f041a0684081803500b51ba62a185490a9e1bd465c8e471c6a117c3018e4d06322af40378711076e1ba47ba47118e1a1c3e1d584b923391c362a1870ba35e0ed237ac54f0a92150c30186f50dc238ea384c2bd058a3e7c92f92668deb152437a8d43190e1c1e1b6870388be0cea37ec1db0df709ec0a446f58a861bd2372c06f0dca3dd237ac4770d820d5c1b7836d07d62b0c73283b71eea01bc374c4bb0dcb17cc02d46e19a7611dc360835706e60fac55d86dd876e19667ba806f00b6142c2f9c311020517be1088f7489f313e42f7854f18a517be27c85f30bde150c2a085490a9e31446278bf518aa11dc1ab83eb07e2180c62c8c5b04061a3461785330bcd13e62f784f918be15246398659208d13e62f7854909f11b4e3698f9e89f313e46318c0b0bb2317227cc6dd09f22fb427d8bf88dbb1ae46358c110bb231ea35fc4b108a5) (ReplayFast.packedGroup 6 0x1c1c5c747ab9cee06f45be47a997d61c4466b4589841616240cf8145047a0762038c54f00e11e9e24b849b22fd133e2a180c901861284267928c81e303c402647a5876e1e860ed879b87d640ea358c5430f42039c1f5811f076e069425081a10beb0a9406441f587fe078e0f9903a81e3018c06581a50071021e3c584c080ef43c47cf407180ee0d2c2a085510a920814038808701e238e475c8f05035e046c0c8814b03b6051486e40f18f4a15041fe8ed91e9206bc0c8811b216e076c0a581451d41021e2a8834b040a152403b8541010e38e47818a171bbe35c43c28e810b9e3c1c1ff86fd2075021e2a8854900ee1e942a8834b040a152403b80f107fa150c7a58dff1b2234345248a4507fe021c3d0903b06de094c12a81db03e607d40f186f92292067a078c551069608142a480770a8610140ff80f11fba1b342a485510a8615046ff8d91148e3a8404380e706ce0dbc584879b03b6067c0d191cd24f2093435883eb0c9617d41ab47a587fa39623d0c5430f411e8e0a8811c8f43047c28d903a8bb70ee482340f18a8607fc2a485510a82173c1058115022e14ec07885da8f3704d43cbc04d0f2b052c031801a8d0b41fc08d43fd86da021e2a1834e80ef153c1fe8077069615442a482050f2a021c6ba87931e21021e3cb80871a761e4c71f40878a861e8434283eb07fe0edc75f8d77094206bc23b80e708a6047c043809c8d0b415c3428d770f3635723d0cde51bc2372c3cdc5eb0e9d1e5e679879319191e562a8834b040a15241fe860300ee150c20287971e261e546ba47978f2e1e6c3ca8d3a8f371cf410183eb20ae35746a68799835e42da3cbce411d8206bc38f90b71d111e5639d873c8e9f0ffc93b467987d61d3a1fec60300ee0d2c2a1855107fa081403887951f3e0b1433c879704460c8c26247978a861bcc0d282c50aa21e5c4e286d28f2f047c128827b049d1e566bc8f150f2711dc389c3ff06ad0ff62a485510c0601dc2a181ff0e260ff43c98f9f057a0b14107820b24be13144e389931fbe286439c890c89930b1426447938a9215447208f0f143e173c3c28e8887fb1c4c4b883fd19e91e3631f85768f170f641da84e5007d1c4e2a18405082a1c4a3c4c5491e151e160a985430f07046c28d914e8f033e842c084930cf51dee073876a8ef30fac3b547778a92153c67740778aa201da362c06f002d0dae2a182ad867a46341ab40b184f63fb203bc54301620ed41d9850707d60d2c02b80430a8215241b5835300660ab41b68063087e01dc2128fdd00a2180c0ed8d9d0d1a178a1fec5cf09890dae23b85430162401c1d940b1877215241a5805706720db40589097192902c61b6836906de0dac23b833d08be116c4be89791956039c1ab83fd0a46027405086c501611dc6128811c81630a0c058476b80a6424405047658a861504900475182a6434a394c15322111c468d986cb8a861504104828da0ca49f48e1828c8bb705140a482930315144e0a890c90e22003a27cc4c7003100ce1d982ad087e01fc88b832700650d0625c853e855b00f401d82e9006d086603783b50a26467202bc4f900e2081402b85490a9e086478b8af51dde3c848808f228433086415683410bb633a467d910119f9176e2ed8d6d0ec235fa2edc0a506a205743b0909300163bcc0d281af00c613bc3458eb486a33bc484c8f2886832b94541909915f10ab667b8af31dda1d8478c421999722af471a87611c8d015e0388543068215242a78056840b13e40388351068208142a4854f04320ab436585db02ba1ca467686cf1a1d1ca61b9815d0e72004491a8d708d9748b4574909f16150ab6681876515fd08667278ac11cb238e472d8373213d081627c807106a20d042a4854f040a1dac10c82ad0d960dbc350909f192d1b2e6938d731aea05741b984fb0d96424a156ca7b1526426454d42198a92153c3b58219055a1ca43ae8cee8e530dbc36042ad8d42029423b854f0a92180c04e873901ca1ca402d80730ea1086623b854f0a920ab410c8a890a3e2a0210cc3f108ee153c2a185410ee22bbc3018af10d1a1d0c2f3852900e608623b8c45f0d7e4264558476b8ed22a5c6488d891ade0dcc38147698ed21dac6828ceb1a0e0574367476b8d421ce477d4769950a2c043838ae6840b1da41028a8f1a8634ec8808d44840b081453f8cbf196e4404660420588ee1dac35082048ed72aec84c8ac48ed332ec55f86a11c6d0d0e23b86bf08aa13ec1aa83b906851a861b7870286831b9429285290a4e46741a0858580de16121a8c0710a860fac1a885490a9e015c35087690ed6195c2edcf030bb63d223b5cd030ecb1d946c3476995fe2c2457482ff16151d9639c8f348de70b140d046a195820d4c1b783731c72152c72c435187d601c42a185490a9e015c1a890570dd235cc32bc37306a50d461568a9b152629ec84c8a96855b11dc1568277154e2abc1b68350855b2c047bb8ae684ef12c41d44205a16638ea02bc06f00ae081402c851502060c7419081d109dd0816037849508720f7c2978277072a085c102917f21c2006a02bc2ad0a2a040c1838057034516168bf83018602006a24ac06f21d641aa156c06f00b2084413b8657233909de2928531083901c62a186a1055a01c467c8d7d04ee456c1db8eef0cb22bd405285491e420ddc0ae801084ef))))) (q (q (q (ReplayFast.packedGroup 6 0xdcc33ac0a502b20042281c52f0a6e0f7c8ce415b82b204d2038c55102b601c46c9807102b621940ad8071192e0ccc3db8569108501c60ad8071103201c43f0815b10820db40ad834b06720f041a98503178501c63f0815b00e20d2c23b880d0ad2203c417872d00ae213c258827707d60fc430183430a862e9c7888f131f021cf434682a50a6214a425f8674909f153c6f1482f901e056c434480f8d7220363f0815b0f1211dc3fc86bf08be20ea3f0c15b00e23cdc0ad80710fc21ae42a78efc8fc301c441a815b80e20d2c0ad880d1a8234fc69084b107520e9c1f983bf0786015c3f0480d82b6203c40f882f05fe2032417c15b1036203e0ad880d101e0d2c25880d300ae153c4179099102e2db2417cb35102f0f0c27d480f82b636bc42786b9104120360ad8071101a393c35c854f1c6d20360ad8071105d1fce2fd91a7048e091400d415b8a9e056a3f1c30702051eb612085fa8ed3150c07f46bb80da1aec29142058d1a446a0adc07102b61da46b78d270696205c3018d790f5a35743f98b47040a1f6e1f982768f5b15246b989930f0a1b4c6a647698ed21f6c3d647df8a9232523edc3bf0bb2411c40147ad8ed234b484c8c848ed301c46c38c9108be15248e78d888a070fcc102415b82b61f8c2a0850310023ae40d7811b0322052c0a981db028a3a02281c50302b61f8c1a5876909f609dc1e183f300ae15243ef87ad16751da62a08dcb035e15246f0811b0322052c0a981db028a36ea281c15b0fc601c475b8859035e1c7c08d81531cfd056e3ed87e300e2140c76787691bea28cc51b8d03035e0db408f83390d9e0a1412a83c9078a0d540c9815b08f211cc15586fe8fc721b443787e31002377c3c28e810e22217462947e390de21b40c6834b08ee20343f184b101a6415c02b83f109f61e141e1880f16fd1f8e30187e2901b0d2c396805710160f0c27d880c90df21b43edc34b077e21bc438833906da0e943fa83f31ed2015c3ed4871a08e1fda437c3bf09f60ce41b69099105121b6038886d142a216477c86031e023e7c36981db229e39fa436c0710696140c3b4836d0f762ee41028785245621aa3b4c071104d140e35c807110461c0c1b3845f0c0611dc436834b067a0d5c1e6850300ae15245dd450387d611dc03883ff01ce0274051886f0a9201c43b48bbb1e82140c3a1486f8a923cfa436c0711bba37d435c882490d73ce451a85cf1d2d180677e85531ca517de241873d0bee1802434c54f19e121962a78d7490c31a7c34e857290bf068c03082a51f151e262a7878890bb150c2a083f301ce0e9402780530772018c0ed819f034647340a48145047a07641498fe9007516961f9903a81ff169407f81050ce9216e2a091cb0bf5173e2e7858890b315242a78efa90a71544729484f8aa215246d8482f8aa220ba425cb65156241ac6094845a3b613ba421c5491b3121062a48f489077152468a48379d361c4463648358a923cf2419c7bb177120be2a48e509053152465548278a923cd2412c5491bed208e2a48d04904315442a78da88f4b153c71e43fd81ce030c15280c5034612843d242c98aa2396a038c2c900e20ff440fc5510a9e38e21fec2c900e20ff440d481d8aa238aa40dc5510a92396240cc54f1e090dae2a48d2e80e30b24038836b102f153c6b848038a92364224ecea30e2231d2038c36b00e2153c16488010ad20d2c2a18ced1bbe3c1406681bd0e7200c4015811b15d20ee4031814b0766006c00b843b093a0e52038c36b059201c440148158a2a040a409c3eb20a1203e3888589166120362a48de0901715242a78ba490133b642a58eb89007153c5d148018a92153c781436b87fa0b24038836b0fb51fe62a48e068fef15246ff47f58a9234323edc54917810dae164854906d637fc7a48795819a19ee1e681bd00610dae2a4879485930dac16487f10fb60b241b580710cf6153c3f9c1ad0e3e15246a6905f1ae51f6e164836b0fb61fc62a785511a751f865a18553168d1f6e164836b00e2180c2a78d5d132635e436985490fc21e146a6467b8a9e2d1a164c54905910c5e0a9913e82c709ec18b8162859311dc1b580710696150c2a8854f0fb606340e987df06ae0fac3609281076e0ecc1dc84e107d214dc221867b059232dc71e8da90fd706cc7b342c9885606b408f913f0322064c462828504520b24178856f20411f7e5b68ba5174e06bc38f905f16fd1f6e2a7855106d601c42a187db0c061f843f589c51c4a39047cf82c50de61b4c0ed92890fbe38523f5c36b0a9e11dc038854306ae0fac36083b7076613841dc83e90a5214f426087e91d7a1e143698e848fd306f43aa47e38a9e372c4d78de71f3e1b4c0ed914f1b751f862a8854f0a863aec50c8f0f1f3e0b1437986d303b64a2474187df8272099c2e547db8a9e15441b5807116da2e3c5d289290c062eac7cf86d303b6453c5bf470783b6119a1b5c5490e0e0dac3ed845f0fbe0db42a187d18fa20d4a3efcd990fbb0f3419e47db8a861f0e3668c9486d711dc3e1845f06d51f0e35c8551197e1e5668a83cd037a0ce41b3836f151200bc3ca811a8e0f01c43e18b330e0e2d3a3e1c5430d861f0a3e8d18d06791f0e03883fd167d1ef606e82df05d206823c0c5430f0116262a185410b111eee1e683388f6f35d43838d988f6741fc89f47ad972e) (ReplayFast.packedGroup 6 0x1c430190991e3e21f42a88e43056e3b0c07a81af216e3a2a15bc5511c86288436987851d1503d601b80db00e2150484c8e430c623b0a01bc5510a8600dc06d845f01e907ae22f81dd8a8603d62a080f3867a0cec1dc8367076a0d8c2508f5c806f00dc06d845f00e203cc02b80f503ba21cc7138b6f1c9617ac1e681b30b59077603881dd10ea3b2c5c885eb079a06f42d641dd80e206bc0ee87531efa22820eec0710fba2ed207ac33300e2150c2a080f5082a0edc1d984e107d214a422184450982178402d8693020503d63ee8b2881e700dc06d845f00e2150c07981dd1b56389c72581ed01ea0cf20eec03701b6117c03881eb03ba21d47658e6f0842453a0f5c0710a8615043188dcd04f6052419e81db01eb0ee4376903a81e7180c01b807101e6393471387810406099c8628e1681e700dc07981dd0a9203d20eec0db08be01c42a181af067a3e4408f833b07720f241e2825504a60ed485b8191094221b44f281dd03d6114c1ba887a81eb01c47638ecd1cde1ca43c040f380e2150431882031d9900de2a880db08be03cc27b889511260ccc40685430a821524440860301ea0adc1a085eb09ba1bcc1628f9f0ed208d490c822311ba226c18e80bb006e4a2226ec89318561e1461e4037806e20e21a0c5490a86256463f84c50de63e7c9448235063a088a15bc07110e230ec3c28c2881eb180c440854901b6224c199880d08be150c42d80f5056e17ac1a086f3058a1da446e889b018202ec47a88390972466a1a0c60311260ccc406845f0a8615044af876123f6128c13d8a79081a44d40a388d1110e05bc44d8093016e1f5215bc54912b21b4c63f40f592ba1b4c64140f3912a224c06d845f0a8215240798c1112861d848fd8a67080610343018c17110e0d0438640f3912a220406d889308be150c2a087dd01e6180c07a82b70bd6137437982c51f3e08d41119203240a093c309866e89bb26fc3bc8dc8856f26f45b384c51c2103d62a489b916c6131470540f381b6117c3ee8895110215244498333101a063442d8603112e227c2f584dd058a3e7c3b488dd03b6226c07a80f3056e1bc43a586898d1216fa26ec5430a8226fc5b48761094609ec55a820703f6051c0b7858709b9227e4de86d31c21225e2a489b90da6382a44ac55101b6117c0388603112a13dc02b80710a92225c44f88a10f0a1f745b748a18fba2e0244fc7dd1761225e0388711129e1b4c63348958a8626c46d58df30a921bcc3698ded034a417c6de44f78a86039c19e83b9076a0ecc25083eb019213dc81d48938a86150440740db8aa2036a445c3bf09f63272442d06d083611fc37240f181ce42dc0f380f10189220e337867f097d21a61df88888eab1d5419c48438a06161206dc0db077e2224421482f910e1612411c1af218d1ea60d7905e8ea30d9c3a84779a3f607cc1f585c08d8f0fac0ed8fd8851301bc01d40db90460ccc2a1884301b60a2465d896512d232d443c8cc30bd61b1c17a8cb28c8b221c27fc645097612e432f42f583d217ac7be8603035206c47ec85bf1ec204d427f82f50d12055c7e446c792ce22145ec886507d649da144c8231086036c363828919ba06bc3bc905f19991de642180db10461b1c144875319b90a26199854310f20a243bc87a08513150c19988791046054c3d485eb02a6046c08e87510ae6453c0d781bb036e0dd434e82890c8207c44b68ff08f53459467247a18a8615044b58cc719aa06bc863882f17b51de62a188850ef21d4c5ee47798a861de41dc827b07661e848e946c78666150c6538879193a328465787530ada327a06dc8431046150c2a080db1976259c440888323f6330c5ec83eb1fb2259c0ed81f3094632ca169c5430a822204441898519aa2fa48fd87a10945036e4118785108621a430180db12ea33343698d0a81b7180c2a0888301b62f6c3d4893f0da5036e2a088830c06063441185430d620ff416980db06721de43f4896b166e131466b40db81ce0ee41e683c9076a0ecc06d84a107d61b1c064903b0dde0bc4158477981ce150419c833d06ce11343bc836090d3210c41185690a82329c4b1886923f632bc1f585eb0c0632c47cf81db0b81210e41180711972210c66d81af0e3e417c665484380e232e441189730a86180c68086d30de6332c414c1a520bd208e41183bf09f620a2411c88b0a8215244118ce1197e210c0d78f7d0c623342445c88b0a92150c2a0897b1a0a210c8fd841119560fac5f2903b03b607cc2518cd0911701c44454891834a42b2364c6c9018922360ed908e9117152467d48898a82426a322c3b70c8a0ed2443c47d070e0d8a407d21b082249244074885a4921f82441c411249247ea21ad06d042e478420d843500c116262e791110b1121961db8865076522062a18541081e15e41b2853d0e86194a43fc41b24da41b41088061060e49d243ec5491e3121ce2a48e4690e31504438854910e521ee23a86fe90f3103c2bc83b30a6a21de29e915907d121d62a48ec690e731f452a841123f521c62a48f2a90df467c030486d8a923a3a434c5430a82103c2bc83650a7a1cf4329447188e218ea326c64d0c3921961d591a9206e0a3a1c2c38510bb11f41b1484380e2150c67d897b0af2345a417d21b0822203e8fc83b6901b150c2a08521243e11b23f0d21b082246a4268828e8f6f)) (q (ReplayFast.packedGroup 6 0xa0c136865b104d09b603880370506150444982cb01ce423c0f980a108de0d94207826c882f1064205853e87ef11fc20c836487070e0c388887f1d490e0e61a89550b9e31da1a8c86b1d9d0d061fc8f248597152463942838a923c82136c5491e9500e60d281ad17861614037906b070600e206dc49d1db502de1ba8461067502a679b889318e901e6288805a806f1544054803700e2150406d80791c920adc6d9407980f200dc05480b701b6150413682cb09620e9c1e0828285eb1254835919d00de149401d805905d2040c19081d0859737543fc8dc50632417c0d281ad067a0ee4425426d80f200dc05480b701b6180c0388541067a0f0419d8367059612c413686bf08de0d8c5d980f11d910b2e6ea87f91b8a08060f3914e80f300dc30180a900e201e410084b1074e0f04054803701b601c4301807904021504141c283056f12c435f846f211a0ea2039c05500e6485a141c07100ae2eca100c5411bde32b44dd8e0f0ff2304c3b085e1156101e609780db016e00dc30180a900e2150c2a0804304da0cf46f78cad1baa383c3fc83b907821d8438f827b04060cec5b28ab1034a474c89b8367007e00f44438079063a0b041b08fe3210a038206dc0b7006e02a422f844f198232b441d8ce301b6334c82f84fb035a0ee419a8b410752144c8a780f107d62a2c0ed8f7517cd036e01b8549016e117c67186031a3a32b44c08983198201c406d844f089a116c22b84550152150413d8201028e474c5f382370bc2062c8eb825d24be18dc332861c841f1bd400742018a82039c44486850ed60f041dd81ab07ee1b2205bc0370c0602a419980710a82083c05b84b104020e9c1e082830d7e11bc1d483eb06ca39243c2854906a10a0e1368283187227bc758870917110a0e388895b0da63202136c4b100e2150435f846f07520fac1fc83651e5e3cc41018e908403150c10040b7806e083c30180710a8615046f78cad1376383c3fc87610a921bcc1628f9f0da62ac411a925f110e060c05b91690039083e01b86030a86117c100ccc1130220ec68e86f30da6069482f8cd283d711fc20b836481ef0fe481d40a98aa202a207ac1fb056d03ce03180cb007502a6054803701e603d442980a901e603d401b8603106a03dc683876118da20d42a08a3b1e8a2c0c0f58ed30bc23a6c82f833d034a06b41dc906b177907ae3c288368387146c08d40f5806e224c61380f50c06224c01b85430a82152463d8c4912b62f9c640876114ea221c27f8b2f035a1c7c82f8c3881eb00dc30188930a86256c64085790de63e7c3698235098a088c18e928881e702a407a80f3006e15040e18df901ce3b4c19d836706c20d8c1f5846f00a61dec0f38e9a81e702a4079803703d63302079c0a90a861504079803708be20ec226844f195a039c06480c501420274152826705de0a0c1278251023a054c0ae8701059609b207ac0f5015200dc10086031a0e0d046fc420181ea070e01b80f788be341a07ac0f501ee00dc27b8db281ef00dc22f8cc081eb02a407a84f7006e150c2a089bb195a47ec201840d01ee1d8455886031c1e221c162853f0972421207bc0370ff103d622f80a9006e150441d8cad130247ec1f587852076334c0ed848c815303d40548057006e01c47248ec9176606b42a4871f1e52417c74840f5806e01c478d8071006e036c2a18a291bde039c19e833b07720ed41d9854909420fac7948453018a013c1ba847509b603da054c0a9006e01c46318e490e223a443c285491e51036e22f8cfc815300dc0388f1b0152117c01b807109ee37ba054c03700e233f201cd073007100de107855101b6117c01b80a901ea070c2a48421040212dc26e8e291396273c70c82f51caa0c6419e8abf079a22145b844dd81b6117c01b81c3015203d42a48421040212dc3b084dd035e1f7482f8541159e2e0c44385b489bb150456e8887067a0f3419d84dd172512de7688e511d3206bc7be87dd1e7e2eec44290c91601080606d80370152070c2a484210c06117c07a8541096e185c4e68e5704f60c648e9814704022afa30bc0db006e070c2a484b70a8202a4210845f01ea180c3b087530c27280456e8ed70bc309ec8e981470403084c100816f0e2e0cc22dac33b09bb0d9c2c244b79da21d4c72844219842310c63581af0e3e417c61941c38152070c107d09901b5070e2a880db08be00dc0e18603041e108426e84b68a73047c128853889bb00dc06d845f0a92150419e83cd06760d9c26e83190f0a2afc4178b7089bb28e47a08709177512de10789e91d3e1c243ee8b828843150c6108c3318e21524379882918d5083e38889510da631c20e1c55101eb01c402b87dd175902a601b80db0a8203d40e190990152154410740a981b6426422f87dd006e1504073833d06760f241e2836706c20d8c1f5846f2076013c229809d00c6043c11584a901460294054801912221aea107cdad1b9e18c40d790b71b7d070e07a86030aa2036c84c845f0fba010c01b85430a820d046fe8825136636b45af820f0de60b147cf86d30ad237ec0e1925f044636fc2f59219030609e40a988b50c2e093a1a0c54101ce0cec1b3836106c60fac237903b009e02740ed8063014602947cf8019160d083e2a18dfd13662d7c37982c51f3e0af40ff925f041e14ac25b42b7840e16d207ac03701b6) (q (ReplayFast.packedGroup 6 0xe41648d69035e42dc38f8d5885930ccc01981190ad22204406889308be00dc2a185410bd6180c05d82c905960edc1b288650766194c25c8876859700dc0198569112617ac05d82c907d6103420181010bf2226c2f580370a820cf41e283c90c6216f405b899109590b2610f8d4b035e07b445d87ad119502ee0a9914a807300cc0788881010e00dc3c280391ab2269430186d31b4500e60198785066615a40788881101a224c043845f006e15042f586030592216c01c889b017647ec363848c8177044c4d38839058a02ec46e42c9806e356c4c584c50fba2d12141c03301e2224c043845f006e150c2a089410c06300c1418bf3035e1f748498b1d0c8a2992141c03712821b4c26287dd163903c607880870bb200cc01b82831b1a0b246b081af216e1c7c6a842c9823200dc19985890f0a3542141c0f10066021c2ec80370c06363c14188231ac10a0e4cb87850da63542078c0870bb200dc5fc83330066021c2ec845f006e180c6c780f11ac206bc84987dd152e2d2c28185b481e3265c38487dd1695021e01b880301e20ccc4068033006e150c4cd85791b2a17ac4498bfb08ea2d3404388231ac5021e4cd8785010e354a078c03710d2361a019c037006615446434033806600dc0784033806e00cc2a88d2080670a0c2ec845f006e180c1648551006e352419e80371312224c2a1854107720f340198b428593154469f4283806e0a0a019c64500650a0e2a88d4081e315446a240399126150c2a0811123f6128c2069134806f154403880f1007200dc72241c38b5a16ac1e4867c826307cc02940f181e20a0c01c80370aa238ac6d782cb13a6150c2a08e4f070647ec2bc83eb03c63972078c039006e01c409880f1007200dc16440f18386154401c803710d2150c727838303ce36bc233903b16e60fac94580f085a7421c19d427183ce40ea06ec2df01b9070e0e182d3007200dc1388283038600e401b83510aa20e0e727889318450d462a8803700720b2440d818d0666150c4e98e4f10f2219472e83eb0bd649da141c28303860b4e01b8039059721a416442838aa200dc01c82c904e2207440d81c30a8615044e98e4f0b9e47ec25186c71cb909c62a88e1a838700e401b80710263154472240a9858a093a01cc037026202a40e18541050600e41fe88691db6210468784f702a6417c84d913f034a0ee45e180dba0d62c2a01cc283015200dc09881c307420ccc2a082d304e23a8c06d88411a1e13dc01c84ff178500e62a08b0b0a060e1c01c908a850702a401b81310386150414187850cb62102141c18d03860e8408c833301b60efc2a4838305061c4475085eb0b5a06940de835117090a0e2a18c3512aa0b2c25185eb03b616b42d485bf034a19443798c7884e302a41df8037026222240e1c11900e2015c6f58cf9175e3da479140a9850600dc09880a904e2070c1fe88931d9e1ea441343fd8596135482f41c383861e1441343518a8615040d0819f0b8e0ae4297853109de01bc02a839f06c1070e05485430a82224c4aa82cb084247ec0a985eb07d6070c2e04271806e0a0c09880a90a8209c41a88c691d9e209c74b81af2116427457f83870eaa0f345dc435191260b4e6228c3509aa1c7a138c0a902320e0c1388c69146a1b2c74b42718a86224c61a89550c2e0b2a043c54310ca103424681fb040e144c1dc83b5010e06940e48197023e0cc41288271049d021e3798086850700dc0988283023201c402b8cf9175e033401b80710262046402b8baf0cf63c8a141c0711bd610646074131850604c443482d30b0e039c01b85411db622241e08bc306a2069434290b71d450d461dc847a82630b4c01b8351092a04c479b87991d9d09b60d781908263161c14185430a820ff40a9826d026240ec1f5849d86c2132c1d9449586a20b4c01b8541092a3cdc76786311d2d1256169858701ce0a0c01b854107fa052c24a8e7311023a8c4118ea487fb161c07382830a82047412884cf054a093c133809b014243ec91a435185a60a0c01b85411a1e1fd46818cdf035e18c482f88810f410b4e2c380e7050600dc2a082d310d2127442081a50f0a046c0a584951d450b4e2c3803705a61e143fa83fd104d0b4e0c6858701ce0a0c08c80370a86150416983fd1e6e28d474b8827094612541a881db029640ec84390d285a7161c14180370a86343c3fa8ccf1a0625dc169861789461b1c4324587850600dc2a189b50c2e37d42bc85870c9b380c6e8861d9046380230bc037050621a470045878b0e37043c287f68b0f26d42a184a303b615e4701854123f60fac3fb8fd91c011496128824e8a2715048fd840d0a8616b42d481a50cee06843c5824b0b0e193432f4283806e01c42898f1705063c8c1df85250eaa06bc762452580e20a0c08c85250f0a3a32292c07114463c8c1df85cf06820e92289c071006e37ac67c854107fa3b1428981af0c6242dc746451380e23c8a27fc1ad0f6511ee01e803f00c6032c02783a3018910664498df4870f01bc90e84190276006c00b838708f510660378f7500b2106408144f786ee1caa26ec1ed2075136e1bb8ff487fb150c35884f701120ff225bc06f09dd127607385430342067c15281db019240ec1d18888892b051c0a28267111911d61e687e90f7511360668830884331a44408c7684db00dc03885411082) (ReplayFast.packedGroup 6 0x2c601988e70c06096422f87dd01622e7439a8263029604b409b81cd04ce3ecc16383090c6e18fc3238ee50e6317ac2b9472b9f5e363238bcf47083631c232fc199013e197c38b80330c06151c6588fb70b2a328465781e90e53405c39a4717a1321c5a391c251011d1c7e7a08f4725323b5a38bc0330c061c046fe8faf050637ea380cdfd1f6e373a32fc1990cbe027a365c263030e2244096465f8d9600cc2a386030cbe196c7a385990e6a1c0476b46cb8cb61b2c386c7350e03052c09b8267066d1bb67db8cdc8cbf1bb4301865f0cb6342a37ad0170255197e37680330a8e167437a82670bb225d439a82631f66197c09646f58bb2451466e46ed8b6600cc22f865b01621f7430185470d9616845df82630da7071c09646cb8066151c2ce8a010e6a098c0a5812d026e099c7d9865f8cd60b0439891b8833300cc04f81990cbe1aee301825919891ac666186030a8e1654662465f833232740cc8cbb0bb2027a281c59d0345066628181990c8b027c019860304b236da281c199013e117c7b28dac8333027c019819904b2127428186178c0639aa281c1990066027c12c845f0c0602c44738e328333027c2ec80330332129e72a8f9d0597180c72b4199813e117c2ec80330c06395c7db8e29016307a47be833d0b4e0cec84385c0813f158c0588033013e0b2c30b84a70332140c65544a7894e36420ccc61703320b2c04f80b11a1a12746678033066644140b4858903b604a4191832f0a6a14f492489552076088482e83eb24e5185e04f8cbc894f354c4bb85888597027c6548199013e00cc12c8d13093a3444322856b19bd066604f865b1a05027e165809f033212746ca42cb813e02c401982cb0332027c01982591a5a19146b1856b1b2d0b2e6a08d910d92354a0ccc09f0cb6361a04fc0b1013e0664165865f094e00cc24e86171d49129e0588199013e0b2c32f8033093a129c58680a504b2380c7a986b11dba0abc82a81931f1a076c0d28c77025210440a5805d00c6002a358c0b1013e066432282ca893b103c2cb849c8cbf3d2c523847a85970b2c26280330a8e165435844c58cb63ce2165c65b1e690666058809f0066197c0cc85031bfe06660cc803304b2131432286bb05961b260b48147049204aa165c2cb1d4d1aee7398a070b111316019819904b23d344738ed9055e13140ca81ed18e5197e058809f033200cc32f8dff04b21ac613186938c8e04b417dc61f05f6186a32fc0b1013e066401986450cbe0a0c2d984a708ea2b7c1b0868586ce3fd433bc14b0e69197e01982831db1191601988e68a0726d42c48dc089ff187c30d867f08d90bbe2c980ef070217f20ccc0330332196c79a8a350b123a5a0ccc0330cb60a0c2a381991d9d027e04f84ff0a05027e04f8dae83631674830409f8066027c70d85030a8e239c2cd8e2b0832397a0d4d0f323a5027e4ea89d313a202c472c865b1c9e19148fd836503ae38ac2378ac11efa3d8404f81a903620bbc15782690c0b41bc302464587d610440f18c228c2f05a42c481290a7a442c07745cfa3c644f40b39045028e04ac11a830b05220cc22e3c6470c6916fe20d81d68b6b3cfc83d8f408b1344140b4812b242204a22c3c2910a5515e62ce87228a2705a426745038cb6393a27fc9d308f6397226ac4ed038e01a2267c12b025247740a38145052208d40ea830b2222072a265c20909451316208836106ca0d9c19c833b0772115490d83b10b36141426084e3030d12560e391e7025a092c12f9267033911ee2cb8578884316742ca8ed485933a7c2ce8e708163158c16480330a8e239c2cb859b016239747a98edd0596380a058c2c90066151c2cd88e7084211ec24a80b1136a370413d814704c642ac7d9812d0b9246e2058c47b0bd600cc2a3859b05963a9c058827b161e051c1bb814b0ae912560198282891b0d9c869447b8066239c50382630e6a04b423d8e7304f642ac8e98fb3060a46e223dc03311ce151c2cd8263025a358c6e8847506c20d941b3847f06721eec1dc8b9507620734260920f09be061a23ac3eb0822078c62244219c56397c6d782af1ec2386c20cc27b07fb474c1c3c1db20a90e0e2b1865a86d718fc22a861e86a3098c83e42c98ac6196c7278563059237d216fc37710650b26019854703323b3c1648f391f5e3cec165c2af04c6447a164c0330a8e066476782831d2e02c413d8aff028e0ddc368428383d23df40d29018833328d4131812d038207140cc8219a4be07767d98279066100e61fc84dc806f158c7db403380e200dc0198c8f006600dc0388d81006e01c4019803900e200dc0198d7d08be154469e81dd1abe06bc3ee8b4900ae42dc38f8d4e83bb01c401980370aa234f46be89950c06361436987851a9d03c61dc8218810f39142ec8e42807315246bf4033806e00e4642803700721f7c01c8037010e324464b8543007200dc4b0803311262f542bc8c990176322464989610c06326c36987531915021e01c8037192e00dc01c85d9192500e601b80391a6200dc01c836b007200dc69680871a56180c69a8033110234cc4498bed130e0b2405d86d31a45021e01b8039213234b201cc08708be0774043845f007200dc2a08d8b05a609da054c27b0151021e01c80371b2500e601c80870bb2117c0ee80370a92362201cc03301e2220404380370506)))) (q (q (ReplayFast.packedGroup 6 0x11c604781af08e2408c0478383035e42dc18880330a8e166c2cb8f7d20be320c7ab841103ae432458c4471811e0e0c0d783110066151c2cb84710c063df47014471870600cc188808f035e151c2cd85971efa38421c1c3110066151c2cd859711ce023c19983830952180c2388e7289530c4401988e70a8e166c1c18597011e0ccc73d847184f6110440144219ba20f263018dd88707023c0d783832046023c18880330a8e166c0d785970daa3a9c7598cd71046117c61e83c58822436a1c1c08f0706180c3188dc0870700cc18885470b363724318808e8623158c188865b0066023c6c383831d2e0f147678fb70a8e16642628d03146e28cc1e48aff08423cd40a985eb20be453c05b81370ae606ec0db81f104d21aaa210c47103ad0f26047865b0622361c1c18e9700660f147678fb70a8e1664681815109ee3fd479a836708e20d821e2c1af1efa417c85b8f391e6a31a420d90c903ae2bfa1c1c3110cb628d4019854707063b3c13d8149028e08dc103819b0c1d0e0e32d8311011e06343f443118ac60c4218dc5331f3d0c4601983830c06196c36486ed06221c042a3831b1dae16643018f47148628fc22f808f00660cf41e283c906760d9c1b1836108de02c42298f410952054c82f914f016e04dc0dd81b703e209a437f431b80660e0c301865b0d921bb418880331f6e280c4ff854708423ebc22f808f067a0f141e4833b06ce0d8c1b0846f07d602c42298ed10952054c82f8fd9016e1abc09b811d037606dc0f8827f06351c066b08fb71b1d1b2604781af07060c440c982a50c8609447be90b70cb6180c01983330d92117c19d824f06ce0d8c1b0847d0c5613fc38b46c980661b24309cfaf1a110c46019865b0c061de42a382c904f605240a3823706223edc103819b1482183e92f85cb06610c461c1865b0066151c3018779059209ec0a38149046e023c38086ed06663b5c5008faf08420c44768864702e20e1427f863704c21a4419843119dae09ec0a38149046e117c2b487610bd646ac3098c430442039c18883131f7a226c30786368ddb1bb46854779811e06bc01986030cb6151c19988250daa209c74c8647070a190c3bc8e9e904f1e2c4118c3308be1f745c1818d02321d8419e8acf07720bd2412c08f0c623332380cd5104f6363c7db862d1ac10e0e38083831be91c062b186030cb637f432d808f104a00cc3018701035e3ebc7be8dfa904b20946df8dc12132327a412c567104a196c6fa4825904a159c04780330c0618c438048258ace196a40ec15116111e0e0a98782901b07a4136480384f61f823fcc2af1f191fd628786968fd318c476747e1828e474c0a5823704421f7e08e85c90a491e86323874b0c3613a4236447188e240aa3bdcce50ec6347a364d0231a15028607380a08d7702c41b046458a8a191c31a86630c3511c62a280b10c8e0d6423886348163191c0908593048a4362047c563011d027e22d84570dfd023e04f80b10c8a1b2404780330c0609647114645811e00cc47386c9011e027c01983330f421aec22f86450c0609647358e3304f63524220877b185511068e9814708220fdc109836102061a5c9238637002a162c22046458d92191404746bb8d92023c04f80330d751e862cb88788d93023c058809f0066239c36487a10066180c2a385970b3639ec7598263025a06948638c3d08220fdc3ab83368fab13ac88b47b38b360eda3d0c0330666059c301854711ce165c2cd87b30f4211041f587d51eae3b946ce84dd18fd1f563ea845f0c061f7c2f587e106322b8c26e8a788fc3300c93b8d6a8fbf117c301831916311f56301849d19ce2fac26e8d1e8f6716248828323065e49247e5822088830d8490b85310a5214f422088650762166c26047a1a4921e82364c03304b21b243d6c6031b911b26019825902ce1b243018cb1156a1d8470547a188221f841b092170b36058e2988529088213041d8408f811e027c0588162894f180c6c7416380660ccc0b184a7077e1e843d68167099e05a42ec8cab23d229f23d6c5d9193d1e862538163006617643018fb7196116d63018cd6894f058c01985b51a123e7425345cf8c063a7a2dac16300660ccc2da8ccd02ce133c0a58169150a34141bb90d28b6b058c0198fb7094f180c6854167a36a173a0b1d099094e117c01983330c06151c3c58163099e05a40b385b506322c147ce8b068f173a742ca8e9e894f426422f86030066151c2d9833302c6168425384cf04c63ef413d878182ca474c358c2631f6604b47f291112371129e2d980330a8e058c2d0833305921cd4131812d034a08f486387dd18662e0c8b4836106c6436423e81210b0a13fc150818882c706347db82c91482058a047c08f013e00cc358808f013e426401984a6811f023c04f87810bb234823c0cd3f011f023c64e809f2132023c6d6476b8c0636da047c08f013e222c65d408f8b6602c404f803308be176470c85470ed638a42d0808f18421dee16984dc811f273422f80330666178455f8319014a39441c28647011e1de612884fe8ed700cc7db82ca8eab180c6d1465f8c0634d224ec603193506663018d6a8163197c0cc809f006602c424e474b8c8e187a268d2490822134490d472989420ec224ec6030a8e239c2cb859b19ce1ca40f48d1e816300cc12c849d0c06239c058870d1dd5) (ReplayFast.packedGroup 6 0x79c89f81e9176a2bec8358c6485c701cc2f4425780661274039825719722a0c4b98cf70d5e0f0459e42578f06054c82f914f023a04dc11382d104d2095c37386e30e4a1ccc32085730b4e17c40f48ec883c700cc24e8faf067613b41bb8073067a0ee41d983b507d6128422981e305c6025c28e856f0e1a392a2b7c1e9026a15bc2e0451d93fa2b6c71386af17221f747644097858a3e7c0ed813904ce025c391824e85c7054c08e813704a2099c04c85f5049d078e1dc83b509420ecc1f580330666147465c873504c62a0c67f897305c605e40f182830d0219a45f08cdb24ce140a28ec15320be453c08e813705ee089c16882690132095c06280290a3913b60198073093a0cf41dc833b06ce16247d785c909da1de41d98f190bb23ca23bcc3eb0ef2078c63044ed944a00cc72382831e523b1c3ee84ed17611de63bc877b9d8e20347944779823204bc37982c51f3e069492f823500aa43240c1801b15ed1626019901e874711dc1ab833d0746114a085c10b021a0232109c27d042605220b3c0331d1628840b3858915e60c6478c474f8c8e1d2c3d084970a6e1ca609085930e2f09142fe46ed8ab6162235dc6470c310a064ca82811a7917a676185d91d91127603980330c0612746f98d351962117c35c86a10e06382c55a83670aae40ac32381210b2609140bf85330bd237f47b28e0e8bd3165c2fe45338a6e112c8b9449d893a14cc35c86ed0c0617a46738d190aae191c8158d1d093a14cc01986c106ce0dbc2c98a8d0bb205cc0bd8d0b19ae33142cb880d0ef517a624e853308ee1bb4301833308be1a8438186bf06ce1aec2f48f452056191c09087dd0aae16842e287790c6e099c05045e9893a14cc23b845f0bd11aee24e853308ee117c35f86031e8217a61ab833d07d60ee439484528a671bb4301807300663404766845f1e62176478f86bb1e5a0c6457e85331d2a17a479986c98b2e3e9a299c56502ce14ca35dd02b0aae191c2cb833d07720cec1b381210b2602c412285fd1f860ec22f4c28303d2453c726449d8dda180c0398199093a361422f86c90a8a36842ec8d8f0b2e368c35d8da10066191c19e87dd07722d4c19d836706de04842c98a9f0bd205ec3a782f518051c061f882768ddb180c03980330dda37cc69a8fa908ee1ae47088e0b0bc23d8c6fe46ed8c0600cc37687170e023ea468f871f1a16178435c8d188e3f0fc482b47018dda1c5c23b87010c06117c35c86a10e0617643ee83670e3d1de65838779177d1c7e0c68333067a0d5c1dc83eb24e62c1c38f8bbf07fe1de64218c708e2f1c04301807300663404517845f0bb23c7c2cf85e111ce3cb42b28e950fba2edc27687831c991c06376870108ee180c0198d1d08be1ae435f8f550bc23d12380c60300e63cc2376c60300e600cc24e8d8508be36842ec8d8f0bc21aea364d02b0d77473c6ce460f82f61cd22f0c55711cd17268158f2a8a6718c4726451389663c7a140c4ed169101ce2b18073011e00cc3018fb711ce3d1468e82811c1d01ce2b18073011e180c77480330a8e023c2cd8ed319c60a046ea40738ac601ca220c1ad1ef90ade1fc82768503117c15b420f8ee2093a039c073041e0a04301808f0066383c68e845f056e3d1419d8fcb06ce3d641b083eb0822137464042818066151c2cd8faf011e0a0422f8441056e3a6c7a181e90506394c19d914f06ce1aec79e4441811e00cc7068dc503d20a0c6d9833b229e0d9c35d8e068503023c0198d07195a346c4c1897f19a607a47be8f610506426c15b82a7055633041dd81a704ee04e409a83f50502027a107c27b0292180c04780330666083c68e845f0a263d147e58441226e17247d988031cd1144e0478603056e383a107c07304f6051c01985470b3614cc107845f1f5e0524047860f1ca628ec36a81ad034a2ef43648b030bc2144a364c08f00660ccc18c80a50d923cf2307c07304f6051c01985470b3614cc107845f056e09ec0a380330a8e166c299808f066626ec6d986d5035a06945b2860f0bc22ac418c80a51c0e1b261c287230f41183e0198faf0292144e89b860f22ce0cf2107c0330a8e166c7d7827b028e052c0478d07195a346c4c08cc10daa06b401c81a516822f9c2f08a8b056e426c1dc8335041d01ce01985470c06023c19985131b4234c422f859b1b1612c41d383b907822d440398d570d9236641c286470f4209247ae863a8d9300cc7d78d9f13461d8454d86af1a8a0bd405d8bfe8d5f098c39a812d02f2072c160869184f23eca039c08f00663ebc4d1833304f6051c0a482370daa069401e803f0c1e0884039838502e248843d0460f863a17247de869101c23f3c33f867080e71784039453380660ccc1318fbd0f0114960a592328a27023c64b44f780662c141418ace898b090c03f44a988920e7a24cc14b225d11d60f38c7685c7188430d852105c511c62f485c08843039c84741eb8ac607aa1e2c1ad03250e0e01983330a250c462588e9e811f158c04742e3893211b2169c525023d023e18880330a8e166c2cb88e7011e04641c1847108420b4c3018d63140e3b7423a836106ca0d9c248816308fe1eec29f8b9507b20ec427284e309be00fc01d8621047e0b8a169c3110066239c2a3859b08e210841c185971dbe35ac6738eeb08be0f1462681f305a640ea1e2c3c50621)) (q (ReplayFast.packedGroup 6 0x34a424e859b0066407c3668d2e803b021c24e803306660b8c00e81dd031a078c2a285d90e56086469f834d099e09ec0b281490d62098c7de4219835e1b544068d5083c7077400e82e3010e127401985d90e563ee46a8834d101a34fa0eec01d05c6021c24e81dd0b3a322c84c8d6083bb078c00e8087093a00cc0ee845f06e9077600e82e3010e127401985d91f72407c3ee8d6105ea077469f41e3803a0b8c0438073191e42646bd401d85c6021c24e801d03c608642cd80331f5e3ee480f86cd1aaa0a0c6cd42198b3600cc7d78fb9203e1b346aa8d43101a366a0f1c01d03c6117c24e859b05c6021c03980331f5e3ee480f89951a9e360c6bf8761101a2a5469e86af0fba2d2200ec1e308be12742cd82e3010e01cc019801d05021f7480f821903bb135416286f3123a0772140c073093a021c17181e308be00742cd8033050a01cc24e808705c6078c22f801d1f3e166c3798235034a00cc80f828106da1f42140c2c51a86497c3ee8b4f057a268413c82d2803b166c0198d5f050200cc2cd901f1f5e025c19982c51f3e1bcc6a78d3d1b0635fc92f81a5046a054c2f581830676424c2fd88b506ce2a54290846d093600720f1c49d010e01cc0f18c8e850304643ee8280869b3544141872a85c7021c1718369093a00cc1ba845f1b1612c419d834d08a50dd664884b11f5e3d7c64c4369893a021c171859b06d21b346cc4369893a166c2c442f59aa21e0c6c442e3810e01cc6c04285a03e08668e78d6483c7166c019901f0f8503c62ce84d4813f0d4c24c8134810f078c35c81e3010e027c23b849d04321654142870306ce1a8422f854500660ccc0788f65055b0d5c1f88e0c81e337dc55581210c8e1d3c2c9825d01e10a166538f63195d08660f186b90066021c142845f04310a1680f8caa8433078c04f80870066407c1d18df683c701cc0438ca5013e37a484c8dee813f027c35c809f093a166c0438033203e1b0c65541c3857e1a4204fc033093a166c0438073194a117c7d7901f1f7237c46de8ded06322aa404f8dab02cf0c6c2b68dcc813f26c401986af16ba1f746f74087813e127404385950b3616742a2803303c6059c0e186c106ce0db41b78285055a28e458082191ca21abc3ee8bba855b00cc17182ad05ea0e0c30784f685eb386455f864702e6164a171ce550c1e2c12156c1e90a4a04d2142ce531e7a183c58141e388ee13ec35f83350d81070e04f849d010e16542cd864f00660ccc0b386c106ce0db41b783692502078c0d78643032606447c8811b054e0aac11482850df21bdc0f48fff1f2a070a0f1c5451e7a191c3a7859302fb09448b74167893a16542cd859d0a8a00cc1998cdd03c61a8438186470e9e2b741b3825d0b260484078c17d0a6617f204fc0f10bb21274043859d0b360b8c04f85950a8a01cc0198e431e3a0a0c67b845f02cd03c624e80870b3a166c171809f0b2a1514039803306663924797828304c633f4748874f201a117c794831915f1027e24e80870b2a166c2ce854500e60b8c04f85d9035e3c7440686d51d15027e24e80870b3a166c17181190b2a1514039803306663c6c79784b1007233f4631845f074e0ee41e08bb305ea2be43b080a51e521c8c3a74087813e03c40438033203e1b0410cc45f06da0cd427d8d04813f03c422f80870066407c04f86c108aa00cc1b68335197e1b2c68a409f810e1b04019849d1f72407c7d780f1089e115c22d845f010e11dc1b68369066a25e44be8cd11a2e0864670835703d23d847be83fb02720a9c15581a704d2027a10cc033203e3ee46688faf1a2e07d45f2897b12fa25e43848b3f06ae0fac1fd83b710be148c25d81db041a040c09c813500b609ac134814d00c641bc0dc802e83bb07040e2821881e300cc7dc80870d7211dc35f80f1093a00cc7d7901f03ba0d5c19e83eb07720ecc74c8f3f050639420eec033093a407c7d780870d7203c40ee83750de60ab470e81c7170d0dd624e803319c238b45cb8a0d0d421abc57042ad8de60b147cf82ad038a071c5e5893703ea497c9338b2c855b275c5ba8e630e1207d461241dd810e11dc35f87dd06ae0cf436083eb07720db41d98f3c81e300cc7dc808708ee1afc24e803301e20774360836d1f5e407c79f8e9904af203479e41dd810e03c423b86bf0066407c0f181dd0d723a620f1c6b91da10776019849d203e3ebc04380f108ee1afc3c181dd14723cfc3ee81f517761c2463541dd8066407c04384770d7e3cf404380f188ee0ab2043c0331f72021c24e80730066279c80f8ccb1d1e117c18c8acd01e2385c35781dc81e3021c03981e31cde00cc24e901f1d1e332c22f8319159a3ebc74980f11862208c74840f180e6332c22f80f11d16176474840f19d221f745c080f10679078e019849d012e021c24e807300663e7c7d78ccb03b63a4c22f81e3186240ec19e83eb07f20ee41d98e8a83c7279c38481dd97021f7474840978aca3eda043c49d00e600cc043845f1f5e407c67d809719b633fc14181e9229e32e204bc033203e33ec37982c51f3e25cc92f81db046a453c65c81c503b9021e19d84ed06ea0ddc0198073093a0cf41dc84311f5e078c12b851d012e172438680871c9117267618e2713fa2b6c1e086af1721025e7cf809703b61afc09a86771c851476039878302a6417c8a781a505c6) (q (ReplayFast.packedGroup 6 0xfac41991b10012045c08891b10ebe0014419805900b60fac00385c522f5001e0ed8007001327cc4f68fd913dd001e0ed813904ce14ca002c75f022e04448d8859d065a0ca429e832f06461d9c1cb800513161de40c489a10bc60dcc0ac89a50bfe22cc2f589a2800b1d9c3af8117022246c42ce832d065e1e1c1b7800724c227849058181138a05441b7859d24c20cb4194832f064619b450b84770009001e3af87670f0e045c08891b1065a0cbc0c48287000e045c08887b9026a0fac06c4005822e04543be80050f91001e29d852d000e00242408117022a1d6423b924c8f0f16741cb875f022e04448d8832d065e1de40c487870f1e1e4439a85c48f23044408a87c68f1f045c08a879d0fa6000c45847878a7614b424045e38b3a14f419782110d1a15747ee85e2872f14ec29e839d24c20e5a3b3c7670ebd1de62ce902a8ecf045c08891b113ce3e7c0ed813502b20544512920b13911d7e3af8761858a019a3afc9150a5a14d425f89052492243c23b811702220d5c3a7c3eb00b50f3e1dc83ce8e4f166406a46d7877213ea023c047136225cc066892a8bbb15547ce45c58b8a1fa44f6428793ce0a1c48445c582a205644eb404b8dae09ba022c1170222044c025878f008a22e40118804808b0114024888e8b1b11547ae44f982d20102143c37313d9011e4f38a2b0a5a045c089853d065e0c8c4a78425044607cc143875f008e201a20fc55d0c6e17142c6404b822e044420f84f90bba00a43b7804b0efd177608b811102261d7c025875a89f304440898027008e00943ec441f883e00943b0441f822e044c3c380290ecd05a627c85dd0f4a05a42ee852d0a7a107c3a784f9106214f42b285950e4d05a627c85650f7605a4918474f865e0c8c296853d0bba1074426822109f21cce2b286fa8bbb13e40d2811702260ca4197832304f6474c0ed883104060754110884d00760fac1dc83a5032228022ebc779132d13e627c811702220164399805b0bae17743c844f98a5a1d3c29a84bf034a13e23b0c1110226201c02287e68e9f20bc08b8113140227f44a4874f00760ee4857474f86520cbc0ea473386520cbc0ea8117022600ec1dc852d0a7a20bc20e884d034a1ccc3b08a008e671ccc5158a3d215e2572399c73302c21d3c4a7482f822e04441978323105e20cc92e482f906220bc3dd81a5106a048c7da8a1112ba42dc4f948358e6a1eea418c52d065214d419188309067045c088841b00b520c616384c300cd20be0d2882f065e0c8c2d9821d022e044402c89491efa251a417c32f0b661eec29683290a7a010c211856303aa44441b0832d065e1c2c39a47918f760ca4197854703aa154c88840bd822e04443c880bc8f5f0fc41fc894e89f31e7c03340cf877214f429a8333019e41740d284f90f5e007448a89d3219227aa3d7c01d034a045c0888113022a46c448a89d312ee25544cd89b5014a039c08f928d0f5d209e08b811506720d9c84a801e904b14f429a83de815f02bc4df481586520cbc0ec47e982ba05644e047d18a5a14f42ac85550849033e194832f03aa1eec3f487d10666444406781a5003a27ac40a8a068fa31eec3f4833322221f44196832f0aa21cd480f8188902b42dc4aa480393d6281c7b08a4c8fd31eec19991110fa215447dc47d186520c8c1d6859b0f870b1c03347bb86520cbc0e847a58a5a045c088853d00b2016c10b841c8f03128415280668ef326940b089408ec31d3c5158161129d1d3e857912912b91cce4f490b712a113e608b811509f102c62a680b08e4b08f40c4472386120b1a385c37f06fa062214fc29f1ff51c0e24d80b48df304ac2a081468ddb152c2c946e784c6154430f46e39fce46e409646cb8aca09ec35dc147046e0522358c48f09d214fa354c4eb2335144e3508de90a263c5a350c6a11e4e12d46f546a1896212bc6f946918d2227640d689388d3f11141f44691835e06cc49046458aa604a2320c5510f49183e0e08175025117f611e913a8beb12c493f45e98bd217c62f884b109663c022f8cf09096a3be22f4cde71bbe12bc6ee45d18b9236dc6d784af1b5917267e284b50966393a2c4c59f057e3efa299c55104c63ecc0cb812c86230c447538dc1096a3a5a188c311096612bc6df43118622372221ec43d0ba244e2291c59f033d13f627e82d68a3b09ec2b2863c8a373f6c26044fd89821384939425f838a097c0d08543025913de02c881500b913b622585fe899f13ac07044cb89be123c282853e895b0f041d3449d868e0d1424791de87030e04883858c89330f5c1a244719d7e07cc736445b89663e2222bc55920c1103e0a890c90a3604d2202c1ad216d03d62b280f487cf05d41f340878a92021a0b1c43b02c503e608780f884631a7c118423b888e08ea1d1c69909590e162a492428427159410943838aca1c2a1bac5490d750da62b086a8869b15641c242f58b3a1bca116c42d04590b8e2cb840485a7156427e42bd8a921912146c23d05d60752142d1b309950a0e0ed85028503159410491b3051908662a18541081e1a3493981e38906179c22191fc83bb111c885417b8a9a1bb20b9c59b20c105962ad8173028d02c60bd812a810f155c0eb8389016101ce2088364803b007404380731a520594695849d00663ebc69983f122f234c204fc471013d0596043801d00e6) (ReplayFast.packedGroup 6 0x496449440238012008c4a58029935e007c066897080470024011813d2492213450983eb004f415c50b4023804e128400481170226035c011894b000a05a40208929142a0e9c1e18a1a804f002408b811301ae008c4a5800502d2010449489f900ce0a942ff4023801226bc06b813d01ce008c0b482c501b1008e0048117022601040118928803f00a409e40098012007c1978329012a008409e802701ce07540114027865a0ca41978323003a26da00fc00901ae009c2cd811702220cbc191811507660fac00e895524924854511835306ce0dbc1b68915148e007c8b880588013035c013846524e6001425083eb001200744aa4009827a0cb4194832f064601144db800920ae26c204ac397065a0ca41978323003a24d2022cf8920760a941414027804e1d7c379802701ae045c0888045000a26b44d983a507d626ec383805e8047008c3684045804e250c04a8044814f076c821404582d226b44d983a507d626ec3838044812b035c0138761217226ca013c0d7027a0444089811509ae029c00281070782009c0df893f019a1f943da8095012615e44168633102106fe1e0813d0222044c07387e5019a26042ec8976820f04f44ba8951019a00a607380c30f02086a013c027128a24fc4a88f6912b5009e09e81110226039c01187e521020334481882712cd008e08b81110226009c3f280230ee5009e08b8111022600a4013875a814f135c0b48113014e041c4ba8a3b019a0f340d987fa820f044408983c1095a12c48ba81b31495029e0b4813d0222041c089811511fe28044b78a0f078203343ee87fb0fca00b43da846108c60e9411781bf01d603a421780a689af045c08984d70e9e05a427c8041125a06540ed81170226010408887591236017c1f5917912751d6609e8f89096224c23a7c0d7000a135c09e839712363e24250876089af0a9406cc52d0a6a12fc03340d789ae1d6406b80d924b204f408b8111127a24b425a8f8912361d3c82d40d78eb2035c3afc397123d13e608b811309f224923acc0d901ae1d644d989bf07820e9c25789b48eb3036406b86f30eb240f427d8a528eb30364520860314691bce1e083cd1475175e25783a68a6714cc09e85d7146a130c52945d7827a3e2422d84b1148114ce4af860312a9130e25a8f8881b314b41948535064604fc260853281af175c26b852d0a6a27e492c892901ae130423240d7935e287c2968117022214d450a84c3096a019c06c83a9074e031c1f5802900be065c06b46d1822e044408988550fb200943b745ff832606cc50d45d7831a0ca419182c7027d135e152813e897b26b40f489bc8477033410dc0e7018904fe033852d0a6a130205ec52d0a6a12bc25e80bc827b04f44c9801d133504f609f852d065214d4191813d058e135a09ec54f027a0ee41a2821b027a0ee492c891d0bae265a09fc13d0772496448e899b003a264c2a7834908aa08ec1288603134e3edc1628f9f049e076c133813f0272262a2ebc3c3134514ce23282c684370d9c09e83b90b3609641d983eb06b60d4c4ca4219829645ea09ec21b132e04f44d18533123a167c4c781b306520cbc0ea859b0a6a1a0c2cb83230a5a1a5c4d38219075a1f0a10cc8c10ca2230a09ec533123a08644a085ff13261b448408905104e175c09e89a48da3175c4d286d1027b04f44c446d18bae2694299891d035a263c368898b0f0644944cf46d1834a06b44c78607841647ca2ffc54f0bae3e9c4d245d784322504299891d0bae076c0f681f3131e262c0cf81a5102a046484091b68bc706b40c845d78b6608644a08533123a268c233898f0bc626541ff8fd90bad178e10c89410a66247408b832f064604542f189930a9e1d044829081034a3e4c0cf45e3811e268a10cc117022208648d8898f00b2076c299891d08ce268a10cc21b132e49244ca8117022a178c42682190031178e4c58117022224142f183eb00be076c09a81590bad178e32b85d7a056267a299c21b132e045c089902d13260e5e1cb92588437086c29983a102d201a210dc533131e045c08885ff04364004844805e843717fc2f183a10a6605a408b81110a7a14d44a085d70b2a086c2b08f8507c2460210dc941074214cc0b4898f022e044419783231316086c0f3877f22fa21422ffc91d0a66263c0d989a28bc70e844188533874e12842998067058a269a2e2c5991f5914ce25a898688af0334016423b847625821cbc0cf00d108ee048898684330fac7c34009800a0cbc1918f9f20663e7c004823b058a001419783231f6e0e5c11184570432181c8d0445786b2120a1cbcf9f04163edc00382f500120d9c2ce853b022e0ca429e832f022a15447c281d9073e496406780171432286c3688a1c8013167422b8008843300142ce832f0646068c337868d044503664d7894b1f12264a004c329065e00242b382f504f6051c06c81d90ace46d4196832f031616747db81230de50366196811702260cbc7c7925103150026002852d0a6a0cbc19182c51f3e019c1118fb5043212fa002c117022a0014426800901b20d6c00c40d9822e0444002805904221de40ed884d07d646c4925814b01b2292c51390571345036609a89f31fb227b2004cfb70ef2001408b811123620cb41978115002e060c09182f4800f167422b40058b3a001422b81170222001402c81db00b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x145e6b185a51d9d14061b290cd064513e6032804e89cf2a946e683731ba50bbe2ac82ee822b08dc19583210b3a0452197c50d065d0b4e2a582d31f8240a40eb848f09ce14341d680be89d3191c3a584e90c35008e0118eda845f155c2e340239baa007475e846b08d211540118ec9045e180c774422f803a3af42a78fb5045e3b4c279c56304b108be77384b108a611bc2b191bf06ca08bc62444f1867e4672011c6031dd2007475e854f1f5e3b9c6b384770e3e3b4c12c82b521da008a26bc59b032e0cfc25d83b48047166c2a78347032e12ec01144cb86ce3fd2023c391008e3f0225fc3cd23b112f62b3814683c71a342ca81e2894701941e190fe893b054c08e4437862a10da216c30d049d100614980ae87cf166c1f3422d885a16e41168705080103ee17c850101f51256814837f21e90c0e181811289070a8405742c385ba02bc16181d4866b121419a871c846708cc5aa8da7036636ca21bc51702050116222804485d341ac174803a80d710dc035447b88f6118c76481bd172111ee7248b6f0366389a231c1af035a2eca16dc2db060a02ba230c5b7022510e62b38145028e3f9c322830b00050c8e7c1832324c910be23f836488473aac0ae8e20882f33040d98b3487cf12e41da43e1835a2e22119c233037a06b46ea423396ca06bc5ac406b846601aa1efc29b01650f56038854682df16742cc869682d705ac0b780ae85db13c417680e0875b10e41d5c38b06890e5e286834508720cba1adc59b101d0cc621d844709050b8e17184b9017d000e0018586865f000c24e432d80061ac2194c0030b750c8e00184ca85e7000c371428780061aba0bdc00302f50a0e001849481eb000c07a422f8006105a0e5c00309e506fe001847a8353000c3844197800649ba0b4c003251d050e00181ca827f000c1f3413d8006499a08bc003206d045600191c08227000c8dc411180060f52083c00323f5036600184a281af000c17940d1800614aa067c0031fa102fe001853e815f000c198406987a20eca033c00306be132c1db404782ca15f414a910c808b00d493840298a820d6c1a240278a9e3ed2004c59d1f0900162ac90be8007009c00181170226045400289b5001240b42cd891f24c226e4023802913621d042b1890704b2154c4d489bb037a424a014c13d08ee0d5c4de83eb07fe0342004c005136a04f401389b3015e26f4004871f1361002600280270a5a14d425f80af00ce0b144d682a5032a076c25e925713550016013853b0a5a14d40228005097e019c05782a5058a281c401856500d100160228027000604f4196811702220cbc08a83a10b3600a49308a47000a1d042b19249122a09644aa855301ce01944e9818b02ba1db2002c045004e166c0238a4d027a0cbc1918a2300123ee400289eb043a07d491f8954808f166c02f8002808b009c00180450b36011c02fc55d1f09011e0138045065e0c8c05f8005043a48fc013804500be02fc25080030226045c816800904b2158c001813d008e11dc36090bd08a502fe00180bd8b3602562b28f84800b166c1978323000a0b1411181a280bf000c01380450b36498403382c51f0a019c152813d022e044419783230aca158c10e80bd012a27744fe847706ae07d41f5805f129102f609e8a2b08ee008a04ac13d1ec2279c360836724a20a1a022c0270a5a045c088853d0a6a0cbc19184bf00ce0a9416280af012a15942b1821d083a017c02289511402412c51e40af8006026e2a78fae812b019c16282a50a7614b404a8a01147a3d844f4806984f601a40d48480812b12c48298067058a21340224069800614743358f84808b04f403382a509623e241968329065e0c8c110894912ba3d844a3827b23a619b43d7894f08ee23c2013c52d065214f41918009027e0a941638fa9004e151c473819b247e108c29989bf136a26cc05e8942804f00241918329027e0b1c7d485630aae02bc1918329058e14b429a84c1004d00a6001832d022e044c194832f064628d48168934804f009c0148a47149a294c0208a351f460fac32b8353122a0d9c928404187e2416a014c13d20ae11dc1f586031f46296c7b18a40804f4954511401f8bd61d32004c54f0007002400180cf0a7a14d403483e88007002429e853507be000c1f5801f0942019c19483231f461ecc16340038a6a14f4004800307c204f40149249004e284a014c94b000600a449440038082000c4d7404180d2007c2508067054a045c08881a5032627e40cb80588007010450a801f0942019c152813d022e044c08a894b2076039c0ed804f00d206940c989f91f1e3e8c4e2811b0296000c00b890c8007052c09e90932192000c50c89e101361f440a140419f62002200fc01f142d008e80383b6803f002429e8535202200244128929003e008c08981110fda04543e0853b0a6a25c423680851131008e011894b027a039c4d74023803e019c09e853b0a5a044408a92491426120423b87d7113a024c12688d2803f00241d583ad022e044c29e832f003e3e3c4fc8069034a02fc4a590b7218e278450e85610322076c2f291051fb9007e00f92451295007e4d7813d001227141d5801f01ce3e2415280232376069408f853b022214d408a897108da020c04487be8047271450d811702220ca419789f903a206bc0c8885700921dba004c0090046) (ReplayFast.packedGroup 6 0x11bc301809d014602943ab8ae71e02005c17a814b034a048c08d8e3688fb00cc0388d6d1bb6039c23e87818aa238d23bbc033103d11f611c80330a8240ec1f5844306063a041b2878508de049404e81d708f9110e81d83eb006601c42a084431cfa0d9408b846f1cfe1d9604e875789621afc042821a8b07154471b447d814a2ba2221c785040910862db841b0bed0c0e01980711ddd08e6019807119d23234651823919d6045c0df889307d633cc5ef80e70262332413d916123a508e60198ced060600cc2a0823919b20bd41628f9f0842332413d82070007000c1274421806608e466c87770aa20c6c65b423980660e840388ce90a8608e413384211992110c679868d03f2160494882c1054a00cc3bb85510c9633c465b80af2092054c84e8b3b1ee62a043bf812717bd110e3bb85510ada32da210c23904ce00cc6518ced00e233a410184bd19e609dc019807119d215041f583f906c20d942178bdf0b0611f42104239806601c467485410eae0fac1b08365085e11f411c820304f612f4679858307f22f7c210c5f3002a12a211cc03300e233a43ab83eb031a328c67684b10742332411c81f9084108e6019807119d215042178361031a328c64682a505821f8c7c48bdf00c217cc22182390e8608723abc033194609dc67644218ebe04e20fcc54303f10c1e60e88931c6d08162a48124824f01bc357830700b1049609280331e0633bc6f08d730f023bec258812718aa086c11d84fb0196459c5d241278eae1d9412481250066108475d80711de2150421a841b20da16dc7418079092212a400a806f040a049c5d281ad1c751d5e0198f031bc21e0477d84b108423aec3b28d7300e23bc4786803918aa0fdc82987568f0300cc6f08d7308423aec0388ef1022e06fc44983eb1e1a137462a47658066108475d8765054a093c12887890aa2190c71d412580661d941528125049e1e0413d8e828f030694102c03308423aec3b28de1055e3c3c78180711de2150c2a08f7d1e1a06fc77d878103b6081413b41f983d61a3444181f888431e440198c550eca0a942a181a303b606840388ef10a8235cc6f08125049e099c2104125834a0944092811f1c751e4601980711de2224c77d8de11e06180c3c48f0f0352205c5d2476580663c0c01987651e1a35cc0388ef10c061e2478785511c76378467787911df6045c44983eb18aa137481d8fa51d751e4625891bf18aa3da45d281a922ba3aea3b2c0331ae601c477881bf1df6180c787868d1bc212c47c48c55083616dc19887648f1b15443c6478f9fb23c123c6c0331b52389401980711c6a06fc449811707d61e340198d3a8f1b00cc71f84dd1839045e2a083610a8615041b283b7022e0eca3c3c6031d111e060c88eba80f30d9403c85f28eb705648a5463b88e21d6c617447188e2079c0f68e86861f0efc7b2827d867211541b3827c8553191c117863b061e0aa23bfc235047213ba3bec5670ef349a41bf832f8e9a0cbc1b0474d85aa433220fc543083d1d062a487a08b27152c2c944238232108a0f1c55d03c5019e2088066850f154414342e389760b8a179c55305e50a6614c874089d3152427444098abe102212fc2b904bd1d2e2a4874a828b15840a245b788364452170c2e10b6d1ade2ad91c887ef158c1fb41ff8b3207fa343c6470a921864173874a8a1f18ec2878636898b112400a84c482171564085420b868a155c21c81210c8e14a438b86ec80b7018402d820b0e9a44aa31ec63d0c6e1a1c26b8511092602fa303c59f22b50c0e3018cf48417110c896414586d2082c3038599028a1adc18181a28ee7180c62d476f8c06388a3b6c603198918260de90c88baf0f0c2eb45939f820e4430485928e0b1c140d681af165d1d9e0d681bd1891038619380e08ec30ffc1f98f428a1b06f40d68ee6883b143405f847d08391d6e3ad8c588ebf33cc0f48cd88eb707a461f47598c9602ba276c24709d91d3e5cd81af179d105e20b81ad035e2d023a6c44506891d0611e8fd28c47188c337471d89c2141c7e34709890a2bac0a98aca84fb0dd483a812084eb09f413a80ae8e0f097413080ae8e0b2c840d98c268de70fe487491be8dc70dbc8bb4143815e050c0ba81268da3180c6ad46bb856a1ac60cb83488d5f01bc27b4697846e0c2c09d821c8cdb159c0a2410b86fa042a1e7c367079d17ce02d85f300b919a613d91e08c6738e42ffc6031c81121655d8e3b02b23852218caeb003a2c2219ac431090a134c19a82550dfd17960a8815315c1108e2e3842315a9171e0a88153162116ee5de81af16e116de334920e89af14a429b84808877166c201d15b09323e0c21d84d686b7158c1ad41818c8e150c2a281210b2609140c04069880601a22c3c63b0c6e0c243fa457d80764a1c01e45798e5e188229fc5410c3d10be2b1842e8a7b0de405f44438876112402d4439868e04842218196875b407c2a385630739043620383b28217152c1b18361075a152c19741099f060f5c2a183b280272814086898d0212004c4fd84771319004e08589f708720dfc009890a8a771e3431d44398ac6263487c810d0213042404e4013821a043c1b3837d0026282c0a5815902ba276c21c89c28a6b17ac3f745258aae1524292410b92da117c08545338aca084c35d80ae8a5b0ffc7ec428b84f60a2a295c3ff09b9)) (q (ReplayFast.packedGroup 6 0x3f6c1d840d98006158c06c810b04b204063018e6481b3158c00e8e3b02e617fa051c59b1f09015e0ac91408007153c001405587ae4852026c37b10b900ce8d281010a2a0d9200bd1a724260d82001c20500060134051803300aa03640928057038e07e400b81e7022e06fc8a78582822f01340518123000600cc77f811707d609c200bc04d014600cc001805700aa03640928123038e07e42a18239037e3afc00b81db03463e7c152845b1e2908e602680a30066000c02b805501b2049409181c703f2150c75b801703b6068c7cf82a508b63c020e3c04d014600cc03882390c06071a11cc1e7060507e66ee81bf1bc9071e02680a3006601c477b8eb51f3e076c23e4057824a08e406c803303f2015c1f5827710421e04427405781b2180c09280550ad2000c019854106c20d9c14280570bee071a142c04d014600cc2a1854102a61e148a7857503b6420c23841f9809a028c01980711ada376c07384b109f61544062823b077238d40658b9f105200fa0e3c5511c81049602a80331b7603640388e7d00063a1c0df8e7f096201340518d4d1f120a940fc87868247000c01980711ada35dc0df8d6e81b300cc02a8e8101b215448a78e3881b300cc6ef8ced009a028c0388eef00063c1c0df80551d02150c0ed81e71d721d0c0cf81a31f3e38e40e382a50bd23e045d1405581b20154092812283a343c40a44125800600cc0e881251aea1d4c3f841d1809a028c00180330a8209ec0a481db03a240ec6f241d18a8209ec0a481db028e1b2c2a8804d0146177c28e863706b20a7c8eb801900c60142092cd77028a3572091c1d103b60494019807106050156091805483a3150437d40d98a820fac37e8055800600cc038854100aa03640e88ef506ca045c2378eff000600cc02680a31bca039c3b2823883a3015406c828503a10c0e2a88ef304da38d2142c033040615443018f1304da39020e8c03303a2051430182031d810746092800300663afc6f2804d002e028a092c003006601c477a81451d69036602a8003006635dc10180a98c0635e202ac03300063c1c0a28eb90066207c13688188007013405180330a86000c09288011032036402a80a881b3013405180030066200409280d91d0207cc3c740a981523f62092c00306050366001804d014600cc054c3eb07f2045c77c405583b607b406c8eb8800701540928003009a028c01985431042213c4118dcb0c0603640fd82071bce1c1c0544125840a015400180330a860494142811707d619047ec81db03a10a16092804d014600cc15b858283a303643c6412583a204940198d7483a3049402680a3000600cc0e8903b07d60fe408b8efc83a3049402680a300aa000c019854303b607b406c8ebc824b015400180330a8604940e88d5d01b207ec10387070c0602a46bc41d1809a208c0514125824a013405180030066208c00b903b07d60fe408b8eb6824b0154091c5410df9015602680a3006608e402a8e851a9a36ec2a880e71c2a208c736860308863e947444055840a0134051805503e6000c2d980330a8215a405d86410fe217ac00b80e7043e3f641f5836106ca469c8d2886680ab00cc4108789109d000e02680a3006601c42a08ddb0a92154477981251c6a208c05d8eb50c0639f415b8ef71dda09ec17a8f9f058a1624001404d860e15440918055009a00cc2a08da91c7212c41d4864107d6205c1fb839f16d9048e2b4820480af154471f40558c0201341d0803300ae015474081231cda15247428125035e42743018acb1d12047c0c9826d04a20a940ed824f03f209e474386af221e47da091c05500661804740804d00ae21fc7438dbb04720e842a185410a923a1409285eb0c063a247cf81a903fa2dfc3de83e3221e4794226405580ae0464300803300e2150c2a08711040a15a409182850c063af476083f704f6084c3658149028e1c1c0a5824f24b60aec5c781d100aa13ba091c2050ad2015c019854107ee09ec10986cb0292048c8458707034a06b41278ba7108a015602a839e850b3bbc75c82851d01180630082050d161cf43a1c0330f0a3ae239ec6010e7a00cc40c473d8d161ea4102433186621d0a345c7770c031a2c02b868b009a1e44102873d0a8215a4019905f102e1e140d78601171d1e46345873d0f1308143c0c0330c06379c18d87a91b951d5e0a88ff48e7b00cc3c4868b0066180c39e8f11229e1e140f48ebc8e7b15a401985410b6e106c03c84490e7a3c4a345c0330c821a2c01988208d1708142b4804d006601c42a088170aa238d45b6860187ee0e7c254c3eb04ed0e7e1b0836500f21b9424884a8809b010c019830711260e7c77f86011cfe00cc77c860310b23c042a88efd009a0c6c4068eb68c030c1c449803300861c4475b855104f63bf4091804c873f00cc1838893086a39fc6ee887f1d6e16dc83684910836150403c823910b211240318569073e01bc5d080cd062e00ac0d98600860f00cc038878100af04640218057006601c45cf85491de63bc40de905f1cfa1c4413d81231d69028e0198551183a315c2a08c530c06316c0518c2f04f61b2c0a481470296496c5938123187e1a2c162820724be02ba091c5410c59028e0198c530c06316c2a88c1d0a92049462b905f063606bc61f404d80660c1a00bc0e7047200cc2a0903b07d601341b2811700c6) (ReplayFast.packedGroup 6 0x191c2a583c90c0637cc69a8e0f08ee0c22210c4210a963ebc7db864705a6170c322865d083e11dc7068309861206bc861826c8cbb37c44068dee8c8b373438f8dd68843152c7d78fb71b6a369c2a582d30841164e0d082d30a9636bc04a8deb1c02164c6e887271c060fc47c3820a8b2706bc08f90c904a22ab408d83850296164a169c2d30ba70df438445c39a5234cc20f8d248843107c6d541a18842068429d801d0341111e2c3819c834306846ef41ff837a417a0d0c095034237fc70083bf0cb6411c6f541a1812a10846d785911bd638042278dd1077e152422381a5037a2d840d08e0307e2027c8ec81db03e6303c5568127033906862a486470b3207fc0d0918f0e0e0ae430d84e90d0517060a8836f1fe9168e0a9857688e337fc2b68e0286c738146e88e0306c637aa210c4710b8209042d18dcb0b8637842b68de50b2a054c7b98c0908420f546ed442188423ed22e1cde30b4615246e581af1f3a3df46f245c1803a11c22d1cda9012a0a2c6d94471812a11c46ef85911bd637fc82383bf1c0116460478e008a1f45946e844f587e23dda238c0950a92377c6d784711f6e374223fc251070911c6700844f835e111e1df90e508e110f60d790c8883f0fc40f4809e87cb17ac1f881e90b810da65588e0d06f637521b1c1e907e23d8432e85c285230efc857422d89ea08b2145c3bf089d09161f891788483000c7db418984a21e8a04ac18904f6062437e80950aca42ac1318fb302920c1417940959b5a37e404a82411bf5025637e82451bea062413a8de9012a34ac23b827b0aca180c6fe8713181a084c3658707049e0aec0b7864b0a6509d613d8565000612f4365877d1f72062c1928291054205bc1274241831209ec12042458dfa06242a5809502da05a6323856504f60a2c28784d702d2107c39441718aca18dc28785a3029105b6323854b0aca430413a838102e211fc0b68245032e1a1a13ad0cb0cda10f42c842458aca09d405785d323a509060c4856106d218b46e741899bea1c1437e82450aa63ebc6fd82411b7e06241b181792296303413190a92282373c7cf81c50279090633b8244831337d438286fd048a154c7d78dfb1b7e09041b18263215208f40c482930532373c0f486f4848337d455582410e0a091437e920b1b9e36fc2a98faf228237ea120c2411bfa180c6fa43638e6a0912120cdbf02b237dc12286fd029619142a98faf01de082c22382410265091637e854f06c637d469586ed1bd211dc8768df50dfa0d8c2a78dbf1b5a09146fb8153068e0d1423584690c0637f47d78dfb22963034180844500de0f92376c5630ef109162ab86fd0a960d8c1c890051bea191c21c81210dda14a412281330e090d8e6d68d2b0e4637dc5558df506c61d746f443639bea1c1437e854f0ac636fc7da8fb71bf615b46e7432f8ac60cbc1b147239a5636fc6d68aab02a21bf4653871189961c26323854b0aae151c0c086ed064a0a4c92f816f8a1e05ba0d1c0d103451c163018dfc8dfb37d400e8ddc8cd70d343a0430986aa493c09b416f8c6e0c24335816f0e4514b60f9852c86ef0ddc55046c783da119a1c7c4bb0972400c1c6c38f0719126e38f8daa86ef36bc3018db706ee09ec1018d211b6a3274052849b00221b040a584bd1b55126e1b383731b56474c8d486c71b650a6616282f50532093a1bbcdaf0c0636dc6d28d210dfa0dcc1bb8dab1042158c7d78fb709351bf60ac8ff51939126e6da80571b4d0c061808018892f126c24b8018859f0b3c37e8f3f07e63caa37ec3ff07f23c62196c51106591bee3018ab48d6b180c76b46978c062bc2345c54f08d23e0a203c379080e01a22a1cad11612054c56044078a860d120fcc40703f10b8623282e1086514fe29f81f303da39c229fcc3303d2310a173d273019e1192081c53f05ce1862059c0b50166149c18f81028c831904285805a8c833fac2a2807285cf0b9c34146079e4e0abc6f546018c022f0c0d68e5a8c0306cc28e8b728a0b08f483c44d18b3601a47f58411101e1344033850522b615048678080871b0e3405f443b83a64a2428143218a9e10ea040c5f3010244ac1909118889f0e9c2278f64820b041431e45f78c063b922efc6031899160e3018ec089df1c2424284ef02ba3a0a29dc6031bcd0fa629483e888b70abc22d451d837a06bc5ca45158b2e40aa280c2af209113be0a88484892305642ba44838e0a2c943b38c1a890306440d981af16d911f61be85b685d301bc17444718e5e1d2a226c6810c35060e11e8482827f0a4c912823706161a5c09f81828887180c5d542db8a42125c05f40d183fa083406882db034101d6057813d00ea13da0fdc1fb057202ba206c46f0a750ec63018bcc873f000c7d4437b82a245021acc1ad21910d3e0a88f72860f0dbc1a7430385d64a2214fc3b923ed0a162cf8607080e08e20b4c4910901048e1e187ea8053000c1eb8f830932048c1d890290052487c1bc8411081a1f5405f4123800605a42a283af0a01036609180d90aae38ea06cc28501b20a7c1b381c70aae1b046a1429f80060d1c22a82850a8a03642ab8e470d6a350a142c5571cb108e60018f830932456c102c521092e07e620980be838f155c72341238aae007472c40d98246036471c8125811e396a091c0d90216396208bc04d00060d842178111017e))) (q (q (ReplayFast.packedGroup 6 0x202a3c4c1e71f5e453c5e581f5169d1846202850d8c2203b41af854f1f5e143477181f51ac9184607683090c221e160018fae8f03166c930477d95be2c344068b0a86130c2409786fb8e0615743824309803a03b418486fa8eef3ebc7a5430986be1ddc18480031b223ebc0fa8f4a8eef31cc18b8b2a8df703b400e835f188a3b64184c15301761bec2ae83088ed7054c18447679a2a345c4068ce08ecb0bd401a85f28ea7158c40747438ac61c0a39ec4110a4e1b92308cebf187e02ec75d435f86be1c0a268cad91d7e1bf461f435f8ac61842088c59b1fd612ec208921b09a204441af45c782a2171c2208a608e5f2b8462386fd1dc514360a980bb1736143408d47298906046a086c3d7021a08e232fc3b924291846381865f0c22155c397855d0b361ca2397c5570aba3b2c5da83171e551ca63c18f2a8c23197c1758728871b0e3486f42eb8b360b1417a843b0c220bac917862f049d1ca632f847b0aae3df482f8ec68e0b0b1417a8f9f046a088c18e843a8cbf1c142cd872f0cbe081400e855d1de9197e38287290e5e155c2ae865e8e5f1c14394859b0e5e08142ab873d1d6a15b4778473d803a1c12397c59b019e155c00e8c4f01763bc2394c59b003a1c9c18d85571de11c9e10280ce8cbf197c79540cf8a82413c1eb915b019e0ed2102c541209e3e0c8ad82b504091c1638185630e09196620886588e473c0c0478f488df71bec76e47058e063c8c2ab8f2106361ea476247038b36000c2a346fd82a2452a37dc20118ed1bd690a8663882a078a32fcc6504023b2a1b1c65f06c602e404a44e782ce139a32fc3630c8b059c00485630de90d8e04a8167055a00246d7865f0cc60d2c6ff85b30a8a1e0c1b1449b8ac600220b3c2ad001202540b386770df61bf4322855d1c1234cc0a9831b08ee375c859872d1566305409a905f06ae076c0d683eb09351bf62ae8db48df7157470146778ac615746f846718e0e093a2c8c3b921bd059e04a8009055a059c05c8daf0b22198e2b28dc08b2337fc2b6831b1ba1059e15680090cc619c42c8856302cd19c62b18dec8cc7158c6d5465f8012158c6f546519b82158470143df87be371c2b38df08c8b15942ae8dc68c6b0ee41b390de8b2315942b18dbc87bf15842af8dbc855b155c00440b987e20ea4228835680130ab41cf80b9055a0f7c00480f584f6164400181491f7203d40cd85ca8b2309ec365814702e20a840c543df81720024156839f02cb09ec2f3400982ca0024156c591055a02e41ef80950cbe09ec3018df308ee1cb41ab8c1707e2478470845e78c8e05c22c8c16504ea02e224dcf7516cd0ab604a8165093602e41ef859104f6080c13a85e70c6a11dc0a481db04da0ab22f3c27b0bcd18d63188d308bcf18b46f745919a4a080c13a86448937059405c80951a42126c273cdb70c0636ba24dc2031b6a36bc24d8275821609d226fc26d1c010f2626f867082cb05941e4853b09ce0f240b280b9012a16a42c88dda8b5316742c9c0031f75139e1e484e71b9516461018d270e3e3792273c0b904f60f246d4862d1bc510863238f5a879300740b2cddf07be02e46d781651bfe02541cf83830482380c6078e051c0217ac1e443df817237446d786311c01059604a83df0b2237ac13d839f02ca380c3718aac87bf374413d8165155a0f7c6f5836f213e38021efc27b097a474c0a581db023a42ec0ca43c9877e0fe42d486510b790dde1f986e8817302e41bb8dc90c0610821bbc0b909ce0f7c04a80b909ce10846d283771b8a43546e383c90a9e1de484e8aa289cf108405c8dbb012a0a2c6e24421817237021efc0091b710dde05c8dc3012a37041bb8dbb0a963ebc6e382d3079336f438f8d2286ef00746e043098d1a165409b813504ce076c7d088130bcd06862a785470c6a1a3c33181970c3102e61bb81a10172108418480950a9e0f7c33b876b02a60f247d486031be6383c708925b22ee452c5b483670cba305a1e4c3c90c061ea470743e58c0638421efc54f1f6e43541ef83e509ce164c0a9856d24b637348a58b5922ee301c336c3670cb9139e706856d1ba90f966d58db31b4e0f946da43df9b620f7c7034377834202e41b4c54f0ef102e62108309034202540c280b906ee19b41b484e70df51bd63018df289cf153c1b486031be60dcc7079177213a38447d48dd886d3153c7db90d506d2164c2b684e68cdb2abc33686778c06382a336c54f1f6e43546e9837b1c1102e61bb80b90cda153c19783670df6054c301865f1fea32c2336c0b90a9e3edc86a8369009a005c05a866d154a15b4559466d82a642746928ca1003e375a287c5eb0f9902e604a8aaf02a2143c16b8e0b095e2abc2a78d2f017232aa287ce070a9e3edc86a83df9ba62034704437786ee36c205cc0a50f9602e41ef87030c3d108618481a11b5e108428745938f52375a273cdcd09ce45da287c0950a9e37fc6f581531c02164c3368e031f52143a336cdeb02a6496c8bb914b16c20d9c607865d80de170e80184970601164e2a78aad06e645dc7018fa90b2510860d083091b5e153c3bc8dff030a1c5455684211c063ea47008593a13a3742210cd2d0a9e1de45568ca9014a37fc2d98e010bd6496c5b09133016a1f348d385f907b60d12184c0950342164c21082d30ed60c2439386031be6384438f8d348613) (ReplayFast.packedGroup 6 0x4bc15386fb04090a9e0d683171efa101460a91971821081606c801d1b9506ee10280d90b360b8c0df81bb054e079c2cd914f080a00145b141bb837e03640dd42398df62d620ddc12f0376166c09786fb000a08e2194c6fb1a490b8e10280d90b3604bc5ae8c0b0df637340d68201218e37b433b90be854f30542b68005182108e66eb80bb1ba5081606c812f003a30246ed8b5b0df606fc6e58de5035a431a0ddc705180d014e0f3805282af0ffc1a941558b363ebc7d0858109260b8c1da83d9065104e67d78e4a81b306ec00c859b0806036471c8139040a1c0a09cc01901b206ec5b9817f1c5632f43008f7d0f1a3972088d21501aa198a06cc403022206ec00c859b0272072c29b80d904721b8209cc47b03760444201835f0032166c06c81390a4e1e146618d4702aa1edc563415596f2330c6a38e67019a1b040d9802b06ce018c2e141398b360064088840308f6036432781e922823d847be813902aa055c15282ab054e099c12782510ade1a4420b865f12462d0c5bb907120ae17ac3a383fb0d11197e23380911a8a11542e3c6c106ce400a2b7c4811c79149e37a8e3e88f705fc23d448587723d9a23dc59b0032044420183d51c4a34e415a84770d820d5c1b383eb20060dc41db435f80320d7a201c01d022200642cd84030d9a3962201c01902220d7e2cd856901b104460dd8403003204bc2cd835f08f6072c293856f037e486c20881110e7a38fc3b284850b234504712456f83961a2c71a447b86b6006423d86f51c9511ee00c817f1c4e11ec7be435f8032166c2b483e706bd100e00c801d06b639121f3c559101d06ee00c859b03760f9c076856f184616442018c1c8b2300641a583330d7915be1f381bb0032166c2b785911c72033c1ea45918032166c1ea80cf1a7611dc38985c68adf03b41f38019003a3964001922b09073ebc72e43e7837600641f38e451cb600a40478e388807033c05143e78032166c001801d04b2033c2b18e34837706ec00c83e7183a006409786fb1836166c02f8c2909063df21f3c1bb01da0f9c20180190b2215bc32f878516f1197e2c8856f03ce006423380031f5e399a2e3c7851c7d15be1ff856f06a5164600c859b01b1100e09786fb0032389400c8e2d080638c42cd805e880707cc1ff8fd91c5d06ee00c812f003a2dcc37d8e2b003206ec61140d981b20f521f3c12f0df61d0c00c8c1f1c4e11ec85b435f9c6a036485f41bb83ce119c72d40198032100c0d48019080606ec1af80ed0b360f9c0868eb91e06054c08d81af1e090f9e07681cb0a4e14bc2cd830707ce171c36686e5082a3d244068f4a87cf2b7c76c85db2339072e2cd83e707660edc25d81ca87cf104c0fc81cb07cd100e20181bb06be03b42cd878318e636440fa865f0e05100e1af8019037603b400186790b361a7c2c8840318a51a7e001859b080635c22c8c59b0b2209c40f383eb229e456c78145918b363ae476c85910e4e1daa33cc0030b361b346398d9103ea096432fc55d1e95171e3668b088b2331140fa8edc837700640dd81a90032166c0f1835f0376164400e80ed0e060c6c2a08c551f5e07d478645918b3603b400e87831ae5038605d8d6880ff445c070807e85d735d43cc8bf48377006419081ba83c71c9c7c241bb80320d7c097859b037603b40f1801d05d611dc2c8835707d60edc36e84a109de114c09a811d023602240c780c68b2311dc2cd8ebb21662b6429cc73b0db90e3623b83570cf2453a175cd5d0dea35dc2b68d7283c703b41af801d19de054c0388faf0ebe04d20ddc35f025e166c07681bb05d61b0c0f18c55229e18ec184c55d07a9078e23b812f0b3607d41ab83eb0766078c31d914f1e190bae1758bdf19b2080467742eb88ee147c5f28ce1216e06bc68a41bb81da00745fa8d5d03ce453c6b941b78b36407a0bfc2eb0e05006600c801b858a0bd47cf81a503b614e200cc01b02fe006418486f5036e054c2b6874f023506de5e5880d179105fe00c8b3900320c2432f835f0f022e5c37a8b9b173217ac0a989270026046c08e81bb036e094c0bf43718976065a0bfc153229e15d42b981f106e21aaa00cc65f06120e3400c401b8f02197a00cc01b0f2206b42cd80d51efa006458686091e9d006e00d8ed902a6496c76d40239db6147482f401b80362b7c3048eda80373f0400c851d004500668028fc107220ee40178063003600640bf910c871b0d7c184865f0b220c5c3c0838d0dea171c89f438d8b2206b43c0831700e21a7c7b383b923320f9c25d838c8d3f1b243b345918b364984038869f0b22054c92d80231ace0d1c394c3670d8116466b28ee10d8206f41b385911ecd1a7e67081ff19c5197e184835f0d3e1ca45d18b9501da2f042b690470cbe2f12394c69f003a2e3c0768ba50ada000c7d78ba88d3f0c2434f87290f121e4475c47898f121e460d683171efa34347a5878d8cbe3d9a394c7291d7206b43c847298f1206b47be80030bba3444394878c8f233df48cb8f068f1f076c02e478da32e3d3a3c4ccdf1db61ca61e6851d1ecd1a7e184835f01da166c34f801d1ae60c5c6ae469fa0ae0fac1d983b70a1b12e425d869f0be50c2609786fb01da0c242868789165a054c3944789835a0c5c7be8c7d0c23000c364450d964a311c0a9925b18910c26076830906be143430887890402)) (q (ReplayFast.packedGroup 6 0x155c11c40e1835e3c6a04fcfaf1b35012e04f8019029e012c07041b79f5e3442025c64f036e012c4ab895318e62f8c0a9914d229e047408d827f05ee089c12a86048097000c00e87010bea06ec0a9914d0636453c08e811b04fe0bdc113804b0d8211dc82b83670d7e0fbc27d8455066a400c4a641bb9f5e31f20dbc00307e606ec02987db03be16940ed81ef063606da0f7cf9f1db103ee001803681c3006404f814f01c2000c07d8c5f18e63ed463b856d0636311207dc1ef03e2054c2588003023a046c8a78137034a09fc18d804b01f60c5c1d3818f07720324063809901961afc01f8089163503ee6208fb51895012e17b84b117e60ea40c780c9009603ea0f8c1ef03c3054c258811d0752046c8a781370bea0b440f881e10b7209fc2b985750d3a122435541ef800631847da8c7d0ac63edc63d880d188d038600c809f029e000c0dd80e103de054c18d8f731d8a3ed476e41ef9e423ed47a541df9b22054c18d8f731ac5038604f8019029e06ec327801d096217d4070821b1f120b341718153229e45347b981ef03be09a415886ef10c241c2171c0031f5e027c001812f1e563c342b186ed1f6e00cc211818507cd03860dd800305c6054c7b9831b01c23ed46af42e3800635fc7da8d9a83770adc05d83f903e640ec6c8414f85c606ec635831b029d06ee00181bb03ea02ec6c442e380060b8c62e8c6b1f6a054c63791410636310a171c00305c606ee7d78f3f063606ea17cc0031af63ed46c642e3800616cc05d835f05f23cd400e86ed1df5027e00c82e30652027c1fd80030bba31dc2ab8fb7083e31121fdc01d000617741fd84770d823d8c35f836718b2115480143fb8962000c2ee8f5f18010ca604f80030bba31bc2ab8fb718da2034621430780063ebc64c409f860e1f6c1f980530006177404f8edd1b2a3e7c0ed85a4860f000c2ee83070aae3edc19443078006027a171c0030bba0b8c00c830708060fec0a884710216156462c8fb7228230fa238c151000204bc5f08c4f0e222fda1fdc3fb0216314c53684b120a6075a1fdcc5f14de313c36b900485c70064183840300061774171800102a21bf41fd810b0ab23edc788879909a10fee000812f19fe3bd43888d8285d70d9c38442e380061774201812f07f6042c2ac8fb705d618ec81d82e307d60fe43cc81d716290fee00185dd07f60adc77a8afb08830e441054403803a100c20bcc5f011e31d2201c01d000617741fd808f0ab2364c7db8f4f00723b6a1fdcf251afa03de0f980f6860f0fec1838c5102163172183c3fb0806000437e80030bba0c1c0858efe88070fec00185dd0806042c5798d7b1e3a0e4407381f30f2e452a201cae71dda35bc77f81d701ce07cc8c143fb803a3c5c0478f3686530ca47a143e7825e1cbc6cd821f03ce039c424435f8dfa02ec58043298f323b52183caf30dfa465c78e42eb85d63572070c0e11ac90be678e80bb1e310b8e6ae80f71d7d0a9e2ce92608473191c7b64233835e3d3a102c46f045d072e2af8f8481830c3c7a7405383ce0ea402980c1032903562ca80d483773b541008f3e813f155c1ff81f3013d05fe2a786ec829f31ac63687a9188504468aa8ec281b304bc0a88542819f3ebc78e40659f5e330a00cc019019e03646d7405780ca0dcc0ac800e8033053c00c80cf0b36015c6ef817f1ba204440868b608223166c22081111c0505fe142817e80af0064067814f0b3606ec6e8823316c2072c29780571bd60814556902b233a176c6ff4057837e0f9c7f586591c0637fc02b8aac8467166c1198deb0882380c90a83b9232e411c6ff4233837e0f9c23841bb8032033c0dd414f8032033c0a74231a0563b620a7cc0f029e079c26f41bb8636000c2f08dfe836f3ebc76e414f8b363744076c7831bfe1fdc80f40cf837603640a780cf039600743458da8819f06ec2cd80ed019e3e12076c0d9029e06dc6d58da91a4203b435c8db0840b166c18341b781b2053c0dd802905c5053e0dd832101b206ec0a781b7003a166c69382050a72349a102caa70eba40ac6f041b78472053e11880d9029e30240f3826d1bc5053e11880d9040a166c0a781b7182a465c3668c10836f166c0f386cd04da000c0db8e06829f053c366902b1821053e85b83ff035e053a118c0d9040a0a9c118801d1b963794381831b0aaa3782118c0d907fe07cc00e8de31fb203b46f04205840a0a9c85b81af003a378a0a7c1e9216e014c7b980bb1ef206ac17c814f24ee08c4028420584660812153c01d181108ce00e8dcb0e060c6c2ac8de083770ca40dd80d9054e00746d4818d0466166c7be81111b690ca60dd80d902fe369a153c1bb01b22d5415380d9037630140f384671b650b8e00e8da8854f04bc06c81bb0df6369a0ddc1bb01b2166c0bf82a7000608cc17192611f5e2d8c2b68b6685c7166c18b8f7d1f5e498470442a7837605fc06c8b591baa166c93081ff1ba506ee0dd80d90b360a9c5ad875316ba166c07686cd16c50a9e06c82a7003a06b47be83171bca465c6f042a781b203b400e8dcb0636378211cc0d90b361d4c102c01d1bb506ee06c81bb025e08e458f859b1ee6054c8158b62837703642cd812f040a0a9c37d81ba854f06b420283171efa304406a8c14837708140dd80d90b3604bc603832920ae0ffc6eb823301aa417c6e9420581b2) (q (ReplayFast.packedGroup 6 0x26600d80991a82007469d815b03b60564059409982b2006c00c80c101321d74064800309960cba064c003183e04e415b8166813f006c04f8cbd14fe006c00e8cb700063274643834319723ebc07d815b198607a465a409f813e006c560801d1576000c00c8167151e0d0c55e832f07ee0de427d819721ed027e00d809f0182350400e8d3a81830564001801b018200743ae8e351f5e03ec2c88e3e8183136c71c409f82b2027c0ad81db0167006c7cf8d392282026c6a3409f813202940ac8569025e061400c81670962056c7fa800b03b60d9c031805900ba437c059871d0f9502660ac800300363fd43db8367065e3912025c06f1089006e04c801b0096193c064809f0182054c82f856d229a453c08e81ab034e099c134826b03b6094412782c109ee018c067872101b2049c0058913122e1bda005c0a50015036649789330ded033e00181b68183027c0648003003603040258bc1019e052c06c80a78d8a01bc352829505360c7c12780a70d5d033e8a08776813f00640b380c90036030418b809e8193026400d80c10096193c067812102a60c6c0098cdf1412417c08e82d104a604d48a682270191048676c81a91781033e00c81670132006c060864f013e417c18d914d037206d40098a0904d203261358604813f3cd46868f691e91026600d80c11b22324c0a98135229a0bdc08d8227023a094c12a864f133226743024083a2920bd2026c5b708360cc47da401b803600640b38099013e013400180c100960324067808306863ebc19a40cf89623d7c00e80031f5e0d0c67940c989623d7c00e800306863ebc78640998036027c026804b0032033c0b381530962048408e8251229a099c12782a5018e032404480990d7d0486258800303c23ebc0c78ce4819f0134060801902ce007400184b1019e048427d83a907720fac1a484550d7e11bc1478003037504867788fb51e19033e258801d000613ec1d483b907d6033c1a484550d7e11bc147877a819f3aec4068f0a813f033c02680c10636027c07d8d7e819f0134060804b0032033c04f816702a6010c25881fd03c2047409a8253031e046c8a6822705ee09bc0fb86df0dd5027e00e80031ae607c404f40cf809a030400c80cf024208341228166831f054c1d483eb0236453c0ed818f1f160182122c003096213ec1d483b907d6158c1a4858d06c908366af856d00060b320fecc8b0ada0c1a090c0cf003a35746b680e50ada35da072c0031f69033e00e8d731a5e12c400184fb07520ee41f5834908aa114c237828f1afd0136026831b024101360908153009600640fe804d019e08340b3808388ee054c8a7905f20ae04740ed818f07d6018407280c301060272106c20d0242054c00c81fd009a033c025816708ee42cc56e914f20ae1b041c681db07d60d9c5c9805d21be033403191ee841b00640908153009a033c23b90b3003a012c75b8ae7062e0e345d040cf800635848a0872a809b0064090815303fa0304097820d048a095c000818502a602940008003009a450484e80cf1f6a3d0a026c0031d863ed42b18ed51da6005c02685eb016a1f3212bc12102a609140a980030032453c82f811d03b609448a68267049e0b0412b8add15e645047da8b0484af000c02580190d5e095c18b85ba84af1bb47614245803a000c00c8eb71dda3ed48a08efe841b054c17c91411ac107f60018cdd2282184a090c0030182012c00c81211f6e3e7c0fe820d05ea0b140d487070876093c314844c8243000c7688faf04ae3cfa088c7a70b09030600191550181036e03190588183036c00c804b022204840b380c1232e07c476e8d111e9e06bc7b490c902362f143be814b21ad03060888121232e036c00180c11d720d7c78340c1a32e000c122835f018108be1c8858481b7036c085919702423b141178f2481b704848cb81110096036c7838eb9101a3c1206dc0db1e4a156432d8f4e81b70b8c2ac909b0cb60ee41e08edb178645047be8151034a036a171cec5045f203479141f187e244a431a83528243000c8aa822f022204840f883430032059a0f8c1f1232e000c1718d3306bf155c20f42e389f60ee486f85570343191c0d041f1803a349438081f0824308bc8cb804b05c611dc8cb905706aa0fac1b3923702421c5c294844b0be50cd600e871f1d7d0b8e00e8d5d1aee07a4171422f866a044400c8167000613ec1dc90df06920e2c22a81970d7e11bc347822e866b007419a835f0222000c025801902ce156413b83eb0c8e0fdc1a68365070202fc237867f0d7e11541ba435fa32e3bd44068ef2866b465c00e80031d6a191c1a6808709fe062456c42e3803a09b46ba41b19d6e023c7694111800600640889155232e3b3c79c880d1e6d044617181b1022204bc2ab86470e1206861b3838b22ae0682171c1b1232e07ba0d8c01d232e000c00c8eff0362455475b41b19efa06bc77e4111a32e000c025801905c606c40858af31e3a05448a081108363006402582e3003a465c77f8eed15ce15640a881b122823ada171c2e3021640147e083911bd20ee42348585060233dc5d6832980c6115a171c01d232e021c77641dda46e077407742cd9f5e360a158c4c722fd091676d82451db909fe1e0909a8473196c76d41f19aba03546b441ef8a921102025c0190096059a0efc0bb1db906ee7d78f2a829f) (ReplayFast.packedGroup 6 0x4046a38db51cba38fc0e783431ca9073e08081cf1c7d04060808e391a7636a43808e3705021e4c60e428182120a0421141018212107c0808363050a0f7c2058e4f184640ec0ed8f9f0b92034a142c10106c604241428e4f07e20ea42e4859d064d0a16080836302120d2c1c18701005a49842ce82ca839f04241d0800306960a140e785e10059107e6a08d21083e0406001810906960e842cf8fb90bc20402211c1090b3e0e841a5902b02010a062cf8280883f1c0469f440b87be415a203c56502ca03d20e7c209039d0c9e0018fb9203e0c9a201c0651ca10c9e72c80651c350c762cf831d064e088c8e643fb8a0e185426043df87e20ffc610410982120fec08483df0006100c00e84071c9e0fc48bc8e5a8807000c71c8da90e02100c71b44078032166c7dc8e1a880700642cd8fb91c290f7e08483df07f738fc1f7c01d1cb90f7e08483bd07be007472f8daf0ad6415470d83e783b61cca1efc1090c650ef6712801d1c550e3684c8e668657180c6a44109865604241c68e54872f0194731438d9cba351c1a18db4865704241958e291a721c7c715432b83e20caa1b8c3f11fdd0cae0848e4f065632ec69f80950a5630841b88b7107031ca432e43718d820d9c86f83b90fd6394a195c109157e34fc23b86c121660d9c07b8e5085c711a4235819703f212ec3d9410986960b8c08483098a9605a4930410982120b8e1d0834b005a152c2ab825906be0c2424c836706e20b8c72f86c11a910c261b882e31c4639a41958b7a85c70c240f482e28613180c18443718c2e39721afce330c0638aa195c1e908cd0426195856504f6000c3658147029209640b881db1cd6399471982a11cd23f640c583eb07fe119c0848c2a8657159413d814903b6180c7158309a0aa36ba016c02d1c86385c00c82f79c9a180c722402d805a0bdc7288e4f061238dc35c8d3e8613393c301809b1cad0bde2cb83088147165c02f402d814600b408082f685f3007471b42f79ca2180c0328e56820300b405180190202028c00c802d0c2e028c00c802d0662028c01682f906560bdc00c83358c06007472042f783d2006430182f71a9211dc734835707d6119c084cb7b07ae0a2483586a902110bde00c82f685f3028c01682f90c0600647208e330b3e1b3217cc01905f20cd400187f300e2167c14287bd0c060d7a0e7c523086646540e784f686bf36dc7348d49198a2dec2f58477019a0d5441e8367072e194a19ac0190c060bda17cc0190c060be2198c6031c990cbe3018c2a865707a400c815b0c062b22038c6031c6500b67278e45014639740168e391cb236bc00c8e5f0d9a167c2b58e2a805b397472c802d184614b472d402d9cba39641738ac100e21fcc016832987ae3e0c8ce84eb051100b672d85eb197a01c46d780191cbe2dcc066856b1c56167c3de88e706520d9c1a28347077211a4016806306010ca62cf83530ae220ac1f5863f076e49cc7ed833f02050c7e1b9815906a6003c18dc13507d60c1e031878e85f30b9c56442f7985614b473442e782b20dcc1a981350b721242051c0a31c310b8e3018e1a8147385c70d82e31c3634dc23b86031c46028c15a835520ae0d9c1f5900306e21eca171c01d1c290b4e3018eea8487065c85040878a923ea4043407d86fe11a4180844500fa0cac121910d20490b46004836307bd0b361b18e02855304f4281429b8abe0da214ac06500363962147c4e109ca0a22045c0cd01150a0e25a826f855e3e02135c1b3037a384a134c3bf2079095e619801b1841089e1f5905a841b04ac392812c841704ac2fe812c82630fe409840498e6e0f0c233804921fd07f61e0903c83f7155c15441f78ace18c20f0c003065d06ee17383448207150408141b9831a180208bc563022d06de193877e80b7000c02d41b58b3a0f520b6c16d05a504fe2ac8380827704ec09f41ab840e07ea0c7c003050504e60018f9c81bf139406f412187a2101a00dc119003504762a6869281ef152410540d98a821aea067c54b0871032625a91be818340f41dc90e6816f0abc26140b384ee059a04fc339077e396a04cc40b2199019600d80650032393c00e8e370006026455f809f0dda390a04fc0190036026455f81671a7e000c7d78e5503ea308465d801d1c6e1b041b390df20060ee4088846916e20ca418040998032006c69f800302b21d747218fb501f639548a08e2880cb006c0328099197a007465b8003193a321c1a180c119710266032801b013203246a040998166019400d80190132027c0b3801d0006006c0608c1d1f6a0adc71f409f82ce0074258809f01a60d0c60e409f8006307c8df81388133000c00d80190c9e308c4ea89d102ce026471c809f1c8a3ed407b8e5c8167019400d80b3016e032600e8d3b1a42000c06480c11a790326690870100063ebc6a340b78166007403280030036006405b81671f5e38fc38082771c6a0fac07d83f71c4a1b940f4856e816f02cc032801902ce000c00d8343016e030636b9028816f000c27d83b9069211ac8ce8b6f102e3922059c0650036193c4ea89d11a82026471c809f024a391204fc0b70a3e411c23c871b07790266001801b01321bb472240998006006c0f8848280cb000c00d809f01322f6453f875b00c9026604f801b003202645608a69003a2aec0b38a8f06860adc55e80e5158d))))) (q (q (q (ReplayFast.packedGroup 6 0x1fe03f85cd222d0e0e2b08fca86bb166402f435b8b3e40aa1a3cf250683208c791430d8c623cda183c3c1077e2dda024cb6d009238f217ccc5f003a313a17bc00519850bbe1a08c5e85d30dbc8f842bb800a392a14bc2130221037685380dd01be19ca109c46b09e1011600182bb008905a61f887368283158486a410d811e3d42022c383008901ce79c8f0704d23d3a022c045086a0a5c03980458cd2043402280030282084c75c8ec50aca09ec7dc814702963b6c0b486cf1db1084e02281410426159413d81492116076c0d790551c01043613a810c847f001472e410d8cd20432109c04505d2397a086c12f008a043408382131dbe3b1476e80411d9d084e022810d025e041c001823f0aca05c613d8387029104360228213021a3b6c76e856504f6051c0b885e7029618fc3988ed8821b0bbc022821302820ba4001902303720f5c08642ef808a084c0a082431c010ba61218f5085c312d481e80c78772031a11fcf271e760dc47a940458706011421a823f052f16842c9424d800a38fa11fc04500e710d42b3841100e601e2104c0051cd501161c180448317357c3b18d80826715940044045808a000c13d8fb923c21682022c003031608242cf85890866148c27b91cd049a092c11f80af23aa04cc02282e10c35062e10982f70316180c00e8ec10503090c7894247835a03342f1802b860e00aa0c5c6030315031e1579023099a031a121c1af042f159436a418b8426085c1eb8003021b126408685450d9609ec0b881470542162c29982e90315085e10982f70486085c775424384260bdc00182171dd2159413d8fb902d205c40a38ee50c7e3dfa10bc56504f6422c0d781ad17a1084e10b856123c210542cb8061237a0c320f9caff00822c320adc3631c2105060808e4482670a8414b8140824b001430b410786c6194400440c1963242cc7ab405d80de15fa01ec1ad204500162d98133000a00f40928e1b00ba001c14a405d807a397c0838e4f1b5e01740648c2280bb00f40838e4f0b6604cc02e8e390ac6196c72d405d807a041c7278daf0ba20b5c72f81250b6604cc02e837f21be0ee481e405d9c3616cc56083a907d6030472c818502b2056c0ed85b900ba13b445b4107807a049470d80050b6604cc6d783df184607cc2b181070f363502092c0050b6604cc2d4803d000a0e0c6118e5f024a393c1fc905b1b5d04962d98133000a03be2cf8592807b16cc002803d01f604ca01ec5b3048603bc01e836281df0cd42d98133000a01a62b18846807b180c1a34005800a01a471c85b3024a04ca002c069000a0be401e8cb51c4a4264717403d842616cc09982ef000a01a417c8065003a38ec0f485b3000600741b18e3d09f63df42409141077206940a58647007a091c077421380d2001417c8213003a0d8c15b8c1c842701a400285b302660ef417c82131c2a0a047b28e1e8427158c13d82130d9605240ed8195054a19c2034c5b3026600141ad806906fe158c934874d0bda0d82034c0690b660bbc099835d1c36174c14a435d8b6604cc034835b05de00141f784030ba60d72201c00500d20d6c2d9813305de0fbc085840287df306470c82b706c50d760328363056e30921adc5b3026605fc2d981332266158c03480b50ba6005c1ae8185196a384c7168ab91a720d6c717435d8b6604cc03482ef226602d42e98563002e0fdc04c80bf06ba07a41f7846b05090fbe0328b7508ce39821aeccb31c3e2adc70e8d37014a17ac2a781972142074c5b5826b0f9d0d6e05281590a1d01a62d98275026500162d982ef0266166c00c835b000a0fbc60c8e131c36369410f828103da158c2798d370ed240ec073886307d606541cd835d20360a9425c8672800b16cc09982ef06b6166c0348005005200641f78c191c26087c0f68e1d16d6384c2d98e1f0bf2074c2f581b311790fbe2d9813305de166c2c9424385de04cc1ef836304860b2c3018e410bb239a2121c13305de0f7c1b183ef0c06158c1fb9133013202fc734881716f6153c12143ef85960f7e2cf875287b7180c1d5ccc51c82426473442ef85de397c7158daf07560bbc71581331cbe10646d743ab8ad6386a177c2ef026601c419a86031c4605fc564914102160564732438b8822019c014808085df04cc00e82750bfd01ce20891a90ace01cc13a827b042612f43fa80151eb6191c17741c78822019c014805a8267040417b83db1c2e04cc2ce800300ca071c2a34133820239141d58e4305ee0f6c70b8e271b5607a4001801d00ca38d472385571c9207bc2338b6f09f6450438486470772052c1c5858f0caa04ca1edc1010756390c72283db183e0adc6d543db85ee000c15dc27b042615947dc86cb0e0e093c15d875902dd0eae08082f70032385c1bac59b06e90bde08082f686eb000c7dc40678006019a1a3cc2b056e395a177d1a902c6485a123c24705dd0c9e2a790a106ea1a1c341428580060d1c89890a107ee14f2140ccb308be3852033c37f0ef2433c090854500cd073e25a80d282130f6c1d5410182120fbc080410982020424001801d1b5e073c72783f11eee0ea472c91550b91073e001834b0742167c2f08fb9005906ee2328fa324d6481c21241018212040471f8e5d0006351c6da81cf1852039c0dd87db1ca906ee66181bb07720f5c5bc80cd01860a943058f66839f) (ReplayFast.packedGroup 6 0x13c62f80bd18d2011c63b83f100da3ddc10b8c72809f050401c85a9188a07dc63a4039828202f40238039009e361c1488d9280db15940da404f8072050405e8047025e013c0368077020e02ce1f9905b05223d4203bc5611e760e7c76781711be901b609780bd0282011c01c804f00da041c1f385a480db3cec79c83ff026640ec7bb835303b63cd41b786b703e5013e1018039028202f4023812f00ee041c1f980e70b4a0ea425284ab052242bc02783c1077608ac0878f7706ae1ba4239806d01f21ab438c86990b7a293a03bcf390aca0ffc09984dd04823b3a01cc141017a00e403b8f171e4e35f4059839f1d8a02dc6f540b39e2e3c9c79280c91bd501de01c8141017a011c03b812f04f60e7c8e9808f03b60b447a890551db501de0cd827b0d96474c25e80b3044100e60a080391afa16a46b181f71b2500e610180bd02820584097807702ca0b440828567007101de09785a905a20bbc03b4165817a050402381611d8a159c11c41619e2e159c2d4830d1d9d03d63018c8081df180c63840c18c063c7a05ec611028202f40608c450aca09ec0018c0f0292096407a40c181de030462f40bd828202f40b580bd0282000c0b28d62817b05040b0817d017a07441128e0283a314ac30e417d8aca09ec0608edd1ba20ffc0e841618282011c1ba816102fa3c9479381ed20aa37aa0bec08f1e9e412c152827b097a05f412741618aca000c0b08ec502cb167c7dc41618006023c4738eda8283007402340978c063b32023c12f008e05040b28c531df2025c1cf82031ae23ae478480b7020d025e04b804702ca314c0a08ef91e0e15946b881611d72377c8df82410be105960a08047012e0594628820f040e3162107c701181105960a08047012e0594167839f04063c046b78eb708b604ca0b2c141008e025c09987db1dfe1e4c6b74141808e025c0a08c530aca05940ccc59707a905966b88f0701820ffc75c84dd1bbd050604b8047017a03042c18603050103062b2859f07a902f62b2859b07a9011e04b80c1008e02f207ac38718f1011e023814101ea1584023812f04f61b2c00185b102921b240ed8215020e145c0a2c0af032a0a942e54141988a090c63a40f5808e083a05ec0c1012e0d2c05e839f02820c2407a8a73188a31d484e8c7281eb0d2c184856101ea0e0c0b2814507e60664169909d0e72343a169cb0f161606bc1d486610325066613d862d1e91059656f8ed90e72337a0a2caff1e6e427479a40f59b26358c54c909d1b2102f6060809701ea02f40a241618a5604ca0a2c14518ee07c46344145825e06642b2810700723b747678157028a05841b3854b0e91051656f8edd028a3b6205ec0f5018202f41698a73188a31d484e816518e50b4e04b80c101ea02f4326819901ce089456f8edd07fe055c32b84f906ce202424c8b94844b14ac7a787631ea506666b1816b9b26208c6ca40f5880e167407a414586e645da07ad26101e9030604b80c1033205142b0827b0406000c0a481470d92076c10a816b0266172c15282250c0631341218c80844b1f6c0ca86b483330664107c56504f61b2c0a481470442052c182820e83330304023c04701e9030604b834b062603041c182030612066416985de8333080c1128199059f1f6c0994199833211dc16790b30c062c1a167cf4108b637da112c2030d6a0fcc30190571ad506666c58a97213a3622060c313012e03040cc8225042e0d0423b82cf14ee07c453842259896310c1f88277026506660608217033204cc3ed824307bd066609987db044a11dc6b040c1869603040cc8309017a0b4a1a0cbfd17fe427453242d38c0631fc53c909d1901066605e85de8183066410b80bd01820b4c6cf8d9b213a2a72169c60310463682060c4770e26180c0604199817a06643c982d28627025c1a5830901e90b3e1a5835721660b3a112c7130e5a0d541f78b0481eb15941cf824101e9041662f8f2505de137204bc097020a317c112860318cd08962b2824118c6090c620420784061dca082c097020a09d40c5cc5b0c06314a082c2750ace164c13d859d0c1a315a04bc207020a025c1cf827b0ac204bc36580030292051c3648fb9042a0b4428985d51eb60a8405785cb054a3e240c58d84840f041404b812f037e164c13d82750d96474c25e82150baa0b442f48f5b054202bc2e582a51f12081a10bc27b0d963f5c11083130841041610b8341044a0d1c2ad809706b63c5c177827b1afa041415682d70a2641a21adc341068e085c04b82ad0c063ccc15b8f1e86830d1c10b835b0682085c1a3809706b60fe21a3c217012e0d1c1fc83419e4a0d0476243f98c063b3479988231e610d1e2b280f4842f085c04b859303361682103c0a91ae1066e13d91d30d96164c103819b0ce1085e2b3859304f6167c3f040b382961f7a04bc20306ea0d1c04b8eed1dea3bbc1fc80b31dd9025e04b8f070b523ae44118f04812f025c13d821702ce474c0d781db1dfa106478840978006025c0b381b1056e3afa1a3c27508460d1c2b2816708660adc3188f2e88673c744118f1a8847153c21180971d89108e2a78565025e3edc7618ecb07f209dc1684039807218c47a74039904600e479b441f878640f220cc6f32095102e1f9873688070fcc1d484510e590fbe1b98f3e8707153c1c143df8ec2415c6c543d788d6)) (q (ReplayFast.packedGroup 6 0x9cc150824f054a02f42a3856303262b7c76c8edd05ce3b12024c3c323ed005609780150aa20124473815b84c615440ad8735025a15ec17d415b82ce015e13185510e6a05a4096404984c6047400a816700ae007400a81670aa2098c36980570092056c131801502ce154436981610ac609fa0b0ca5f178244045e14049802a059c02b82630aa21b4c024815b9e6e3cd416f8afe809300540b3855104c61b4c02b81610092144c2568bae80930124371815a82c300540b3855104c61b4c02b81eb02c205940da83a7095a0efc5e141b58d4212d41bb8b0e82cf098c2a8860f018204b40e281c3015d015e13180150aa21b4c09781b50bd2015c0e381cd025e098c00a81b50aa217143698167237e158c3b983a907d610bc1b085f3089202020e3cef91bbe3c145d1841f1e11015e1318015025e06d42f485510da60b5c0e381d103d607b477d8c5100ae3bb20f6c3a9074e1dcc1f98ef307862e7a0f5c2630aa20844936825f23e60afc0e082fb015e0a8439a41d183a23bec5738eed05ce3bfa0e8c16707520fc47798b9f1dee107c6ed41c787320f8c7818ae91df23bbc7828ba306e60f0c47441b58aa242a47f38169841a0a8417d4059862a018402c843f224d03265dc81f11789012657f8a5f161a05a45854015836a1cd40a5855104c604b4058870d05f618fc00a801d1db63b640478ec506da15da00ac70d03ba06d439a817502961544131812d009200540ea8505019106d61318551025e1cd40e8812c819344242e54065819201940e340159f06126435480152059012638681b500920074024870d1dbe3b6c1348dd083d341ac62240498e1a01240eec5831d7107363018f0082872c3c586856b1559049e7848ddf0bd209ba060c25b23d5012609781270182012439a8263215208f42a981e88183049c2a9812f03d61cd413190a9047a050c0f480c08287154c0ee86ed0e6a07740bc8263215206940f681cd028609e43cf8fb283db180c5db8df3102e3cc20f4c18305f507761318735025e42a42a981d185f60a840f4418385421c2c0f0412783a207740f586b5025e1cd4131855321520bec15081cd0306180c08e82791bb208347d987db060a049c62641eb83ba07440978ecf0e6a098c2a990a905f60a840e681831dbe37446b1811d04f208347d982a5060a049c2618c4483d3047410641dd83a21cd4131855321520bec0e6818304f20cda0e8c7350296098c09b826703423eca0e5c603177d06d635a8ece83570abc25a85011f02343a0d0d0a90a0a3f9a071c55304160b948f680e30691067e2cb912083373bdc82a8dda828305046ae419987a20b8a036c41100d905f61be80f682e3155c0d080f682df1a9c0ee416b87861cdc01883ed1f2a16bc34d9123090d059e5d48f150bae3c420b2cb611c0237ac205809482c32cac5398c5f05d231a20adcf25178a2c3425f8f4e829f070409482370339051e11e859b0a8e075414685050c4611320a2c2c30551015e5d0805715cd050600e8d62826707a423a40d181a2067a08bd13303d6102405f410f82a2003a083c3f70ac644cc04c80be820b08b41d3404980923b3207cd129215e312a06ac2670aba05641b9840d216501962888064819304841c540bd8a8a05ba05bc16702b501b60908116808b386c01cc04500710196209864080bf043c80740498c063b12013c0491846012461380390092306402f801904ae009c60e909917b1009e0248027183e040404d805e804f012401c8c1900be006412b8027183a2f6484c8c26804f017c0248005004e30a202fc32f009300e403680491c36391411f855f00ca012411f805f1c5601b472281bf1c9e397c05b8e391cb609a424d40b79c8a02dc11f405f809201b4722823f0abe00e470d805f1cbe01967ce80651035017e0248039017a386a024c06d0072012402f80c91c2a385c0028e21037e386465990991c3d03260028e210b2a072c70b405f80721dbc024c06d00920cc400c8e43057632e472485952132017c71a40498092032406a8019000a3954661838d04990356002810b072d0326092804981ca01240df82ca816f153c2e24049809217142a783da809303940df82cb037e139c2af84fb04ee0ee41f583db0092153c1a2849506920de41eb4049816e0eac2578049074d02de2a787790c0638cc5bd8ac9094639a2024c049060e3892003c2410abe0014003839680930c1c024406d807201b470d80b702020064727829501aa38e41488e5a816f04041a580b70742174406940bd8ff236ba05bce4f01671454016406d880601b4080834b0072465c016406d80da00e43b7406d880604041a5803900da00640598e2903ce00b4346814e816704041a5802d0aaa06d2036c101069600e401685490d920b2a027c0d5052900e6027803904ea01b403bc101057501b601c8203073e0d7c13d856500061b2c0a381490a8e076c10a85d50c6e0a840a2404f809e00e4611804f007208fc0278039073e38ac036804f0072080c13d8e451cbe0ff46d7406d8072013c71c804f007201b41d085650012040410180b280db04042b281991c9d013e01c804f003a0932027c2030669011e18281ab058d00e60a08039009e31e42b2804718ee0e7c6228171181d011e01c8141017a31a40278c79008e0fc482d8c0e808f00e40a08417008d013e10180390282) (q (ReplayFast.packedGroup 6 0x13c082801d00aa079c1f9826d00a6380207ac0f518e9013e00a8105003a013c16682e10399041600d8015003a06e4084811f0326408c08d8f7d04a609541558f5114a22f1c0a9814d02d5031e5e1860317a1013e00d801502ee0b847a88333009e210c1b3909e805f0054016802f003a396a017c02d005e005400e8e4e805f00bc01640958eda32f2017c3bf002a0ce4082828b06da3962016c02d005e025400a802700361e6478986031e09025600a80270036062a017c02f002a00b40138095018e006c3cc80ee824f3c843018f2c81df05e479140c783ce0054013801b0c221e640ca80c71c1e3d642958da0818f180c1578e00814f34743018d0e812b000c00a80270036025464081af0d923df464140958c06153c3648133002a009c8a791ad18e607bc539402f802a00b4013801b005e17a4053877303ce066c00d860301a63c02017c015005a009c00d802f030e06d404a8c5d0ff23c7a04ac0150382009a017c015004e006c0178095018e079c85b8195035e0abc7a2402f800643bc00a8027003600bc02a8603182e0d0c601405598f20b84607402f805e2f5c5f1834317a900be00a8027003603bc3018c81002a009c0d790c90236052c0a9802f00a903be63c8b2b007a303a063c0ef18d101565968a5d072248da016c02d00aa031c093801b00061b243018f15101a3c4a093c01b00063c246ef856b0d923c1a063c02d00aa006c05383d3003614ec3018f011af213ec3608f1307860d9c0d78bab2192210c57840a78bd23c2477c8ced024e377c81e80c71745015600180a7038e079402a860300363cc44068f3280ab006c02a80ad082a118c0e241e5838e029c00181e50d92180c00d81eb1b4620346d041eb8036000c360905706ce0fac24c81eb035a091c7be8d1e83d7006c5e9880d17a107960e380a70c22180c00d8e11101a383a0e3c0a70386006c0018015038e07460e581cd80363d4c4068f508397408c2b58232838f015405684150372071628d81910a16076c03041c39c0206bc070c0031efa1b2470140a78036029c0c381b503823c7c07090228383006c3018f31035e13ec864905f07722bf48028f2c836b0054322418780363c5c6f58f27007a0b845d740a7803600540538187038206d400a801b03821c041a1875483830d8c1f24187802a05dc0c381b58036180c6c78d0b0d82415c7a2836707d606bc80182472192417c23481cb160e08bc7a04187802a006c0bb80031fde0d0c27d860307d60ee464d824721be0d245a98da1042606bc8648a9e814f005405382cd030e06c600d8f390ad63cea0c3c01b0006061c1b881ab85c23d4a0c3c0031fde0dc41f58d11048e2f12053c01b014e05866fa8f3b204606bc79b40a78006013c0b08fef07d6029c10c8f7482ef157400441618036000c00a8fef07d604240b08bc7048e344a0b0d023035e0582084c01516c20c5c0c3404f8036013c08482e1161e10f47a84109803600540bb81b92191013e00a8ca91a5a061c3db8aac805b005403b802d002a38e43c285fe805b00b400a8077009e39143c28330809f00542738077009e1e143018e5706863522027c01500ee000c02780150bba0a52027c01509ce013c72780030ba2042414b8f710691068600d83d2833f0dec5744187855a37fa0bbca5f15fe2a1c58782831559013e00a8077009e00540bb41798c063cc20b0c55d001206e40c982af1ea1042600a807702c2153c7d78015025e32f46a08ac10f6e39643848109064e0d9c0cb83550d2a08120bbce5f1c9e06ac5b94161802a153c7d7812f0c062b246a4806b0d820bac732402d87420054097802d00ee152c0cf414f8b2e105436e4145882201bc1fb85f280cf40a4867806700f903462a880d0819f0df48739035019d04a61fb8115832e0a12082c27d067903560e081150251034630780bd0183167406081c502890306068812c817b05e4132402f878600ba035c15901aa04da018c1b307860e942d6810508cd00be0d990b70246119c0c981e5205e16b4018802f05b201ac15986f10d65005600a80bd0b36058416280c10006053c0b4cfb30e6a480c2004161802a02f4097812b04c615440578187028f0834131855124be09cc32586e7201213fc24786650c7104ae1318551064242a40a38fe6822711dc41e41078aa642a47f3820d064a447205ec015017a167416280c10aa23ecc7cf830b029e100439a40c1838a4a1205ec0bd002a02be13183850e9613a42ab81610d020e6c33382bd24be1a8c05781771fcd00ee01d84c5068902f605e87350296098c2a8812d018200540b08113036902f60e1812b02d2098c05e8ed115ba358476a81590eba1d6c7618c43026e099c7d981b1034203e6142846b020d02f60e181690256005413181610aa204bc39a812d041a08f4192925f04e60a8410e86e7201202f433f8665073618e42b184d70d461074247832d075a01841a283b901f213ec6e6412b802a05a476781c31dba04ac2a881870dda07c4762412b84c6154409541c38f0a00520b4c015038605a40c3c26302c2154414380c10e6a04b41468113030e40247d986490c4e0f2423641c3802a098c2a890a91fce08f40a58169050e030416181b5a2123eca0b4c2630aa204bc1068273066d05968a08f4e82c30b0413c824e825700547d7812f025a083409581a5064a) (ReplayFast.packedGroup 6 0x6c77b4099802a391c00d8f2c812f0054713801b1d990256108926d082a21bc05640799aae0c84001859b24c2348c03c818d03a62d1469b81af0b36355464486c9019a35642f5909d152203743f987fe80f30634095404f8c4a0ed2024d27308ca141c06c403d837a0122017c7831e1d008e011803d003600b40178097013201e42cb8515012a1b340274099814601e600d86b4805f008c01686111d9d008e01e802306ba00bc03c855d07420054004801b03421764077407980f216642ae83a1002a002400d860301321f6c13b828b01ea0fac20782111eea2c5a04cc59900361f6c13b8c5b07d6103c2f740798aba0e8400a80090962006c30180790bb212b406340799756205c789402f807a008c1ae855d07420054004802f1dde006c793903d077e3c8a035c1bd1ecd00be2ae802e80a32e8c7828f6919d9008e01e802d004601440358095003601e204ac01b03b901e6301830f1dd101ae028803d003600b46e88edf1db609a475c4051807a00b4028802d004600f400d806b200a0ee46e8903d1dbd01ae2a5801b1ba2358c66f8edf15be40f40a883b909960d12011c03d005a008c028801b00d5014600d855d002a0e84028406b803a0772028c0090c063b341a18d6a809f006c2fb4023805a00f4011804f00363b1476f8ed91ba212d481e905f01a60ee40d281e8809f013c7624023805a00f40118ed8809f3b640358ade807b00b401e839f002a180c3c28e32807b00b400a855d1c563914017c59907a900b601e801d005e00f400d802d012a0144027802f007a00b400a808f093601e417087f918d10146017803d003600b404a80510079013e01e801d005a00bc01e801b009e02560df808f1e9e38042b58f50809f00b4027802f007a0054047849b00f20b8479b407980363d42027c03d003a00b4017803d009e00b4017833300a206fc20881d7011e05940a9872280a300b4017801b002a01442b1849b078a09fc1578f3a80a300b4017801b1772158c84d83bf018d013e00e804f037e006c0288142809f005424d801b00a2013c57f405186b210f45e1404f961e07f452f403d805e00b401e804f012a014400d86031bce35e403c8c5b03ce453c13885191e1d01e62b18de700de051403c84a91e010256028801b0c062bc400d843d1e2501460bf810b0c06014404a81af003603d41008f5480a3000c028837f0222433a028c01b002a180c04a81af0132027c2b6914102a2014204fc6031eb1026600d855f0b6e106c1b3807900c6043c58b409580360054864811b02a60142027c03d005e00b404a804f02fe006c3018c5b080a2eaa04ac02d005e00f4027817f012a06b400d8603062e3df478785bf1e290256027817f0131013e027809506b2013c04cc01b0885025600d8696809f013c04a80150036180c21e816d1ea9025600a801b00a3180c0b68b12809f013c00d8359213a031a027c01b0c060c5c531403d805a00bc01e801b009e05fc7848f070ad6377a027c02d005e00f4027819f1e0d013e016802f00360054028804f0052042c070849a809f013c00d801506b205b402a404f809e2c240a5837d246d0146016802f003600540288029093606c42b681aa80a3054c0278359003615b4053404fa2822c3201ec04f0abe06fc00d8015093600f41b48f091df23c0c11381d6807b00f4442855f0129013e027805101322ba41a78c528133026400a843d02da3d2204cc10b1611014602780510036080421e80f4809f02640278ae91e0605443b8866a809f11f440e804e8133054c027c5b706ce106c2af807900c6003c387811a807b013c01e855f012a0a6c7818c53071214947b9409584020da4629404f807a013c04a815106b23dcc5954095802a2ba40b68b08809f013c028c20114e500f62db803d0b7e0dfc5d183171e0500f601e804f00360d645d1847d00a9013e1ac909d178500f60df801b002a297c587803d093500be0168015005e00640df8125002a06fc11f402f805a00bc027801d002a009c2b183f700a2093404c811480a3158c0284053802a0822028c015031a074c097800505ee09345bc8e6702da44cc1b481b31cc6061456380b51a8e056405287c4809f00bc00e802d005e0054027804d004d013e3018015004e16dc1b380951c820df41bf832b1cca19d4564402f802a08fc0168015004e16dc1b38e4f005e027c71c402f802a009c2db836706fa0dfc65e8e59158205647fa8d40805b00bc016804f003a014400d80030d92181c7b08f2480a300740c3404f802a391400a86031c9a00647218cb921323922017c02d009e00bc029801d002a006400186c900a204cc8d6814280a3005400c86c9026604d40c88195029606bc152925f0afe018c059805107fe3d3a059cc0f20aa31e2029c02d005e013c02980b302a20dbc86487a3026e06941288267049e450c42240b380060074059814f003a07440e140e19e9615ac7a640b3802a0064364814280a700b40278015005e0064001801d00a602cc0d68f7d0202408c07041019e9a14547a940b38006005400c8b61178e1b240e540a797a6180c5e2405587622f02027c015005e0e8409780b3020100be016801d009e00bc00d8160809f00b4017801b009e029c00d82ff00aa180c2278d1880ab113c686404f805a013c017405386da054c24e8577067609441b5404f8036)))) (q (q (ReplayFast.packedGroup 6 0xbb4001919d20d613ac0d285788197006c19e81dc813b0214016801b03ba007466f8dd1019603345ca91af007f00fc14481a521922b7a042c01b005a077400e8edf19be37440a080d5188a151407380c3019603345ca8085067a0cec1dc8367007e069408d905f029648dc76c4085810a3eac04e40c3818a1984061409d810a022404e849d08de3e6c76c40d5802a009c01680030a8e15740ee801d188a077c11840d19d0e353407d871f1cf9029e3808e870aba180c09c8e8880630d2c018800f0c063a242a882870143098c0a3403186960424007ce7d01a200c470a800f1a9900c670a803101aa029c3c34031814200c473640a19a9a167c743879320ae00ec1f58603076e0ecc2868e88801f028401d800f1cda180c0d48e88814311dc050871304ce3a1c30181551d1103560078e6c81a3015c73e86031d1200c473680a71d0e1c7c6a640319c2a003e742800193be278c0d780031992190c811819304aa094c74482ab023606447d7822901c23a1c83786db0e8a003c000815e801f47dc2f585ab09b219f2000cdbb001e015c0d7902300063a247d78e811d0e00043808e7c801f003c01d80310ea639f41ea909d0aae3a0a018c59b1d1206bc8118dba801f06bc00190c70d923a1a000c18d04ee0fac00781af00021764321819304da042c12882a503b610bc31d842d00c1000600080d1213a3a82000d09d035e000408c834b1d56208c01d8031170e046c04780f909dd034684e80031f5e180c75640cf8e9a04a2060c59f03760fec93984fd09c20fa205fc62f0cdd02ae7488b8119963da470b405f999e3d9c0d2855104c604b2026c0a50119010e3018b8c80230ebc7d38424801f3714008800f1ced0046751860301f63ac2007cea30c063ac425880cf1d46180c758856307ee0134757827707d60d9423780bf1d52010c6ab8ea313e209dc27d86bf07d610a41fa84d306c20d9c0078ad301821b945c4400fa12605740d681a7001e0044055805e817f3a8c1a685490c8e04fc05f86bf0cfe409a067c0b101ca3aba060c4b104ee13ec25683eb0772125474240bd8a5600ea058d1bf0075026e2cf85232376463c0db82b9096e088a041c7ab035e0f8202bce97006f007473f80371c32020c02b4037803a39fc66680371d1602c474c809b017a2e0a058c0371d16007473f8ccd01362e0c0608e9a806f007473f80b11d32153c0688603006e3a7a058c01d021639fa041c0d51706033c73f80831d2e03540588b828107020c74540d5813639fc067c01d1d2d02c605e8ccc8107008406740578162333404d8e991d2e2b3c5c180db1d1635446df826300ae0354041810681b72b3c3ae8d5081a3026c5c18e7101622b3c0d69092813703440588d511d2e2b3c3018e9f01361b041b380f706e63a62068ce8b1d2e153c0858d511b7e3a643018e9f1f6a158c07d8e9d1d361d3400b85eb025200ec019811d043e039c43340b18a9e02c43768e8a8163034470c80b11d2d03466668e9701a239c42e7854f1f523a7474b81ef1d363a646a880c108ee2e0c0d480e281a33a5c06d8e9b1aa21b0433680d081b733345c181ad078a0a9492f811b029636fc06d857e81c71c4c01d40d1807606bc41181931d3a000c6df8faf055e3a7a060c0c11c32354435c875d1cfe02c456740c1837a000c00e8dbf1aa239fc3608f991ecd02f605e86030f1640aa05ed02b0b6602f40c685a1015e38646a890570f260fac01d82471b7d02f630182c88163333405e854f04c61cd46df8d51215202c40ba81a51d32047c5c180cd0182049404d80d105863a742fd8e9b01c607547d985eb089a1bb431581131d15049674f8167204639c208fc2870b9d035601d90a9034a153c0608b830da639c481190c7023e3a7a060c03b04760c4404d80c11d3a431c73840c18b3a3e141628f9f0e6a04ec7d94083854e3a642a780210002020c06a80c104ca0a4c14c40839c320574041411f81363a72082c1051d2d047629f8e9c822b10dc31e410f8c063a52082c3bf1d4504067408e8d06da3a82070c2f10452407206cd0ab0aca09ec37c824f0006118409640b9811e007463a403b81b200ec6188c350c0630f405c8c3301c2036606c8c2e81c3166c8158100817302e461a8603187a157486a80e1185d02e605c8c34820330dc2a78faf064204047cf82f5058a0c7411a816903b104061908b23187200ec618854f1f5e30ec61a812b04d62fc4360829f21c500ee2a78c39007604047da817c8203040461a403b986a153c082802704c61cd48548603047a30f40c1844d01f6187c0f084cf223a0cfc01d4105986e153c0828c3d021e1bb4535410f8a9e00dc84e8c2c80af042c02b40b9817230ea084c0af04c60472082c603186903865ed8c3508be0382080c603187903867b28c3881b3007461a40d39d4a007474340ad800a3882053c55d0481011e8558263008e3ef4179827b1f65011e13190a9215609ec2b28fb302920b740234069814e2b5a033c0530a9e00a403380d301b2038418b80ad00d23baa070c029005a01a45ce40d9805a031c57140ad80a6034c056854f0052019c059812f002a0614090835900d217e477481d30bd606f445640d3815a014c2a7802900ce02cc7ab914100d23b92063c56311cd02ce0a98151162502b600a816c814f00b457140a38c0639ea04fc0151c6a) (ReplayFast.packedGroup 6 0x15c01586031ab63ac40198123008500ae009805700560132018c029004a008c00981e3008600c466b850119a500c60268029004a008c009803103c6000c23b90570c060fac36083b70ca6114c062842b01be146c284883f08b211741d1404d8002008c009810f002600046658029004a008c748804d094212c402b81e3076a2e041dc87ea809b004c0008e91000600a42a38ccb1a9e00940268b8101ba03340d9823b024600ec02b82b502560b8c0e983490ffa0e3c38e84bb01010136000801300063ebc7498ccb1a9e00a4012802303c6015c02d80b08053009400080230026000c0148d4f1996013402b84b10c063a547d78e931d2202c40918b8100b7003456684a90119013600980010052008c2cd810e8053008c00980290056015c2cd85b48057004c01180030e0233547d785b48053008c0098003005600a402b86031ab63ebc01fc7011ab100a6009802b004a00a401140319aae14046ad402b804a008c009803f006200ac1a180568057180c06684770b2e166c7598eb10a560d5c0d9846700760fac015403f804a000401180130066165c2cd86031d66022405e40338046009400980570fb6003401d80230026015c38080250c060e04009800300c62b52018c023002600c402b859b008500c601180130006180c3808b8d1f5e2e2a012c001004600740098e6d1b7639f40128031014e015a018c0310b363a145bf85011d1100960098023003a35340008e7d1b7639b466480030a8e157406987011d0a015c0188b7f0366415c8c68f66800300940098023003a00e4744800116fe33246dd8e6d000600ca01cc603004500ce27980331d0900960008013000600945ab8db90dda00e40df806d1b8a371c363803a804b00040118013004a352c5a28c891aae00a4019c12300ad00a603c86d0804b042c0008023002600946638e751cee2df406680290076039c10d88170966015c73d8121037e166c07f85f91cf2037429a4029802600940008b7d1cee008c00186ed102e019402b40258002008c0098003005215747d781bf08121de418882d700ae009420d906d0102144402d4025807600cc03d80e70436116c27d8775004a2e32014c10b0002004c001802919aa1bb45c58eaf1d562b5484e808b015a094408340298052008c009856300da1d3401f80568053042c0008013000600ec01490c70106009c1318106805340a403e90ce8003008c00980030002013402e802906fe433c1b48057022215746e280691d5d0176011801d00260004742404d8002008c00e80131d0a00a40268039802600e4691404d802600a402b80230962013400080131aad0006011801d002600046a68d230052091402b400180060174376800080d312c4058400180ba008c00e80131cda36ec0008e15050e1e1a02ec023003a004c02e8dbb1cda000470a800300d2015c279878680d3004c011801d1b7639b400182e11d120424050405d802600a402b8023007212c4026c04d001a078402e804680c73ebc034405d8052015c19f83dd050a045c0588ad4809b004c0148057004600e425881e1008e0cfc1ee8285022e02c466a404780060d242b1874d08d604a403f403f800609dc27d83eb077201c2006c003014a13ec1dc834506920d9c22a800d01e6013201cc34b00260b4464f8aa30d0a0782011c013004600b401c814b1d464594022800306a2370401c814b22ca011400190231d4e3ebc752803f1d1a011c0578ea0808f1b648fb90d3079e3a0201fc08f1d02042c0f0848d1d4100e601c8e8d007e3a840858ea3011e3a0201fc00300723a3439a80451b823a8c047909d00021bb456840398e6a011401c81af1d4500e66e08735008a000c0c99023054a3a9c92f8faf1d4a00e456890931d42155c815818102e605c41b38e81020a0ce201ccdc10afe018c66790c70076017482c8b84805b00b401c4023802639cc01c8047004500b613180d880473ae466f80131ce600e40bd8ed91ac6098c39a900d0296136c56f4013800600b4009803f003602146e88d6319be3b7c0488ecf207a0ee41a2836700463b740208ec5021640a456f85e51fe9008e0018013005a02146e880911d9e00fc00d8edf207a0ee41a4846b022e008a048c0030d9200b40428013007e006c0018edd01221264014808906ce3b140ab8c4481233b6c28e90c920be2b7c0f78ed88113000c24c8f830d160ca40b1846b073a07e4932832303f502160168089007e006c00980030c0637645ce8d6b010a3b5c3648ee90c1206f4571905f03de3b92044c03f0036004c01680030c0637646b580851dae126401483670d82025a042c003068609dc27d809707d60ee42b190cd00e310bc358403f805a005400180051c5638c47d78070802700b400a83bd005a006c0ee801d1ba2337c0098b95019a19ec76d401380261154042801b005a077400e81410006022401f836722fe42d4151814b0ee2187a044c455005a337c00a812f15be054405287a304a202243a586210c3e061417682a30f6100fe042802d0036077400e923b005a035401f408d884e1b947ba80fd036e0872009c01b005a077400e8edf1412337c6e88141002602740658b9501220cf419d80c304aa094c04683c70796122c07480eb01261bfc0a6813681970214016801b03ba007406583b9007e0bb406a8adf06321e8c23f8ed881ab)) (q (ReplayFast.packedGroup 6 0x1c752801f005a3a940228001000603ec2b1831105ae3a8c0478e8102161de47508017030a1c54831401f805a002c02b80071d1a0fc40f883a5020a3a02005c00f000e0004011823f003e00840058f171e7207d4634802b15fe155c01883930722191c3a0825d04c2092403a813d00b218da018c0071a06003c07b8ef91e6e210c3ca8bb88057001c0058f1700420544015836706de03dc77c402b800e3fd4681400b8036003c0038031001600ac7a98b0d207a0ee46888151000617047fa90e31e0d00ae00580070036003c020802b006d002e0038031003633e4792851315ea46fc1d4815100160c6c62f4031801e0084003801b00623c9c81e83b9200a3bbc1df80ee8063008400d800f006200cc0208037800e3d42019c031000e3d3a018c00f0036001c0188f53207a0ee41df90051e0d00c6007801b000e00ae1f880032252416c1b883bf1e110086003800f00423c5c79c8f3503ea31a40a980070002417c18f8135034a2bfc0ed8f37033a012c92d8bb88043006c00380211e4e3d4c7a684f503e23c22010c00f000e000482d83eb00420bbc7908783229e45342a281db04ce04540304021801e40f41dc80070082073c6888f4b18ee1edc0a9905f161a06947a7807320d6496c064401f8046001c11f80210036003c00f802b006200cc1c481d710860fac028905b021900ce000802d0cd60974130824b027a05bc0ce4031800e0004007856307ee006c391815320be453c8a681a503b6099c0ce85870fc618fc030857307d60e9482d85a71ea100ae00185630002001c11f801b02161de40f083670056417c8a7914d0b4606940ed82670c7e111a015c0071a1a1d5c584401f8006158c003823f005a3cdc6818f39011e3be43a6810b0ef244cc2fc8f35030a02d438a801f15fd00862b18007001e006c000802101ce00ac37e813101762bfc0438f348057000c003800f0036344479c8f531e9e01cc81e8f690ef20ee40238bc48043000c003800f17c631a463c8c75017240f47b48c5307722cac3bc8046801f001c0168dc1002a003c0bb82cc801f001c0168dc1002a36bc000859f01d90036001873e800f00b400e8023000e0084006864f001e36ec01780b6801f00040068021000e0074016802b005e03ec007402f80020b147cf82f504821674190843b060602fc2e5402b800200340108007005a00dc015802f0e3e02ac15b81a9007500be0158007005a003400e8023000200dc06883431d2500ae00680fb00010036301800c8053188414e80258496068a006c007004600b401080ad003a00040018cd71d123724758800d00ae167c47381e300922e341dc806a801b001c011802d004202b47588cd71b92007474480031ed22e340068ad70dda0d0c74a40218c060004001802d0026056c47382630da6001c6e48b8d1d62205c01b40138e6a000401182411f3e0b147d981090275001e0118001002a180c0098077000e014a009c0290c060094009801b004200ac40b81bd1a163d9c82f90c907723d048028b06805700bc2a2801b0052180c009802300563d1c5df80311e8202ec6388033019e3c7a019c01b08ee1d7458390ed0cb900c6014801b0c06004c011810b01ee1ca478f402b805e1514010801b0c0600940098023000612c41a1827709f600ac1f583b906921154229846f06ca02646808bb703de003457e402b82a6000c27d90b120bd00860148603004a008400d802a8043008400d80290c06009400980230a8a3d1468e8f5917a21c0400680ef06d22c5a010c01b0052180c01280130046000c010802f0a8a3d147ac84b106e209dc8df80ef07d603d41b4874d085e0202017c025003600a4301802b80021e0c011902b00063d5c7a087010e7e049a014c6030026005401180010b3e0064104802924c21e0c7aa40298c06004c00a80190002167c0f18023041200a49308783179900a601286030026005400c80010b3e078c01180670412000c4738049077200a40de87830d823d9c1b380f71a3100a66808f3100d62eda012c0150046009430180b6804b008c00a8025002600042cf801903c6180c7078b6924c207fc7054025800a36d2011c39f0001004e00a801d0002000c7d4824d0036004c2a2859f0012008c3018f151e021c0404f80870cd6062457840238c06005400985450002167c004801d00063ea4126801b1e1e3c547898f0104ee1c041f5809f0ea20d82009c01d002a00040018fa9049a006c8158603005d000601680230026000c00080291b7239bc01280570e0239e47d780a2804b004c0148003004a39e47d780391cf500960148013004a000473780231a9611dc00187130d82180c01d83671cf60d140cc90028053009400080230026000c0148d231b7a00c45ab802b00ae1b246e28dc708ce06cc82b85b90b5a3e643604031802600a40128023006200ac02b403183c6166c3d6402b802600a401187ad0002004c0148dbd1a46008c0018faf0e3e371a014c02b009a004c014805700063ebc011803f004a0d0c0114029800600a40158547009a0094011801300f20ad482b83eb076e12ec0128023032e171a015c029004a008c009802b094212cc18883b519ae078c1dc8eb10fd62e32015c029004a004c018802b03c600e466b80cd171900ae018802300560334301804d0026356c0198b8c8063013401180130062) (q (ReplayFast.packedGroup 5 0x3425880030ac6008c002800b00360464003802d02161bb400b81850c061d546d08d9d0166418a006c023000a002c00d8119000e00b400080031a5a365c6ca800d1afa1cfc2b1859f1b0e0b5c6c984b5011e35c408586ed1b22005c0c2815320c50036002800700463654005801b1b2e34b400080030082361c2cf85e10f063642005c00100063ea4003802d0016354c00e8d4d24c2001c0168d591aaa355c0028007005a00346a78d531a4600040078d510fb600f43018bf1168a06a46ad400f800e00b46a9801d1a9a001408c8603005e356a006c00d0017001c0168d53000216743684005800a0054003802d0016004c3684005800e0004002839f1a8d002e003802d1aa600546a040078002001c005801f002a003c11f8095004d003e008801f001600042cf8007004a003c3c18f02801f000c000800b0b3e151c00f80250f06002c000859f03c6007c00a8019001e001c02a8f491a1a06f42428048804b000c00580218bc20002008c00b0002167c001873f00220ccc00f80010016167c00180250bc200843c18430804b0ee419980288023004400f800b0002167c003800300421e0c2f08b088043002c00f80010b3e103a008c00b0002167c001873f001600042cf801f002a0064010804f0a420ed427185310766141c0018621053a00940084029801600042cf83b5003e005400c804f0a6214bc1d98507000617840088395051e0c04904919480430ccc00f800b0002167c00380211a1e023c3c180311a190086199801f0016001c01680010006008401188e7006600a40188f2500563c8405d82f88067002c000859f001900c600f801500160064000859f093e00b4830802300520f6404d80350062125c23640318006186414e857b0afd00a6011801f002a002c00c80010b3e127c00182fd00520302010c0010016167c00f8783001e001c01680031f5217842a38f4b1e9207d4639802b00d62f0200fc0010016167c003802d0006007c0f18e811d46023c01083b906721784080402b87b20ee42cf809b0dba072438e81f9056213243d382a30205008600580010b3e0ecc00f83b50afa10fc28383eb005a001c0f18e811d46023c7468003002201bc3748ad0803f00b40038ea3000e00b45c2801f008a333c00781bd1ece0004005859f000e00b400183b9079a0ecc1da8e8105aa141c1a282db0691007e000800b0b3e003c003802d000613547518b8500be0ee41e680d71d01002e0078007005a0004005801500ae3a8c010818f003e2e12010c02d000e002c00a80231d4a00047518057001e000c01d8021170a03c418891be8043005400fc3c300bd002e011802d0016) (ReplayFast.packedGroup 2 0x90006008400680050016006c00380010c063672000c00500160004004859f0f0500260078009001a008c002800b0036001c30187551b1e1c046c240098002000c0638008801f008c0028119000e0d8c6994009800a002c00d82d7001a046400385630012129c006801d000a002c00d80070152)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35492 : (runProg 6 (evenMask 217) (s35492,get4 s35492 0) p35492).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [63] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [63] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 51] [63] 0 0 (by decide))
  have Z6213 := (m.poolC false [9, 53] [15] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6215 := (m.poolC false [9, 53] [63] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [63] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 53] [63] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6631 := (m.poolC false [40, 51] [63] 0 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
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
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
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
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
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
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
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
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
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
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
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
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  intro h2 h3 h5 h9 h50 h57 h73 h89 h118 h122 h123
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u74 := (R u89 (R u73 (R u65 Z440 65) 73) 89)
  have u75 := (R u89 (R u73 (R u65 Z446 65) 73) 89)
  have u77 := (R u89 (R u73 (R u65 Z449 65) 73) 89)
  have u105 := (R u89 (R u73 (R u65 Z452 65) 73) 89)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have u129 := (R (R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17) u33 33)
  have u193 := (R u129 Z3317 129)
  have u194 := (R u193 Z3318 193)
  have u195 := (R u129 Z3319 129)
  have u196 := (R u195 Z3320 195)
  have u197 := (R u129 Z3321 129)
  have u198 := (R u197 Z3322 197)
  have u199 := (R u129 Z3323 129)
  have u200 := (R u199 Z3324 199)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u138 := (R Z3412 u194 194)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s35492 := ⟨⟨⟨⟨⟨⟨Z141,Z5103,Z141,Z141⟩,⟨Z1180,Z6462,Z1180,Z1180⟩,⟨Z2002,(R Z7064 u75 75),Z2002,Z2002⟩,⟨(R Z2892 u118 118),(R (R (R Z7469 u77 77) u105 105) u118 118),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z405,Z5262,Z405,Z405⟩,⟨(R u32 Z1418 32),(R Z6754 u74 74),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R (R Z2237 u75 75) u105 105),(R Z7166 u118 118),(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,⟨(R u122 Z3191 122),(R Z7590 u105 105),(R u122 Z3191 122),(R u122 Z3191 122)⟩⟩,⟨⟨(R (R Z772 u75 75) u77 77),Z5951,(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,⟨(R u32 Z1582 32),Z6857,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2410 48),(R Z7264 u74 74),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3620,Z7747,Z3620,Z3620⟩⟩,⟨⟨Z1036,(R (R Z6214 u74 74) u118 118),Z1036,Z1036⟩,⟨Z1850,Z6962,Z1850,Z1850⟩,⟨Z2669,(R (R Z7365 u75 75) u118 118),Z2669,Z2669⟩,Z4800⟩⟩,⟨⟨⟨Z247,Z5144,Z247,Z247⟩,⟨Z1198,Z6570,Z1198,Z1198⟩,⟨Z2026,Z7087,Z2026,Z2026⟩,⟨(R u122 (R Z2997 u121 121) 122),Z7497,(R u122 (R Z2997 u121 121) 122),(R u122 (R Z2997 u121 121) 122)⟩⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5304,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1457 96),(R Z6779 u77 77),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2295,(R (R Z7190 u74 74) u77 77),Z2295,Z2295⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7612 u105 105),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z920,Z6045,Z920,Z920⟩,⟨(R u96 Z1645 96),Z6887,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2467 48),(R (R Z7293 u75 75) u77 77),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3764,(R Z7776 u105 105),Z3764,Z3764⟩⟩,⟨⟨(R (R Z1093 u69 69) u81 81),(R Z6272 u75 75),(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z1871,Z6993,Z1871,Z1871⟩,⟨(R Z2731 u118 118),(R (R Z7391 u75 75) u118 118),(R Z2731 u118 118),(R Z2731 u118 118)⟩,Z4871⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5183,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1242 96),Z6626,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2067 112),Z7109,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z3075 u58 58) u59 59),Z7530,(R (R Z3075 u58 58) u59 59),(R (R Z3075 u58 58) u59 59)⟩⟩,⟨⟨Z634,Z5479,Z634,Z634⟩,⟨(R u89 Z1505 89),(R Z6799 u105 105),(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R (R Z2344 u77 77) u105 105),(R (R Z7210 u74 74) u118 118),(R (R Z2344 u77 77) u105 105),(R (R Z2344 u77 77) u105 105)⟩,⟨Z3436,Z7651,Z3436,Z3436⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),(R Z6106 u75 75),(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1750,(R (R Z6912 u74 74) u118 118),Z1750,Z1750⟩,⟨(R u113 Z2506 113),(R (R Z7313 u75 75) u105 105),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3875,Z7807,Z3875,Z3875⟩⟩,⟨⟨Z1122,Z6350,Z1122,Z1122⟩,⟨Z1931,(R Z7016 u105 105),Z1931,Z1931⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R Z7416 u77 77) u105 105),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,Z4932⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5224,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u122 (R u89 Z1340 89) 122),Z6725,(R u122 (R u89 Z1340 89) 122),(R u122 (R u89 Z1340 89) 122)⟩,⟨Z2151,Z7139,Z2151,Z2151⟩,⟨(R u57 Z3124 57),(R Z7552 u118 118),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z5743,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u96 Z1549 96),Z6823,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2376 112),(R Z7232 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3542,(R Z7673 u118 118),Z3542,Z3542⟩⟩,⟨⟨Z1015,(R (R Z6170 u74 74) u75 75),Z1015,Z1015⟩,⟨(R (R Z1814 u67 67) u97 97),(R (R Z6939 u77 77) u105 105),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u113 Z2614 113),(R Z7335 u75 75),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4755⟩,⟨⟨Z1155,Z6410,Z1155,Z1155⟩,⟨Z1972,(R Z7044 u74 74),Z1972,Z1972⟩,⟨Z2834,(R Z7447 u77 77),Z2834,Z2834⟩,Z5062⟩⟩⟩,⟨⟨⟨⟨Z161,Z5110,Z161,Z161⟩,⟨Z1186,(R Z6467 u105 105),Z1186,Z1186⟩,⟨Z2009,(R Z7072 u77 77),Z2009,Z2009⟩,⟨(R u122 Z2984 122),(R Z7475 u77 77),(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z478,Z5266,Z478,Z478⟩,⟨(R u32 Z1426 32),(R Z6758 u74 74),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2259 48),(R (R Z7175 u74 74) u75 75),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3234 u59 59),Z7596,(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5978,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1602 96),(R Z6863 u105 105),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2430 112),(R Z7268 u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3715,(R Z7753 u105 105),Z3715,Z3715⟩⟩,⟨⟨Z1040,(R Z6238 u75 75),Z1040,Z1040⟩,⟨Z1854,(R Z6966 u118 118),Z1854,Z1854⟩,⟨Z2673,(R Z7371 u75 75),Z2673,Z2673⟩,Z4806⟩⟩,⟨⟨⟨Z267,Z5152,Z267,Z267⟩,⟨(R u32 Z1206 32),(R Z6583 u118 118),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2032 48),Z7091,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u123 Z3034 123),Z7504,(R u123 Z3034 123),(R u123 Z3034 123)⟩⟩,⟨⟨Z569,Z5309,Z569,Z569⟩,⟨Z1476,(R Z6784 u77 77),Z1476,Z1476⟩,⟨Z2308,(R (R (R Z7195 u74 74) u77 77) u105 105),Z2308,Z2308⟩,⟨Z3331,(R Z7618 u118 118),Z3331,Z3331⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z6062,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u96 Z1650 96),Z6892,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2474 112),(R (R Z7298 u75 75) u77 77),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3831,(R Z7782 u118 118),Z3831,Z3831⟩⟩,⟨⟨Z1099,(R Z6294 u77 77),Z1099,Z1099⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z6997,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),(R Z7401 u77 77),(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩,Z4896⟩⟩,⟨⟨⟨Z310,Z5194,Z310,Z310⟩,⟨(R u89 (R u73 Z1283 73) 89),(R Z6631 u105 105),(R u89 (R u73 Z1283 73) 89),(R u89 (R u73 Z1283 73) 89)⟩,⟨(R u112 Z2074 112),(R Z7113 u118 118),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u123 (R u122 Z3081 122) 123),(R Z7534 u118 118),(R u123 (R u122 Z3081 122) 123),(R u123 (R u122 Z3081 122) 123)⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5561,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1520 32),Z6805,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2348,(R Z7217 u74 74),Z2348,Z2348⟩,⟨Z3452,(R Z7655 u118 118),Z3452,Z3452⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z6122,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R (R Z1763 u66 66) u97 97),(R Z6923 u75 75),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u122 (R u113 Z2550 113) 122),(R Z7319 u75 75),(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩,⟨Z3881,(R (R Z7818 u105 105) u118 118),Z3881,Z3881⟩⟩,⟨⟨Z1129,Z6366,Z1129,Z1129⟩,⟨Z1941,(R Z7022 u118 118),Z1941,Z1941⟩,⟨Z2818,(R Z7422 u77 77),Z2818,Z2818⟩,Z4946⟩⟩,⟨⟨⟨Z377,Z5232,Z377,Z377⟩,⟨Z1368,Z6734,Z1368,Z1368⟩,⟨(R u122 Z2176 122),(R Z7145 u105 105),(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨Z3141,(R Z7560 u118 118),Z3141,Z3141⟩⟩,⟨⟨Z736,Z5756,Z736,Z736⟩,⟨(R u96 Z1559 96),(R Z6841 u105 105),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2386 112),(R Z7248 u74 74),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3572,(R Z7681 u118 118),Z3572,Z3572⟩⟩,⟨⟨Z1019,(R Z6179 u74 74),Z1019,Z1019⟩,⟨Z1819,(R Z6945 u77 77),Z1819,Z1819⟩,⟨Z2628,(R Z7339 u75 75),Z2628,Z2628⟩,Z4762⟩,⟨⟨Z1161,Z6418,Z1161,Z1161⟩,⟨(R Z1976 u118 118),(R Z7049 u74 74),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2840,(R Z7453 u77 77),Z2840,Z2840⟩,Z5066⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z5129,(R (R (R Z165 u2 2) u3 3) u132 132),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨Z1190,Z6478,Z1190,Z1190⟩,⟨Z2016,(R Z7076 u77 77),Z2016,Z2016⟩,⟨(R u122 Z2989 122),(R Z7485 u77 77),(R u122 Z2989 122),(R u122 Z2989 122)⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5280,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1440 96),(R Z6766 u75 75),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2273 112),(R (R Z7180 u74 74) u75 75),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u123 Z3250 123),(R Z7600 u118 118),(R u123 Z3250 123),(R u123 Z3250 123)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5999,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1606 96),Z6870,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2434 112),(R (R Z7274 u74 74) u105 105),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3733,(R Z7759 u118 118),Z3733,Z3733⟩⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R Z6247 u75 75),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1860,Z6973,Z1860,Z1860⟩,⟨Z2677,(R (R Z7377 u75 75) u105 105),Z2677,Z2677⟩,Z4821⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z5161,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨(R u32 Z1218 32),Z6599,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2041 48),Z7098,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u123 Z3044 123),Z7508,(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨Z591,Z5376,Z591,Z591⟩,⟨(R Z1488 u25 25),(R (R Z6788 u77 77) u118 118),(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨Z2313,(R (R Z7201 u74 74) u77 77),Z2313,Z2313⟩,⟨Z3339,(R Z7626 u118 118),Z3339,Z3339⟩⟩,⟨⟨Z941,(R Z6074 u105 105),Z941,Z941⟩,⟨(R u96 Z1658 96),Z6897,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2478 112),(R (R (R Z7302 u75 75) u77 77) u118 118),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3858,(R Z7790 u118 118),Z3858,Z3858⟩⟩,⟨⟨Z1104,(R Z6314 u77 77),Z1104,Z1104⟩,⟨(R (R Z1919 u69 69) u97 97),Z7003,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R (R (R Z2759 u50 50) u53 53) u182 182),(R Z7405 u77 77),(R (R (R Z2759 u50 50) u53 53) u182 182),(R (R (R Z2759 u50 50) u53 53) u182 182)⟩,Z4905⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z5208,(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨Z1307,(R Z6649 u105 105),Z1307,Z1307⟩,⟨(R u57 Z2095 57),Z7129,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3106 57),Z7540,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z678,Z5689,Z678,Z678⟩,⟨(R u32 Z1530 32),(R Z6811 u105 105),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2352 48),(R Z7221 u74 74),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3458,Z7661,Z3458,Z3458⟩⟩,⟨⟨Z992,Z6138,Z992,Z992⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R Z6927 u75 75) u118 118),(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,⟨(R u122 (R u113 Z2557 113) 122),(R Z7324 u75 75),(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩,⟨Z3886,(R (R Z7826 u105 105) u118 118),Z3886,Z3886⟩⟩,⟨⟨(R Z1143 u118 118),(R Z6373 u105 105),(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z1951,(R Z7030 u118 118),Z1951,Z1951⟩,⟨Z2823,(R (R Z7427 u77 77) u105 105),Z2823,Z2823⟩,Z5007⟩⟩,⟨⟨⟨Z382,Z5242,Z382,Z382⟩,⟨(R u89 Z1388 89),Z6740,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2193,Z7151,Z2193,Z2193⟩,⟨(R Z3154 u121 121),Z7570,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z740,Z5823,Z740,Z740⟩,⟨(R u32 Z1574 32),Z6847,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2390 112),(R (R Z7252 u74 74) u118 118),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3591,Z7735,Z3591,Z3591⟩⟩,⟨⟨Z1024,(R Z6194 u74 74),Z1024,Z1024⟩,⟨Z1826,Z6951,Z1826,Z1826⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R Z7355 u75 75) u105 105),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,Z4773⟩,⟨⟨Z1166,(R Z6431 u118 118),Z1166,Z1166⟩,⟨Z1989,(R Z7055 u75 75),Z1989,Z1989⟩,⟨Z2864,(R Z7457 u77 77),Z2864,Z2864⟩,Z5070⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5140,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1194,Z6546,Z1194,Z1194⟩,⟨Z2021,Z7082,Z2021,Z2021⟩,⟨(R u122 (R Z2993 u121 121) 122),Z7493,(R u122 (R Z2993 u121 121) 122),(R u122 (R Z2993 u121 121) 122)⟩⟩,⟨⟨Z531,Z5293,Z531,Z531⟩,⟨(R u96 Z1450 96),(R (R Z6772 u75 75) u105 105),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2280 112),(R (R Z7184 u74 74) u75 75),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7606,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z883,Z6026,Z883,Z883⟩,⟨(R u32 Z1629 32),Z6880,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2458 48),(R Z7282 u74 74),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3760,Z7770,Z3760,Z3760⟩⟩,⟨⟨Z1077,(R (R Z6265 u75 75) u105 105),Z1077,Z1077⟩,⟨Z1867,(R Z6977 u118 118),Z1867,Z1867⟩,⟨(R u113 Z2720 113),(R (R Z7383 u75 75) u118 118),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4857⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5174,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u96 Z1235 96),Z6606,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2058 112),(R Z7102 u118 118),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u123 (R Z3048 u121 121) 123),(R Z7524 u105 105),(R u123 (R Z3048 u121 121) 123),(R u123 (R Z3048 u121 121) 123)⟩⟩,⟨⟨(R Z616 u75 75),Z5422,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u89 Z1497 89),Z6794,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2329,(R Z7206 u74 74),Z2329,Z2329⟩,⟨Z3397,(R Z7645 u105 105),Z3397,Z3397⟩⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R Z6081 u118 118),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R Z6905 u74 74),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2482 112),(R Z7308 u75 75),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3862,(R Z7799 u105 105),Z3862,Z3862⟩⟩,⟨⟨Z1112,(R Z6326 u77 77),Z1112,Z1112⟩,⟨Z1924,(R Z7009 u105 105),Z1924,Z1924⟩,⟨Z2797,(R Z7411 u77 77),Z2797,Z2797⟩,Z4921⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5217,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R Z1333 u58 58),(R Z6686 u118 118),(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨Z2140,Z7133,Z2140,Z2140⟩,⟨(R u57 Z3112 57),(R Z7546 u105 105),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z695,Z5727,Z695,Z695⟩,⟨(R u32 Z1535 32),Z6819,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2362 48),(R Z7228 u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3467,(R Z7667 u105 105),Z3467,Z3467⟩⟩,⟨⟨Z999,Z6146,Z999,Z999⟩,⟨Z1796,(R Z6934 u77 77),Z1796,Z1796⟩,⟨(R u113 Z2604 113),(R Z7328 u75 75),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z4745,(R Z7845 u118 118),Z4745,Z4745⟩⟩,⟨⟨(R Z1147 u118 118),(R Z6381 u118 118),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1959,(R Z7039 u74 74),Z1959,Z1959⟩,⟨Z2830,(R Z7433 u77 77),Z2830,Z2830⟩,Z5058⟩⟩,⟨⟨⟨Z392,Z5258,Z392,Z392⟩,⟨(R u123 (R u89 Z1399 89) 123),Z6747,(R u123 (R u89 Z1399 89) 123),(R u123 (R u89 Z1399 89) 123)⟩,⟨Z2207,(R Z7157 u105 105),Z2207,Z2207⟩,⟨Z3166,Z7574,Z3166,Z3166⟩⟩,⟨⟨Z748,Z5883,Z748,Z748⟩,⟨(R u32 Z1578 32),(R Z6851 u118 118),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2405 48),(R (R Z7258 u74 74) u105 105),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3616,(R Z7741 u105 105),Z3616,Z3616⟩⟩,⟨⟨Z1029,(R Z6209 u74 74),Z1029,Z1029⟩,⟨Z1845,Z6955,Z1845,Z1845⟩,⟨Z2660,(R Z7361 u75 75),Z2660,Z2660⟩,Z4782⟩,⟨⟨Z1173,Z6454,Z1173,Z1173⟩,⟨Z1993,(R Z7060 u75 75),Z1993,Z1993⟩,⟨(R Z2887 u118 118),(R (R Z7463 u77 77) u118 118),(R Z2887 u118 118),(R Z2887 u118 118)⟩,Z5083⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z5104,Z158,Z158⟩,⟨Z1181,Z6463,Z1181,Z1181⟩,⟨Z2004,(R Z7067 u75 75),Z2004,Z2004⟩,⟨(R u57 (R u49 Z2910 49) 57),(R (R Z7470 u77 77) u105 105),(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨Z471,Z5263,Z471,Z471⟩,⟨(R u32 Z1419 32),(R Z6755 u74 74),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2249 48),Z7169,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3208 u118 118),Z7591,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R (R Z773 u75 75) u77 77),(R Z5962 u74 74),(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨(R u96 Z1599 96),(R Z6858 u118 118),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2411 48),(R (R Z7265 u74 74) u105 105),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3672,(R Z7748 u105 105),Z3672,Z3672⟩⟩,⟨⟨Z1037,(R (R Z6215 u74 74) u118 118),Z1037,Z1037⟩,⟨Z1851,Z6963,Z1851,Z1851⟩,⟨Z2670,(R Z7366 u75 75),Z2670,Z2670⟩,Z4802⟩⟩,⟨⟨⟨Z261,Z5145,Z261,Z261⟩,⟨Z1199,(R Z6574 u105 105),Z1199,Z1199⟩,⟨Z2027,(R Z7088 u105 105),Z2027,Z2027⟩,⟨(R u123 Z3030 123),Z7500,(R u123 Z3030 123),(R u123 Z3030 123)⟩⟩,⟨⟨Z565,Z5305,Z565,Z565⟩,⟨(R u96 Z1458 96),(R Z6780 u77 77),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2302,(R (R Z7192 u74 74) u77 77),Z2302,Z2302⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7613 u105 105) u118 118),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z922,Z6047,Z922,Z922⟩,⟨(R u96 Z1646 96),Z6888,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2471 48),(R (R Z7294 u75 75) u77 77),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3826,(R (R Z7777 u105 105) u118 118),Z3826,Z3826⟩⟩,⟨⟨(R (R Z1094 u69 69) u81 81),(R (R Z6274 u75 75) u118 118),(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z1873,(R Z6994 u105 105),Z1873,Z1873⟩,⟨Z2748,(R Z7394 u75 75),Z2748,Z2748⟩,Z4874⟩⟩,⟨⟨⟨Z300,Z5184,Z300,Z300⟩,⟨(R u96 Z1244 96),Z6627,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2070 112),Z7110,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z3077 u59 59),Z7531,(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z5480,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨Z1507,Z6800,Z1507,Z1507⟩,⟨(R Z2345 u77 77),(R Z7211 u74 74),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3437,Z7652,Z3437,Z3437⟩⟩,⟨⟨(R Z984 u81 81),(R Z6110 u77 77),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z6918 u75 75),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u113 Z2507 113),(R Z7314 u75 75),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3878,(R Z7808 u118 118),Z3878,Z3878⟩⟩,⟨⟨Z1124,Z6353,Z1124,Z1124⟩,⟨Z1934,(R (R Z7017 u105 105) u118 118),Z1934,Z1934⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),(R Z7417 u77 77),(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩,Z4933⟩⟩,⟨⟨⟨Z353,Z5228,Z353,Z353⟩,⟨(R u122 (R u89 Z1342 89) 122),Z6730,(R u122 (R u89 Z1342 89) 122),(R u122 (R u89 Z1342 89) 122)⟩,⟨Z2154,(R Z7140 u118 118),Z2154,Z2154⟩,⟨Z3133,Z7553,Z3133,Z3133⟩⟩,⟨⟨(R Z723 u74 74),Z5744,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1556 96),Z6828,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2377 112),(R (R Z7233 u74 74) u118 118),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3564,Z7674,Z3564,Z3564⟩⟩,⟨⟨Z1016,(R (R Z6174 u74 74) u77 77),Z1016,Z1016⟩,⟨(R (R Z1815 u67 67) u97 97),(R Z6940 u77 77),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u123 (R u113 Z2615 113) 123),(R (R Z7336 u75 75) u105 105),(R u123 (R u113 Z2615 113) 123),(R u123 (R u113 Z2615 113) 123)⟩,Z4756⟩,⟨⟨Z1158,Z6411,Z1158,Z1158⟩,⟨(R Z1973 u118 118),(R (R Z7046 u74 74) u105 105),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2835,(R (R Z7448 u77 77) u118 118),Z2835,Z2835⟩,Z5063⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u132 132),Z5116,(R (R (R Z162 u2 2) u3 3) u132 132),(R (R (R Z162 u2 2) u3 3) u132 132)⟩,⟨Z1187,Z6469,Z1187,Z1187⟩,⟨Z2010,(R Z7073 u77 77),Z2010,Z2010⟩,⟨(R u122 Z2985 122),(R Z7478 u77 77),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z5267,(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1430 32),(R (R Z6759 u74 74) u118 118),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2260 48),(R (R Z7176 u74 74) u75 75),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3235,Z7597,Z3235,Z3235⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5981,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1603 96),(R (R Z6864 u105 105) u118 118),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2431 112),(R Z7271 u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3716,(R Z7754 u118 118),Z3716,Z3716⟩⟩,⟨⟨Z1041,(R Z6242 u75 75),Z1041,Z1041⟩,⟨Z1856,Z6967,Z1856,Z1856⟩,⟨Z2674,(R (R Z7372 u75 75) u118 118),Z2674,Z2674⟩,Z4808⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z5153,(R (R (R Z268 u2 2) u5 5) u134 134),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨(R u32 Z1209 32),Z6586,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2035 48),Z7094,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u123 Z3035 123),(R Z7505 u105 105),(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨Z574,Z5312,Z574,Z574⟩,⟨Z1480,(R Z6785 u77 77),Z1480,Z1480⟩,⟨Z2310,(R (R Z7196 u74 74) u77 77),Z2310,Z2310⟩,⟨Z3333,Z7619,Z3333,Z3333⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z6066,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u96 Z1652 96),(R Z6894 u105 105),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2475 112),(R (R Z7299 u75 75) u77 77),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3835,Z7783,Z3835,Z3835⟩⟩,⟨⟨Z1100,(R Z6298 u77 77),Z1100,Z1100⟩,⟨Z1899,Z7000,Z1899,Z1899⟩,⟨(R (R (R Z2756 u50 50) u53 53) u182 182),(R Z7402 u77 77),(R (R (R Z2756 u50 50) u53 53) u182 182),(R (R (R Z2756 u50 50) u53 53) u182 182)⟩,Z4897⟩⟩,⟨⟨⟨Z320,Z5197,Z320,Z320⟩,⟨(R u89 (R u73 Z1286 73) 89),(R (R Z6634 u105 105) u118 118),(R u89 (R u73 Z1286 73) 89),(R u89 (R u73 Z1286 73) 89)⟩,⟨(R u112 Z2076 112),Z7114,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u123 (R u122 Z3082 122) 123),Z7535,(R u123 (R u122 Z3082 122) 123),(R u123 (R u122 Z3082 122) 123)⟩⟩,⟨⟨Z671,Z5568,Z671,Z671⟩,⟨(R u32 Z1521 32),Z6808,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2349 48),(R Z7218 u74 74),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3454,Z7656,Z3454,Z3454⟩⟩,⟨⟨Z989,Z6130,Z989,Z989⟩,⟨Z1765,(R Z6924 u75 75),Z1765,Z1765⟩,⟨(R u113 Z2551 113),(R Z7320 u75 75),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3882,(R Z7819 u105 105),Z3882,Z3882⟩⟩,⟨⟨Z1133,Z6369,Z1133,Z1133⟩,⟨Z1942,Z7023,Z1942,Z1942⟩,⟨Z2820,(R Z7424 u77 77),Z2820,Z2820⟩,Z4947⟩⟩,⟨⟨⟨Z378,Z5233,Z378,Z378⟩,⟨Z1377,Z6735,Z1377,Z1377⟩,⟨(R u122 Z2179 122),Z7146,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨Z3146,Z7563,Z3146,Z3146⟩⟩,⟨⟨Z737,Z5770,Z737,Z737⟩,⟨(R u96 Z1560 96),Z6842,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2387 112),(R Z7249 u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3577,Z7684,Z3577,Z3577⟩⟩,⟨⟨Z1021,(R Z6182 u74 74),Z1021,Z1021⟩,⟨Z1820,Z6946,Z1820,Z1820⟩,⟨Z2645,(R Z7342 u75 75),Z2645,Z2645⟩,Z4763⟩,⟨⟨Z1162,(R Z6422 u105 105),Z1162,Z1162⟩,⟨Z1977,(R Z7052 u74 74),Z1977,Z1977⟩,⟨Z2841,(R (R Z7454 u77 77) u105 105),Z2841,Z2841⟩,Z5067⟩⟩⟩,⟨⟨⟨⟨(R (R Z166 u3 3) u132 132),Z5133,(R (R Z166 u3 3) u132 132),(R (R Z166 u3 3) u132 132)⟩,⟨Z1191,Z6534,Z1191,Z1191⟩,⟨Z2018,(R (R Z7077 u77 77) u118 118),Z2018,Z2018⟩,⟨(R u122 Z2990 122),Z7489,(R u122 Z2990 122),(R u122 Z2990 122)⟩⟩,⟨⟨Z518,Z5287,Z518,Z518⟩,⟨(R u96 Z1444 96),(R Z6769 u75 75),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2274 112),(R (R (R Z7181 u74 74) u75 75) u105 105),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3252,Z7601,Z3252,Z3252⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6001 u105 105),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1607 96),Z6873,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2435 112),(R (R Z7277 u74 74) u105 105),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3741,(R Z7762 u118 118),Z3741,Z3741⟩⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R Z6254 u75 75),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1864,Z6974,Z1864,Z1864⟩,⟨Z2678,(R (R (R Z7378 u75 75) u105 105) u118 118),Z2678,Z2678⟩,Z4827⟩⟩,⟨⟨⟨Z288,Z5163,Z288,Z288⟩,⟨(R u32 Z1221 32),(R Z6601 u105 105),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2045 48),Z7099,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u123 Z3045 123),Z7511,(R u123 Z3045 123),(R u123 Z3045 123)⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z5378,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨(R Z1489 u25 25),(R Z6789 u77 77),(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2314,(R Z7202 u74 74),Z2314,Z2314⟩,⟨Z3393,Z7629,Z3393,Z3393⟩⟩,⟨⟨(R (R (R Z957 u3 3) u17 17) u147 147),(R Z6075 u105 105),(R (R (R Z957 u3 3) u17 17) u147 147),(R (R (R Z957 u3 3) u17 17) u147 147)⟩,⟨Z1712,(R (R Z6901 u74 74) u75 75),Z1712,Z1712⟩,⟨(R u112 Z2479 112),(R (R Z7303 u75 75) u77 77),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3859,Z7793,Z3859,Z3859⟩⟩,⟨⟨Z1105,(R Z6318 u77 77),Z1105,Z1105⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z7004 u118 118),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2787,(R (R Z7406 u77 77) u118 118),Z2787,Z2787⟩,Z4910⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z5211,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨Z1321,(R Z6650 u105 105),Z1321,Z1321⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R Z7130 u105 105),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨Z3108,(R Z7541 u118 118),Z3108,Z3108⟩⟩,⟨⟨Z679,Z5693,Z679,Z679⟩,⟨(R u32 Z1531 32),(R Z6813 u118 118),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2359 48),(R (R Z7222 u74 74) u118 118),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3460,(R Z7662 u118 118),Z3460,Z3460⟩⟩,⟨⟨Z993,(R Z6141 u105 105),Z993,Z993⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R Z6931 u75 75),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u113 Z2558 113),(R (R Z7325 u75 75) u105 105),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z4733,(R Z7829 u105 105),Z4733,Z4733⟩⟩,⟨⟨(R Z1144 u118 118),(R Z6374 u105 105),(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨Z1954,Z7033,Z1954,Z1954⟩,⟨Z2827,(R Z7428 u77 77),Z2827,Z2827⟩,Z5015⟩⟩,⟨⟨⟨Z383,Z5243,Z383,Z383⟩,⟨(R u123 (R u89 Z1390 89) 123),(R Z6741 u105 105),(R u123 (R u89 Z1390 89) 123),(R u123 (R u89 Z1390 89) 123)⟩,⟨Z2198,(R Z7152 u105 105),Z2198,Z2198⟩,⟨(R Z3156 u121 121),(R Z7571 u105 105),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z741,Z5839,Z741,Z741⟩,⟨(R u32 Z1575 32),Z6848,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2402 48),(R Z7253 u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3595,(R Z7736 u118 118),Z3595,Z3595⟩⟩,⟨⟨Z1025,(R Z6198 u74 74),Z1025,Z1025⟩,⟨Z1828,(R Z6952 u105 105),Z1828,Z1828⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R Z7356 u75 75),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,Z4775⟩,⟨⟨Z1167,Z6434,Z1167,Z1167⟩,⟨Z1990,(R Z7056 u75 75),Z1990,Z1990⟩,⟨Z2865,(R Z7460 u77 77),Z2865,Z2865⟩,Z5071⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5141,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1195,(R Z6550 u118 118),Z1195,Z1195⟩,⟨Z2022,Z7083,Z2022,Z2022⟩,⟨(R u122 (R Z2994 u121 121) 122),(R Z7494 u105 105),(R u122 (R Z2994 u121 121) 122),(R u122 (R Z2994 u121 121) 122)⟩⟩,⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z5294,(R (R (R Z533 u3 3) u9 9) u139 139),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1451 96),(R (R Z6774 u75 75) u118 118),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2281 112),(R (R Z7187 u74 74) u75 75),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7607 u118 118),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z6030,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u32 Z1642 32),(R Z6884 u74 74),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2461 48),(R (R Z7283 u74 74) u118 118),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3761,(R Z7771 u118 118),Z3761,Z3761⟩⟩,⟨⟨Z1083,(R (R Z6266 u75 75) u105 105),Z1083,Z1083⟩,⟨Z1868,Z6978,Z1868,Z1868⟩,⟨(R u113 Z2724 113),(R Z7384 u75 75),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z4858⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5178,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u96 Z1236 96),(R Z6610 u118 118),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2061 112),Z7103,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u123 (R Z3049 u121 121) 123),Z7525,(R u123 (R Z3049 u121 121) 123),(R u123 (R Z3049 u121 121) 123)⟩⟩,⟨⟨Z621,Z5424,Z621,Z621⟩,⟨(R u89 Z1499 89),Z6796,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2335,(R Z7207 u74 74),Z2335,Z2335⟩,⟨Z3399,Z7646,Z3399,Z3399⟩⟩,⟨⟨Z967,(R Z6082 u118 118),Z967,Z967⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R Z6907 u74 74),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2483 112),(R Z7310 u75 75),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3863,(R Z7802 u105 105),Z3863,Z3863⟩⟩,⟨⟨Z1113,(R (R Z6330 u77 77) u118 118),Z1113,Z1113⟩,⟨Z1925,Z7010,Z1925,Z1925⟩,⟨Z2807,(R Z7413 u77 77),Z2807,Z2807⟩,Z4923⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5220,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u89 Z1335 89),Z6698,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2141,Z7136,Z2141,Z2141⟩,⟨Z3115,(R (R Z7547 u105 105) u118 118),Z3115,Z3115⟩⟩,⟨⟨Z697,Z5733,Z697,Z697⟩,⟨(R u96 Z1546 96),Z6820,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2363 48),(R Z7229 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3510,(R (R Z7668 u105 105) u118 118),Z3510,Z3510⟩⟩,⟨⟨Z1002,(R Z6150 u118 118),Z1002,Z1002⟩,⟨Z1797,(R Z6936 u77 77),Z1797,Z1797⟩,⟨(R u113 Z2605 113),(R Z7331 u75 75),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z4751⟩,⟨⟨Z1148,Z6401,Z1148,Z1148⟩,⟨Z1963,(R Z7040 u74 74),Z1963,Z1963⟩,⟨Z2831,(R Z7444 u77 77),Z2831,Z2831⟩,Z5059⟩⟩,⟨⟨⟨Z401,Z5259,Z401,Z401⟩,⟨(R u123 (R u89 Z1401 89) 123),(R (R Z6748 u74 74) u75 75),(R u123 (R u89 Z1401 89) 123),(R u123 (R u89 Z1401 89) 123)⟩,⟨(R Z2212 u59 59),(R Z7158 u118 118),(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z3167,Z7577,Z3167,Z3167⟩⟩,⟨⟨Z749,(R Z5887 u74 74),Z749,Z749⟩,⟨(R u32 Z1579 32),Z6852,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2407 48),(R Z7259 u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3617,Z7742,Z3617,Z3617⟩⟩,⟨⟨Z1031,(R Z6210 u74 74),Z1031,Z1031⟩,⟨Z1846,Z6958,Z1846,Z1846⟩,⟨Z2663,(R Z7362 u75 75),Z2663,Z2663⟩,Z4783⟩,⟨⟨Z1175,Z6457,Z1175,Z1175⟩,⟨Z1994,(R (R Z7061 u75 75) u105 105),Z1994,Z1994⟩,⟨(R Z2888 u118 118),(R Z7464 u77 77),(R Z2888 u118 118),(R Z2888 u118 118)⟩,Z5093⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z5106,Z159,Z159⟩,⟨Z1184,(R Z6465 u105 105),Z1184,Z1184⟩,⟨Z2006,(R Z7068 u77 77),Z2006,Z2006⟩,⟨(R (R (R u57 (R Z2916 u25 25) 57) u58 58) u59 59),(R (R Z7473 u77 77) u105 105),(R (R (R u57 (R Z2916 u25 25) 57) u58 58) u59 59),(R (R (R u57 (R Z2916 u25 25) 57) u58 58) u59 59)⟩⟩,⟨⟨Z472,Z5264,Z472,Z472⟩,⟨(R u32 Z1424 32),(R Z6756 u74 74),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2253 48),(R (R (R Z7173 u74 74) u75 75) u77 77),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3211,(R Z7592 u118 118),Z3211,Z3211⟩⟩,⟨⟨(R Z774 u77 77),(R Z5966 u75 75),(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u96 Z1600 96),Z6859,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2428 112),(R Z7266 u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3680,(R (R Z7749 u105 105) u118 118),Z3680,Z3680⟩⟩,⟨⟨Z1038,(R Z6218 u74 74),Z1038,Z1038⟩,⟨Z1852,(R Z6964 u105 105),Z1852,Z1852⟩,⟨Z2671,(R Z7369 u75 75),Z2671,Z2671⟩,Z4804⟩⟩,⟨⟨⟨Z262,Z5146,Z262,Z262⟩,⟨Z1200,Z6578,Z1200,Z1200⟩,⟨Z2028,Z7089,Z2028,Z2028⟩,⟨(R u123 Z3031 123),Z7502,(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨Z567,Z5306,Z567,Z567⟩,⟨Z1466,(R Z6781 u77 77),Z1466,Z1466⟩,⟨Z2304,(R (R Z7193 u74 74) u77 77),Z2304,Z2304⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7614 u105 105),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z927,Z6054,Z927,Z927⟩,⟨(R u96 Z1648 96),Z6889,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2472 112),(R (R Z7295 u75 75) u77 77),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3829,(R Z7778 u105 105),Z3829,Z3829⟩⟩,⟨⟨Z1095,(R Z6278 u75 75),Z1095,Z1095⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z6995,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2749,(R Z7398 u77 77),Z2749,Z2749⟩,Z4878⟩⟩,⟨⟨⟨Z308,Z5185,Z308,Z308⟩,⟨(R u96 Z1245 96),(R Z6629 u105 105),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2071 112),(R Z7111 u105 105),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3078 u58 58),(R Z7532 u105 105),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z5495,(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨(R u89 Z1510 89),(R Z6801 u118 118),(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R (R Z2346 u77 77) u105 105),(R Z7214 u74 74),(R (R Z2346 u77 77) u105 105),(R (R Z2346 u77 77) u105 105)⟩,⟨Z3439,(R Z7653 u105 105),Z3439,Z3439⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z6114,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R (R Z1761 u66 66) u97 97),(R Z6919 u75 75),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u113 Z2511 113),(R (R Z7315 u75 75) u118 118),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3879,(R Z7811 u118 118),Z3879,Z3879⟩⟩,⟨⟨Z1126,Z6362,Z1126,Z1126⟩,⟨Z1936,(R Z7018 u105 105),Z1936,Z1936⟩,⟨Z2815,(R (R Z7418 u77 77) u118 118),Z2815,Z2815⟩,Z4937⟩⟩,⟨⟨⟨Z354,Z5230,Z354,Z354⟩,⟨(R u122 Z1348 122),(R Z6732 u75 75),(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R Z2159 u58 58),Z7141,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3135,Z7556,Z3135,Z3135⟩⟩,⟨⟨Z724,Z5745,Z724,Z724⟩,⟨(R u96 Z1557 96),Z6839,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2378 112),(R Z7234 u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3566,Z7677,Z3566,Z3566⟩⟩,⟨⟨Z1017,(R Z6177 u74 74),Z1017,Z1017⟩,⟨(R (R Z1817 u67 67) u97 97),(R (R Z6941 u77 77) u118 118),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u123 (R u113 Z2616 113) 123),(R Z7337 u75 75),(R u123 (R u113 Z2616 113) 123),(R u123 (R u113 Z2616 113) 123)⟩,Z4757⟩,⟨⟨Z1159,Z6413,Z1159,Z1159⟩,⟨(R Z1974 u118 118),(R Z7047 u74 74),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2836,(R Z7449 u77 77),Z2836,Z2836⟩,Z5064⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),Z5122,(R (R (R Z163 u2 2) u3 3) u132 132),(R (R (R Z163 u2 2) u3 3) u132 132)⟩,⟨Z1188,Z6470,Z1188,Z1188⟩,⟨Z2014,(R Z7074 u77 77),Z2014,Z2014⟩,⟨(R u122 Z2987 122),(R (R Z7479 u77 77) u118 118),(R u122 Z2987 122),(R u122 Z2987 122)⟩⟩,⟨⟨(R (R (R Z481 u2 2) u9 9) u138 138),Z5272,(R (R (R Z481 u2 2) u9 9) u138 138),(R (R (R Z481 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1431 32),(R Z6763 u74 74),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2261 48),(R (R Z7178 u74 74) u75 75),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u123 Z3248 123),(R Z7598 u105 105),(R u123 Z3248 123),(R u123 Z3248 123)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5990,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1604 96),(R Z6865 u105 105),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2432 112),(R (R Z7272 u74 74) u105 105),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3719,Z7755,Z3719,Z3719⟩⟩,⟨⟨Z1042,(R Z6245 u75 75),Z1042,Z1042⟩,⟨Z1857,Z6970,Z1857,Z1857⟩,⟨Z2675,(R Z7373 u75 75),Z2675,Z2675⟩,Z4811⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z5159,(R (R (R Z269 u2 2) u5 5) u134 134),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨(R u32 Z1210 32),Z6597,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2038 48),Z7095,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u123 Z3042 123),Z7506,(R u123 Z3042 123),(R u123 Z3042 123)⟩⟩,⟨⟨Z588,Z5323,Z588,Z588⟩,⟨Z1482,(R (R Z6786 u77 77) u105 105),Z1482,Z1482⟩,⟨Z2311,(R (R (R Z7197 u74 74) u77 77) u118 118),Z2311,Z2311⟩,⟨Z3335,Z7622,Z3335,Z3335⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z6070,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u96 Z1653 96),Z6895,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2476 112),(R (R (R Z7300 u75 75) u77 77) u105 105),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3837,Z7786,Z3837,Z3837⟩⟩,⟨⟨Z1101,(R Z6302 u77 77),Z1101,Z1101⟩,⟨Z1905,Z7001,Z1905,Z1905⟩,⟨(R (R (R Z2757 u50 50) u53 53) u182 182),(R Z7403 u77 77),(R (R (R Z2757 u50 50) u53 53) u182 182),(R (R (R Z2757 u50 50) u53 53) u182 182)⟩,Z4903⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z5198,(R (R (R Z321 u3 3) u5 5) u135 135),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨(R u89 (R u73 Z1292 73) 89),(R Z6638 u105 105),(R u89 (R u73 Z1292 73) 89),(R u89 (R u73 Z1292 73) 89)⟩,⟨(R u57 Z2086 57),Z7117,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u122 Z3094 122),Z7538,(R u122 Z3094 122),(R u122 Z3094 122)⟩⟩,⟨⟨Z676,Z5603,Z676,Z676⟩,⟨(R u32 Z1522 32),Z6809,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2350 48),(R Z7219 u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3455,Z7659,Z3455,Z3455⟩⟩,⟨⟨Z990,Z6131,Z990,Z990⟩,⟨Z1770,(R (R Z6925 u75 75) u105 105),Z1770,Z1770⟩,⟨(R u113 Z2552 113),(R Z7322 u75 75),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3883,(R Z7822 u105 105),Z3883,Z3883⟩⟩,⟨⟨Z1138,Z6370,Z1138,Z1138⟩,⟨Z1943,Z7026,Z1943,Z1943⟩,⟨Z2821,(R Z7425 u77 77),Z2821,Z2821⟩,Z4948⟩⟩,⟨⟨⟨Z379,Z5234,Z379,Z379⟩,⟨(R (R Z1382 u25 25) u59 59),Z6738,(R (R Z1382 u25 25) u59 59),(R (R Z1382 u25 25) u59 59)⟩,⟨(R (R Z2184 u74 74) u105 105),(R Z7147 u118 118),(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,⟨Z3147,Z7568,Z3147,Z3147⟩⟩,⟨⟨Z738,Z5798,Z738,Z738⟩,⟨(R u96 Z1561 96),(R Z6843 u118 118),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2388 112),(R (R Z7250 u74 74) u105 105),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3578,Z7733,Z3578,Z3578⟩⟩,⟨⟨Z1022,(R Z6185 u74 74),Z1022,Z1022⟩,⟨Z1821,Z6949,Z1821,Z1821⟩,⟨Z2646,(R Z7353 u75 75),Z2646,Z2646⟩,Z4768⟩,⟨⟨Z1164,Z6426,Z1164,Z1164⟩,⟨Z1978,(R (R Z7053 u75 75) u77 77),Z1978,Z1978⟩,⟨Z2843,(R Z7455 u77 77),Z2843,Z2843⟩,Z5068⟩⟩⟩,⟨⟨⟨⟨Z186,Z5138,Z186,Z186⟩,⟨Z1192,Z6538,Z1192,Z1192⟩,⟨Z2019,(R Z7078 u77 77),Z2019,Z2019⟩,⟨(R u122 Z2991 122),Z7491,(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z519,Z5288,Z519,Z519⟩,⟨(R u96 Z1445 96),(R Z6770 u75 75),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2275 112),(R (R Z7182 u74 74) u75 75),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u123 Z3254 123),Z7604,(R u123 Z3254 123),(R u123 Z3254 123)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6002 u105 105),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1608 96),(R Z6874 u118 118),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2436 112),(R (R Z7278 u74 74) u118 118),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3758,Z7765,Z3758,Z3758⟩⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R Z6258 u75 75),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1865,(R Z6975 u105 105),Z1865,Z1865⟩,⟨(R u113 Z2718 113),(R (R Z7379 u75 75) u105 105),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z4850⟩⟩,⟨⟨⟨Z289,Z5167,Z289,Z289⟩,⟨(R u96 Z1229 96),(R Z6602 u105 105),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2048 48),(R Z7100 u105 105),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u123 (R Z3046 u121 121) 123),Z7522,(R u123 (R Z3046 u121 121) 123),(R u123 (R Z3046 u121 121) 123)⟩⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z5399,(R (R Z613 u74 74) u75 75),(R (R Z613 u74 74) u75 75)⟩,⟨Z1490,(R Z6792 u77 77),Z1490,Z1490⟩,⟨Z2315,(R Z7203 u74 74),Z2315,Z2315⟩,⟨Z3394,Z7643,Z3394,Z3394⟩⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R Z6076 u105 105),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨Z1723,(R Z6903 u74 74),Z1723,Z1723⟩,⟨(R u112 Z2480 112),(R (R Z7306 u75 75) u77 77),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3860,(R Z7797 u105 105),Z3860,Z3860⟩⟩,⟨⟨Z1107,(R (R Z6322 u77 77) u105 105),Z1107,Z1107⟩,⟨(R (R Z1922 u69 69) u97 97),Z7005,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2795,(R Z7407 u77 77),Z2795,Z2795⟩,Z4912⟩⟩,⟨⟨⟨Z336,Z5213,Z336,Z336⟩,⟨Z1324,Z6658,Z1324,Z1324⟩,⟨Z2136,Z7131,Z2136,Z2136⟩,⟨Z3109,Z7542,Z3109,Z3109⟩⟩,⟨⟨Z680,Z5720,Z680,Z680⟩,⟨(R u32 Z1532 32),Z6814,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2360 48),(R Z7223 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3462,Z7663,Z3462,Z3462⟩⟩,⟨⟨Z996,(R Z6142 u105 105),Z996,Z996⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R Z6932 u77 77),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u113 Z2602 113),(R Z7326 u75 75),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z4736,(R Z7836 u118 118),Z4736,Z4736⟩⟩,⟨⟨(R Z1145 u118 118),(R Z6375 u105 105),(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z1955,(R (R Z7037 u74 74) u75 75),Z1955,Z1955⟩,⟨Z2828,(R (R Z7429 u77 77) u118 118),Z2828,Z2828⟩,Z5038⟩⟩,⟨⟨⟨Z385,Z5247,Z385,Z385⟩,⟨(R u123 Z1395 123),(R Z6743 u118 118),(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨Z2202,(R (R Z7153 u105 105) u118 118),Z2202,Z2202⟩,⟨(R Z3157 u121 121),Z7572,(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z742,Z5843,Z742,Z742⟩,⟨(R u32 Z1576 32),(R Z6849 u105 105),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2403 48),(R Z7256 u74 74),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3614,Z7737,Z3614,Z3614⟩⟩,⟨⟨Z1027,(R Z6202 u74 74),Z1027,Z1027⟩,⟨Z1832,Z6953,Z1832,Z1832⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R Z7357 u75 75) u118 118),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,Z4779⟩,⟨⟨Z1168,Z6446,Z1168,Z1168⟩,⟨Z1991,(R Z7058 u75 75),Z1991,Z1991⟩,⟨Z2866,(R (R Z7461 u77 77) u105 105),Z2866,Z2866⟩,Z5072⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5142,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1196,Z6554,Z1196,Z1196⟩,⟨Z2024,Z7085,Z2024,Z2024⟩,⟨(R u122 (R Z2995 u121 121) 122),Z7495,(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z5298,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1452 96),(R Z6775 u75 75),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2286 112),(R (R Z7188 u74 74) u77 77),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7608,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R Z6038 u75 75),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1643 96),(R Z6885 u75 75),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2463 48),(R (R Z7286 u74 74) u118 118),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3762,Z7772,Z3762,Z3762⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),(R (R Z6267 u75 75) u105 105),(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z1869,Z6981,Z1869,Z1869⟩,⟨(R u113 Z2725 113),(R Z7387 u75 75),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z4862⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5179,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u96 Z1238 96),Z6614,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2064 112),Z7106,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u123 (R Z3051 u121 121) 123),(R Z7526 u118 118),(R u123 (R Z3051 u121 121) 123),(R u123 (R Z3051 u121 121) 123)⟩⟩,⟨⟨Z622,Z5427,Z622,Z622⟩,⟨Z1501,Z6797,Z1501,Z1501⟩,⟨(R Z2342 u105 105),(R (R Z7208 u74 74) u105 105),(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨Z3432,(R Z7647 u118 118),Z3432,Z3432⟩⟩,⟨⟨Z969,Z6098,Z969,Z969⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R Z6908 u74 74),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u112 Z2485 112),(R Z7311 u75 75),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3864,(R Z7803 u118 118),Z3864,Z3864⟩⟩,⟨⟨Z1114,(R Z6334 u77 77),Z1114,Z1114⟩,⟨Z1929,(R Z7011 u118 118),Z1929,Z1929⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),(R Z7414 u77 77),(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩,Z4926⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5221,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u122 (R u89 Z1337 89) 122),Z6713,(R u122 (R u89 Z1337 89) 122),(R u122 (R u89 Z1337 89) 122)⟩,⟨Z2143,Z7137,Z2143,Z2143⟩,⟨(R u57 Z3118 57),(R Z7548 u105 105),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z5734,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨(R u96 Z1547 96),Z6821,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2364 48),(R Z7230 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3512,(R Z7669 u105 105),Z3512,Z3512⟩⟩,⟨⟨Z1005,Z6154,Z1005,Z1005⟩,⟨(R Z1812 u97 97),(R Z6937 u77 77),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u123 (R u113 Z2612 113) 123),(R Z7333 u75 75),(R u123 (R u113 Z2612 113) 123),(R u123 (R u113 Z2612 113) 123)⟩,Z4753⟩,⟨⟨Z1151,Z6402,Z1151,Z1151⟩,⟨Z1968,(R Z7041 u74 74),Z1968,Z1968⟩,⟨Z2832,(R Z7445 u77 77),Z2832,Z2832⟩,Z5060⟩⟩,⟨⟨⟨Z403,Z5260,Z403,Z403⟩,⟨(R u123 Z1404 123),(R (R Z6749 u74 74) u77 77),(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨(R u123 Z2223 123),Z7159,(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨(R Z3181 u58 58),Z7588,(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨Z770,(R Z5895 u77 77),Z770,Z770⟩,⟨(R u32 Z1580 32),Z6855,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2408 48),(R (R Z7260 u74 74) u118 118),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3618,(R Z7743 u118 118),Z3618,Z3618⟩⟩,⟨⟨Z1034,(R Z6211 u74 74),Z1034,Z1034⟩,⟨Z1847,Z6959,Z1847,Z1847⟩,⟨Z2664,(R (R Z7363 u75 75) u105 105),Z2664,Z2664⟩,Z4793⟩,⟨⟨Z1177,Z6458,Z1177,Z1177⟩,⟨Z1995,(R Z7062 u75 75),Z1995,Z1995⟩,⟨(R Z2890 u118 118),(R Z7467 u77 77),(R Z2890 u118 118),(R Z2890 u118 118)⟩,Z5097⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,Z5107,Z160,Z160⟩,⟨Z1185,(R Z6466 u105 105),Z1185,Z1185⟩,⟨Z2007,(R Z7070 u77 77),Z2007,Z2007⟩,⟨(R u122 Z2983 122),(R (R Z7474 u77 77) u118 118),(R u122 Z2983 122),(R u122 Z2983 122)⟩⟩,⟨⟨Z475,Z5265,Z475,Z475⟩,⟨(R u32 Z1425 32),(R (R Z6757 u74 74) u105 105),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2255 48),(R (R Z7174 u74 74) u75 75),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3233 u59 59),Z7593,(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩,⟨⟨Z777,(R Z5970 u77 77),Z777,Z777⟩,⟨(R u96 Z1601 96),Z6862,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2429 112),(R (R Z7267 u74 74) u118 118),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3708,(R Z7750 u105 105),Z3708,Z3708⟩⟩,⟨⟨Z1039,(R (R Z6234 u75 75) u77 77),Z1039,Z1039⟩,⟨Z1853,Z6965,Z1853,Z1853⟩,⟨Z2672,(R (R Z7370 u75 75) u105 105),Z2672,Z2672⟩,Z4805⟩⟩,⟨⟨⟨Z263,Z5147,Z263,Z263⟩,⟨(R u32 Z1203 32),(R Z6582 u118 118),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2029,(R Z7090 u118 118),Z2029,Z2029⟩,⟨(R u123 Z3032 123),Z7503,(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨Z568,Z5308,Z568,Z568⟩,⟨Z1474,(R Z6783 u77 77),Z1474,Z1474⟩,⟨Z2305,(R (R Z7194 u74 74) u77 77),Z2305,Z2305⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7617 u105 105),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z6055,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1649 96),Z6891,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2473 112),(R (R Z7297 u75 75) u77 77),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3830,(R Z7781 u105 105),Z3830,Z3830⟩⟩,⟨⟨Z1096,(R Z6290 u75 75),Z1096,Z1096⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z6996 u118 118),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2750,(R Z7399 u77 77),Z2750,Z2750⟩,Z4894⟩⟩,⟨⟨⟨Z309,Z5186,Z309,Z309⟩,⟨(R u96 Z1247 96),(R Z6630 u105 105),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2073 112),Z7112,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u123 (R u122 Z3080 122) 123),Z7533,(R u123 (R u122 Z3080 122) 123),(R u123 (R u122 Z3080 122) 123)⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5537,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R Z1516 u77 77),Z6802,(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨(R (R Z2347 u77 77) u105 105),(R Z7215 u74 74),(R (R Z2347 u77 77) u105 105),(R (R Z2347 u77 77) u105 105)⟩,⟨Z3451,Z7654,Z3451,Z3451⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z6118,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z6922 u75 75),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R Z7316 u75 75),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨Z3880,Z7814,Z3880,Z3880⟩⟩,⟨⟨Z1127,Z6364,Z1127,Z1127⟩,⟨Z1937,(R Z7021 u105 105),Z1937,Z1937⟩,⟨Z2817,(R Z7419 u77 77),Z2817,Z2817⟩,Z4942⟩⟩,⟨⟨⟨Z372,Z5231,Z372,Z372⟩,⟨Z1360,(R Z6733 u77 77),Z1360,Z1360⟩,⟨(R Z2162 u58 58),Z7144,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3140,(R Z7557 u118 118),Z3140,Z3140⟩⟩,⟨⟨Z735,Z5746,Z735,Z735⟩,⟨(R u96 Z1558 96),Z6840,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2385 112),(R Z7237 u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3568,(R Z7678 u118 118),Z3568,Z3568⟩⟩,⟨⟨Z1018,(R Z6178 u74 74),Z1018,Z1018⟩,⟨Z1818,(R Z6942 u77 77),Z1818,Z1818⟩,⟨(R u113 Z2617 113),(R (R Z7338 u75 75) u118 118),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4760⟩,⟨⟨Z1160,Z6414,Z1160,Z1160⟩,⟨(R Z1975 u118 118),(R (R Z7048 u74 74) u118 118),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2839,(R Z7452 u77 77),Z2839,Z2839⟩,Z5065⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z5127,(R (R (R Z164 u2 2) u3 3) u132 132),(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨Z1189,(R Z6474 u118 118),Z1189,Z1189⟩,⟨Z2015,(R (R Z7075 u77 77) u105 105),Z2015,Z2015⟩,⟨(R u122 Z2988 122),(R (R Z7482 u77 77) u118 118),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5277,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u32 Z1432 32),(R Z6765 u75 75),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2269 112),(R (R Z7179 u74 74) u75 75),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u123 Z3249 123),Z7599,(R u123 Z3249 123),(R u123 Z3249 123)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5994,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1605 96),(R Z6868 u105 105),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2433 112),(R (R (R Z7273 u74 74) u105 105) u118 118),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3724,Z7758,Z3724,Z3724⟩⟩,⟨⟨Z1044,(R Z6246 u75 75),Z1044,Z1044⟩,⟨Z1859,Z6972,Z1859,Z1859⟩,⟨Z2676,(R Z7376 u75 75),Z2676,Z2676⟩,Z4817⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z5160,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R u32 Z1215 32),Z6598,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2039 48),Z7097,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u123 Z3043 123),(R Z7507 u118 118),(R u123 Z3043 123),(R u123 Z3043 123)⟩⟩,⟨⟨Z590,Z5368,Z590,Z590⟩,⟨Z1486,(R Z6787 u77 77),Z1486,Z1486⟩,⟨Z2312,(R (R Z7198 u74 74) u77 77),Z2312,Z2312⟩,⟨Z3337,(R Z7623 u118 118),Z3337,Z3337⟩⟩,⟨⟨Z936,(R Z6073 u105 105),Z936,Z936⟩,⟨(R u96 Z1655 96),(R Z6896 u118 118),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2477 112),(R (R Z7301 u75 75) u77 77),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3841,(R Z7787 u118 118),Z3841,Z3841⟩⟩,⟨⟨Z1102,(R Z6310 u77 77),Z1102,Z1102⟩,⟨Z1911,(R Z7002 u105 105),Z1911,Z1911⟩,⟨(R (R Z2758 u53 53) u182 182),(R (R Z7404 u77 77) u105 105),(R (R Z2758 u53 53) u182 182),(R (R Z2758 u53 53) u182 182)⟩,Z4904⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),Z5203,(R (R (R Z322 u3 3) u5 5) u135 135),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),(R Z6639 u105 105),(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R u57 Z2089 57),Z7128,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3105,(R Z7539 u105 105),Z3105,Z3105⟩⟩,⟨⟨Z677,Z5658,Z677,Z677⟩,⟨(R u32 Z1523 32),Z6810,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2351 48),(R (R Z7220 u74 74) u105 105),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3456,(R Z7660 u105 105),Z3456,Z3456⟩⟩,⟨⟨Z991,Z6134,Z991,Z991⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),(R Z6926 u75 75),(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u122 (R u113 Z2556 113) 122),(R Z7323 u75 75),(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩,⟨Z3885,(R (R Z7823 u105 105) u118 118),Z3885,Z3885⟩⟩,⟨⟨Z1142,Z6371,Z1142,Z1142⟩,⟨Z1948,(R Z7027 u118 118),Z1948,Z1948⟩,⟨Z2822,(R Z7426 u77 77),Z2822,Z2822⟩,Z4962⟩⟩,⟨⟨⟨Z380,Z5236,Z380,Z380⟩,⟨(R (R Z1383 u25 25) u59 59),Z6739,(R (R Z1383 u25 25) u59 59),(R (R Z1383 u25 25) u59 59)⟩,⟨Z2189,Z7148,Z2189,Z2189⟩,⟨(R Z3153 u121 121),Z7569,(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z739,Z5809,Z739,Z739⟩,⟨(R u32 Z1573 32),Z6844,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2389 112),(R Z7251 u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3589,(R Z7734 u105 105),Z3589,Z3589⟩⟩,⟨⟨Z1023,(R Z6186 u74 74),Z1023,Z1023⟩,⟨Z1822,Z6950,Z1822,Z1822⟩,⟨Z2647,(R Z7354 u75 75),Z2647,Z2647⟩,Z4769⟩,⟨⟨Z1165,(R Z6430 u118 118),Z1165,Z1165⟩,⟨Z1988,(R Z7054 u75 75),Z1988,Z1988⟩,⟨Z2844,(R (R Z7456 u77 77) u118 118),Z2844,Z2844⟩,Z5069⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5139,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1193,(R Z6542 u105 105),Z1193,Z1193⟩,⟨Z2020,(R Z7081 u77 77),Z2020,Z2020⟩,⟨(R u122 Z2992 122),Z7492,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨Z522,Z5290,Z522,Z522⟩,⟨(R u96 Z1446 96),(R Z6771 u75 75),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2279 112),(R (R (R Z7183 u74 74) u75 75) u118 118),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3261,(R Z7605 u105 105),Z3261,Z3261⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6003 u105 105),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1628 32),(R Z6877 u118 118),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2437 112),(R Z7279 u74 74),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3759,(R Z7769 u105 105),Z3759,Z3759⟩⟩,⟨⟨Z1070,(R Z6262 u75 75),Z1070,Z1070⟩,⟨Z1866,Z6976,Z1866,Z1866⟩,⟨(R u113 Z2719 113),(R (R Z7382 u75 75) u105 105),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4854⟩⟩,⟨⟨⟨Z293,Z5173,Z293,Z293⟩,⟨(R u96 Z1232 96),(R Z6603 u105 105),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2050 48),Z7101,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u123 (R Z3047 u121 121) 123),Z7523,(R u123 (R Z3047 u121 121) 123),(R u123 (R Z3047 u121 121) 123)⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z5408,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R Z1492 u25 25),Z6793,(R Z1492 u25 25),(R Z1492 u25 25)⟩,⟨Z2319,(R Z7205 u74 74),Z2319,Z2319⟩,⟨Z3395,Z7644,Z3395,Z3395⟩⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z6078,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R (R Z1734 u2 2) u33 33) u162 162),(R Z6904 u74 74),(R (R (R Z1734 u2 2) u33 33) u162 162),(R (R (R Z1734 u2 2) u33 33) u162 162)⟩,⟨(R u112 Z2481 112),(R Z7307 u75 75),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3861,(R (R Z7798 u105 105) u118 118),Z3861,Z3861⟩⟩,⟨⟨Z1108,(R (R Z6324 u77 77) u105 105),Z1108,Z1108⟩,⟨(R (R Z1923 u69 69) u97 97),Z7008,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2796,(R Z7410 u77 77),Z2796,Z2796⟩,Z4916⟩⟩,⟨⟨⟨Z346,Z5214,Z346,Z346⟩,⟨(R (R Z1330 u25 25) u58 58),Z6670,(R (R Z1330 u25 25) u58 58),(R (R Z1330 u25 25) u58 58)⟩,⟨Z2138,(R Z7132 u118 118),Z2138,Z2138⟩,⟨(R u57 Z3111 57),Z7545,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z694,Z5723,Z694,Z694⟩,⟨(R u32 Z1533 32),Z6817,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2361 48),(R Z7226 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3465,Z7666,Z3465,Z3465⟩⟩,⟨⟨Z998,(R Z6143 u105 105),Z998,Z998⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R Z6933 u77 77),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u123 (R u113 Z2603 113) 123),(R (R Z7327 u75 75) u118 118),(R u123 (R u113 Z2603 113) 123),(R u123 (R u113 Z2603 113) 123)⟩,⟨Z4740,Z7839,Z4740,Z4740⟩⟩,⟨⟨(R Z1146 u118 118),Z6378,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z1957,(R (R Z7038 u74 74) u77 77),Z1957,Z1957⟩,⟨Z2829,(R Z7430 u77 77),Z2829,Z2829⟩,Z5042⟩⟩,⟨⟨⟨Z391,Z5253,Z391,Z391⟩,⟨(R u89 Z1397 89),Z6744,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2204,(R Z7154 u105 105),Z2204,Z2204⟩,⟨Z3158,(R Z7573 u118 118),Z3158,Z3158⟩⟩,⟨⟨Z747,Z5848,Z747,Z747⟩,⟨(R u32 Z1577 32),Z6850,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2404 48),(R Z7257 u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3615,Z7740,Z3615,Z3615⟩⟩,⟨⟨Z1028,(R (R Z6206 u74 74) u105 105),Z1028,Z1028⟩,⟨Z1834,(R Z6954 u118 118),Z1834,Z1834⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R Z7358 u75 75),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,Z4780⟩,⟨⟨Z1172,Z6453,Z1172,Z1172⟩,⟨Z1992,(R Z7059 u75 75),Z1992,Z1992⟩,⟨Z2876,(R Z7462 u77 77),Z2876,Z2876⟩,Z5077⟩⟩⟩,⟨⟨⟨⟨(R Z193 u66 66),Z5143,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1197,Z6566,Z1197,Z1197⟩,⟨Z2025,Z7086,Z2025,Z2025⟩,⟨(R u122 (R Z2996 u121 121) 122),(R Z7496 u118 118),(R u122 (R Z2996 u121 121) 122),(R u122 (R Z2996 u121 121) 122)⟩⟩,⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z5303,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨(R u96 Z1456 96),(R Z6778 u75 75),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2287 112),(R (R Z7189 u74 74) u77 77),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7611,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R Z6042 u77 77),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u96 Z1644 96),(R Z6886 u77 77),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2466 48),(R Z7289 u74 74),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3763,Z7775,Z3763,Z3763⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),(R Z6270 u75 75),(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z1870,Z6992,Z1870,Z1870⟩,⟨(R u113 Z2726 113),(R (R Z7388 u75 75) u118 118),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z4868⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5182,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u96 Z1241 96),Z6625,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2065 112),Z7108,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3052,Z7527,Z3052,Z3052⟩⟩,⟨⟨Z628,Z5459,Z628,Z628⟩,⟨(R u89 Z1503 89),Z6798,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R (R Z2343 u77 77) u105 105),(R Z7209 u74 74),(R (R Z2343 u77 77) u105 105),(R (R Z2343 u77 77) u105 105)⟩,⟨Z3434,Z7648,Z3434,Z3434⟩⟩,⟨⟨Z980,(R Z6102 u74 74),Z980,Z980⟩,⟨Z1749,(R Z6911 u74 74),Z1749,Z1749⟩,⟨(R u112 Z2487 112),(R Z7312 u75 75),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3874,Z7804,Z3874,Z3874⟩⟩,⟨⟨Z1115,(R Z6346 u77 77),Z1115,Z1115⟩,⟨Z1930,Z7015,Z1930,Z1930⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),(R Z7415 u77 77),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩,Z4930⟩⟩,⟨⟨⟨(R Z350 u69 69),Z5222,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u89 Z1338 89),(R Z6724 u105 105),(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2145,(R Z7138 u105 105),Z2145,Z2145⟩,⟨Z3121,(R Z7551 u105 105),Z3121,Z3121⟩⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z5738,(R (R Z719 u74 74) u77 77),(R (R Z719 u74 74) u77 77)⟩,⟨(R u96 Z1548 96),(R Z6822 u105 105),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2375 112),(R (R Z7231 u74 74) u105 105),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3540,(R Z7672 u105 105),Z3540,Z3540⟩⟩,⟨⟨Z1014,Z6166,Z1014,Z1014⟩,⟨(R (R Z1813 u67 67) u97 97),(R Z6938 u77 77),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u113 Z2613 113),(R Z7334 u75 75),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z4754⟩,⟨⟨Z1154,Z6409,Z1154,Z1154⟩,⟨(R Z1971 u118 118),(R Z7043 u74 74),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2833,(R (R Z7446 u77 77) u105 105),Z2833,Z2833⟩,Z5061⟩⟩,⟨⟨⟨Z404,Z5261,Z404,Z404⟩,⟨(R u32 Z1414 32),(R Z6750 u74 74),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u123 Z2232 123),Z7162,(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨(R u122 Z3190 122),Z7589,(R u122 Z3190 122),(R u122 Z3190 122)⟩⟩,⟨⟨(R (R Z771 u75 75) u77 77),Z5907,(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,⟨(R u32 Z1581 32),(R Z6856 u105 105),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2409 48),(R Z7261 u74 74),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3619,Z7744,Z3619,Z3619⟩⟩,⟨⟨Z1035,(R (R Z6213 u74 74) u118 118),Z1035,Z1035⟩,⟨Z1848,Z6961,Z1848,Z1848⟩,⟨Z2666,(R Z7364 u75 75),Z2666,Z2666⟩,Z4799⟩,⟨⟨Z1178,Z6461,Z1178,Z1178⟩,⟨Z1996,(R (R Z7063 u75 75) u118 118),Z1996,Z1996⟩,⟨Z2891,(R (R Z7468 u77 77) u105 105),Z2891,Z2891⟩,Z5098⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35492 ok35492)
