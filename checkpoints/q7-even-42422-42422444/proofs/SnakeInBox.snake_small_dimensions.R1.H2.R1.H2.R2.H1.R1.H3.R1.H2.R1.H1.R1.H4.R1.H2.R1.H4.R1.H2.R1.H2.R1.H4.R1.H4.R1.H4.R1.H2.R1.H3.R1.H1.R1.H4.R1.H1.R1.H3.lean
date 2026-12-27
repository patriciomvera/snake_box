import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s26024 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6420178589958019465240) (lf 57349) (lf 57349)) (node (lf 1342104577880981547) (lf 1098987171535028294) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 14698569875) (lf 738668407570071566) (lf 14698569875) (lf 14698569875)) (node (lf 3211535) (lf 945847186716246054) (lf 3211535) (lf 3211535))) (node (node (lf 1155085) (lf 8043564129339985739806) (lf 1155085) (lf 1155085)) (node (lf 11879653521) (lf 9002686722688942260232) (lf 11879653521) (lf 11879653521)) (node (lf 6376054815) (lf 6272631656766815633428) (lf 6376054815) (lf 6376054815)) (node (lf 3227975) (lf 135247849914418) (lf 3227975) (lf 3227975))) (node (node (lf 47830836387863) (lf 9371927876426256826426) (lf 47830836387863) (lf 47830836387863)) (node (lf 67624059232299) (lf 5460875833932270125068) (lf 67624059232299) (lf 67624059232299)) (node (lf 13577380161132323012656) (lf 765694403380854806) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 1144003925214478352)) (node (node (lf 1319065) (lf 1125988427461771284) (lf 1319065) (lf 1319065)) (node (lf 1548449) (lf 7748398199865981878284) (lf 1548449) (lf 1548449)) (node (lf 1702429936633724986) (lf 1126015363751493658) (lf 1702429936633724986) (lf 1702429936633724986)) (lf 819754099167117364))) (node (node (node (lf 2483200005) (lf 9150404799263056248856) (lf 2483200005) (lf 2483200005)) (node (lf 11879686315) (lf 5460866824533992112136) (lf 11879686315) (lf 11879686315)) (node (lf 65426781003799) (lf 765690005334343694) (lf 65426781003799) (lf 65426781003799)) (node (lf 3162395) (lf 9224317884044176670758) (lf 3162395) (lf 3162395))) (node (node (lf 94568470126730) (lf 9150422816960100646942) (lf 94568470126730) (lf 94568470126730)) (node (lf 101716973625493) (lf 7305649318299359805448) (lf 101716973625493) (lf 101716973625493)) (node (lf 2105567) (lf 9076545763175022510100) (lf 2105567) (lf 2105567)) (node (lf 3473761) (lf 1071972167417921618) (lf 3473761) (lf 3473761))) (node (node (lf 84628054252200188107210760) (lf 891801246032773128) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 137451571470506) (lf 6051198665889813790732) (lf 137451571470506) (lf 137451571470506)) (node (lf 8389566517) (lf 9002956946363166375958) (lf 8389566517) (lf 8389566517)) (lf 783715955829489692)) (node (node (lf 99517413531813) (lf 90170758299674) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630345) (lf 9076689873965052117004) (lf 1630345) (lf 1630345)) (node (lf 16980599029) (lf 9002758795676143108132) (lf 16980599029) (lf 16980599029)) (lf 1144014371850010678))) (node (node (node (lf 10134610055) (lf 9150296715071022415900) (lf 10134610055) (lf 10134610055)) (node (lf 131403519221931) (lf 639585915622244360) (lf 131403519221931) (lf 131403519221931)) (node (lf 1108007568553853078) (lf 891790798524825614) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3162407) (lf 1107978974740758570) (lf 3162407) (lf 3162407))) (node (node (lf 7600770206283894702214) (lf 7896026211044618059816) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 93696104730989123407855638) (lf 765686706799460360) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16577781959) (lf 891794097059708948) (lf 16577781959) (lf 16577781959)) (lf 3252619)) (node (node (lf 10404369013426501148682) (lf 945844441829752844) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12685058221) (lf 9002686724887965515788) (lf 12685058221) (lf 12685058221)) (node (lf 140204444672243) (lf 1125990074983677978) (lf 140204444672243) (lf 140204444672243)) (lf 981874339568369694)) (node (node (lf 100617059360903) (lf 90170758856740) (lf 100617059360903) (lf 100617059360903)) (node (lf 131405666967695) (lf 6051198666989325418510) (lf 131405666967695) (lf 131405666967695)) (node (lf 140204578824383) (lf 1107975676205875236) (lf 140204578824383) (lf 140204578824383)) (lf 6862873421732043227152))) (node (node (node (lf 11342585993) (lf 9150422815860589019164) (lf 11342585993) (lf 11342585993)) (node (lf 8781505959233624260750) (lf 6272559592575707807752) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6241869901) (lf 6124994653782087483412) (lf 6241869901) (lf 6241869901)) (node (lf 3309875) (lf 9076870034442821681194) (lf 3309875) (lf 3309875))) (node (node (lf 14161207443) (lf 9371783757939645825076) (lf 14161207443) (lf 14161207443)) (node (lf 3825639465) (lf 891787499989942280) (lf 3825639465) (lf 3825639465)) (node (lf 62129856700463) (lf 6272631657866327261206) (lf 62129856700463) (lf 62129856700463)) (lf 3441021)) (node (node (lf 86441664369572614550798358) (lf 88520216346638) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819325103) (lf 7748371178268217606156) (lf 12819325103) (lf 12819325103)) (node (lf 9372058511608756486326) (lf 1125993373518610458) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 1144006675268616232)) (node (node (lf 97318121824421) (lf 93469293740074) (lf 97318121824421) (lf 97318121824421)) (node (lf 5436448785) (lf 8781325797102559870990) (lf 5436448785) (lf 5436448785)) (node (lf 3219847) (lf 1125990074984235044) (lf 3219847) (lf 3219847)) (lf 6862999522521609830416)))) (node (node (node (node (lf 1138823) (lf 7895918115857467949080) (lf 1138823) (lf 1138823)) (node (lf 102816082665643) (lf 1071972170840522834) (lf 102816082665643) (lf 102816082665643)) (node (lf 1810643) (lf 8781388847497343172622) (lf 1810643) (lf 1810643)) (node (lf 3490065) (lf 1107976775717503014) (lf 3490065) (lf 3490065))) (node (node (lf 42333143965709) (lf 6863008537417445982238) (lf 42333143965709) (lf 42333143965709)) (node (lf 1378133375436881971) (lf 765686706262458376) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14967070927) (lf 738671709728833556) (lf 14967070927) (lf 14967070927)) (node (lf 3391821) (lf 1108019656671526962) (lf 3391821) (lf 3391821))) (node (node (lf 10256777044238889312262) (lf 9372062984415078187066) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 32439015923739) (lf 6124958620587021942796) (lf 32439015923739) (lf 32439015923739)) (node (lf 16175194289) (lf 8781415873493153955862) (lf 16175194289) (lf 16175194289)) (lf 774708756306296856)) (node (node (lf 1400995) (lf 765700457405693974) (lf 1400995) (lf 1400995)) (node (lf 9445588753034933305504) (lf 9076563773175485513740) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 139105067032763) (lf 1099009158747635738) (lf 139105067032763) (lf 139105067032763)) (lf 1080962877555081268))) (node (node (node (lf 2617319431) (lf 9371783742546483036184) (lf 2617319431) (lf 2617319431)) (node (lf 11879686309) (lf 6124949611188743929864) (lf 11879686309) (lf 11879686309)) (node (lf 135804653068499) (lf 8781415869095107444750) (lf 135804653068499) (lf 135804653068499)) (node (lf 3375389) (lf 1125991174495862822) (lf 3375389) (lf 3375389))) (node (node (lf 43432789811215) (lf 981871586225782814) (lf 43432789811215) (lf 43432789811215)) (node (lf 134702322458773) (lf 9002749773083725561864) (lf 134702322458773) (lf 134702322458773)) (node (lf 1712289) (lf 7748398204264028389396) (lf 1712289) (lf 1712289)) (node (lf 3211631) (lf 9003083080138081812562) (lf 3211631) (lf 3211631))) (node (node (lf 828750302635278472) (lf 1098966828892192776) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4094124077) (lf 7305577262904345001996) (lf 4094124077) (lf 4094124077)) (node (lf 16980582645) (lf 1107967979624923158) (lf 16980582645) (lf 16980582645)) (lf 963859940924637212)) (node (node (lf 98967590576290) (lf 108862456250394) (lf 98967590576290) (lf 98967590576290)) (node (lf 14631420042) (lf 9002956940865608237068) (lf 14631420042) (lf 14631420042)) (node (lf 9445872513900345000124) (lf 7305676355290286866468) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 1144016570873266234))) (node (node (node (lf 13355901063) (lf 6641602571436743295004) (lf 13355901063) (lf 13355901063)) (node (lf 96218744414351) (lf 639585917232857096) (lf 96218744414351) (lf 96218744414351)) (node (lf 1794139) (lf 9002956941965119864846) (lf 1794139) (lf 1794139)) (node (lf 3309863) (lf 9002902914162754109482) (lf 3309863) (lf 3309863))) (node (node (lf 7600842271574514024582) (lf 8043618180232095678508) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 105015642742935) (lf 8781415865796572561416) (lf 105015642742935) (lf 105015642742935)) (node (lf 8121098345) (lf 9224263830953043476500) (lf 8121098345) (lf 8121098345)) (lf 3449251)) (node (node (lf 85837127663781805736280084) (lf 1098966829160628236) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16980091053) (lf 76969169600524) (lf 16980091053) (lf 16980091053)) (node (lf 136905775440087) (lf 945847186716147738) (lf 136905775440087) (lf 136905775440087)) (lf 1144003926154002462)) (node (node (lf 8486322024707362447522) (lf 1157562554194542628) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 16040845519) (lf 7305577264003856629774) (lf 16040845519) (lf 16040845519)) (node (lf 9445881521099197104318) (lf 8781541981979301953572) (lf 9445881521099197104318) (lf 9445881521099197104318)) (lf 8043483056850111528976))) (node (node (node (lf 1006739467) (lf 8855419025868775440412) (lf 1006739467) (lf 1006739467)) (node (lf 7583703087) (lf 666607518621007880) (lf 7583703087) (lf 7583703087)) (node (lf 6241755165) (lf 9076473705580984451092) (lf 6241755165) (lf 6241755165)) (node (lf 3359035) (lf 945864778902454322) (lf 3359035) (lf 3359035))) (node (node (lf 29138736029701) (lf 8855401025763917086774) (lf 29138736029701) (lf 29138736029701)) (node (lf 12416639157) (lf 9224263824355973709832) (lf 12416639157) (lf 12416639157)) (node (lf 132507192058063) (lf 738672809240461334) (lf 132507192058063) (lf 132507192058063)) (lf 3359103)) (node (node (lf 122606218043535) (lf 725162013311025172) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325175) (lf 9076536751577721241612) (lf 17114325175) (lf 17114325175)) (node (lf 136905775554745) (lf 130849266090010) (lf 136905775554745) (lf 136905775554745)) (lf 963864889196724268)) (node (node (lf 101716168335497) (lf 1125993376136511530) (lf 101716168335497) (lf 101716168335497)) (node (lf 14027448465) (lf 738668406630465550) (lf 14027448465) (lf 14027448465)) (node (lf 3318163) (lf 9076897052742051069988) (lf 3318163) (lf 3318163)) (lf 7896044212248988041232)))) (node (node (node (node (lf 1335435) (lf 6715371531134182948888) (lf 1335435) (lf 1335435)) (node (lf 837765199679471754) (lf 134151224066152) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 2007261) (lf 6272640660667535507470) (lf 2007261) (lf 2007261)) (node (lf 3211543) (lf 8781541983078813581350) (lf 3211543) (lf 3211543))) (node (node (lf 80999653353768227677749252) (lf 8855256897381701435422) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 168229171806259) (lf 74773770223624) (lf 168229171806259) (lf 168229171806259)) (node (lf 17114587351) (lf 9224110708565712601108) (lf 17114587351) (lf 17114587351)) (node (lf 3277139) (lf 9076743949046417866822) (lf 3277139) (lf 3277139))) (node (node (lf 7896026205551489900690) (lf 725156514947497992) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 94905178124558541550665770) (lf 7748272099076415275020) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16443662547) (lf 891795194289471510) (lf 16443662547) (lf 16443662547)) (lf 837759151089598488)) (node (node (lf 29139809902597) (lf 88520753217558) (lf 29139809902597) (lf 29139809902597)) (node (lf 179226167271430) (lf 76972793675788) (lf 179226167271430) (lf 179226167271430)) (node (lf 1135045111048782010) (lf 1126034055449444378) (lf 1135045111048782010) (lf 1135045111048782010)) (lf 837769597188259894))) (node (node (node (lf 4764852231) (lf 6346391615862070296604) (lf 4764852231) (lf 4764852231)) (node (lf 6936768500368374268044) (lf 7748263089678137262088) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 135804116164759) (lf 891790796242960398) (lf 135804116164759) (lf 135804116164759)) (node (lf 3359007) (lf 9076897053841562697766) (lf 3359007) (lf 3359007))) (node (node (lf 81605370723237347941498886) (lf 8855401012569777553438) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1098979476296204436) (lf 747672308289945608) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1990819) (lf 9076563777573532024852) (lf 1990819) (lf 1990819)) (node (lf 3309935) (lf 1108019656671527016) (lf 3309935) (lf 3309935))) (node (node (lf 50031738724379) (lf 725160913262510092) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094074909) (lf 9002677717688710758412) (lf 4094074909) (lf 4094074909)) (node (lf 1135043461982863540) (lf 765702099425329178) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 756694358199435294)) (node (node (lf 1324087980348211239) (lf 130852689133594) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 182525104881741) (lf 1098955282677825548) (lf 182525104881741) (lf 182525104881741)) (node (lf 69827243663423) (lf 9002776810074652622884) (lf 69827243663423) (lf 69827243663423)) (lf 1144027565989544014))) (node (node (node (lf 13745036271621) (lf 6862972507520915324956) (lf 13745036271621) (lf 13745036271621)) (node (lf 105015105872015) (lf 8781289765007005958152) (lf 105015105872015) (lf 105015105872015)) (node (lf 14832853203) (lf 1107963581578412046) (lf 14832853203) (lf 14832853203)) (node (lf 3244331) (lf 8781596028473365381162) (lf 3244331) (lf 3244331))) (node (node (lf 82209907429036952849072136) (lf 7600896323561772761134) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1107989974287311014) (lf 891787497708077064) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 16980517037) (lf 1107966880113295380) (lf 16980517037) (lf 16980517037)) (lf 3219847)) (node (node (lf 990895282853224596) (lf 725162012908371982) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 4228341791) (lf 1071933684510310412) (lf 4228341791) (lf 4228341791)) (node (lf 140204310421687) (lf 1107976775717404698) (lf 140204310421687) (lf 140204310421687)) (lf 837761900606865448)) (node (node (lf 1384489) (lf 891803996489564198) (lf 1384489) (lf 1384489)) (node (lf 122609439662223) (lf 9076464695083194810382) (lf 122609439662223) (lf 122609439662223)) (node (lf 1056889) (lf 945846088681275428) (lf 1056889) (lf 1056889)) (lf 711647911062257680))) (node (node (node (lf 2885804043) (lf 6715371534432717832222) (lf 2885804043) (lf 2885804043)) (node (lf 7583703057) (lf 9224038644374604775432) (lf 7583703057) (lf 7583703057)) (node (lf 14832853149) (lf 891794094777647124) (lf 14832853149) (lf 14832853149)) (node (lf 3375425) (lf 1107994367903711282) (lf 3375425) (lf 3375425))) (node (node (lf 1243022086335799300) (lf 1135009369000869946) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 12416622761) (lf 1071931485487693832) (lf 12416622761) (lf 12416622761)) (node (lf 132507191861423) (lf 747680004871340054) (lf 132507191861423) (lf 132507191861423)) (lf 3506559)) (node (node (lf 8191210140627843072142) (lf 1157516373631746068) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9371806279240076607646) (lf 7305658327697637818380) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 140754200461496) (lf 945864778902454298) (lf 140754200461496) (lf 140754200461496)) (lf 837765199141748782)) (node (node (lf 828759099802173604) (lf 130852689133618) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1728595) (lf 891790796242763790) (lf 1728595) (lf 1728595)) (node (lf 3482023) (lf 7305676356389798494246) (lf 3482023) (lf 3482023)) (lf 9371783738148436525072)))) (node (node (node (node (lf 1409359877) (lf 7896017195049270280216) (lf 1409359877) (lf 1409359877)) (node (lf 24741897609229) (lf 1108019659557224564) (lf 24741897609229) (lf 24741897609229)) (node (lf 1761367) (lf 747675610448707598) (lf 1761367) (lf 1761367)) (node (lf 3375385) (lf 945847188192903206) (lf 3375385) (lf 3375385))) (node (node (lf 95118293049483) (lf 7600896314765679738910) (lf 95118293049483) (lf 95118293049483)) (node (lf 29140480991253) (lf 1125974681820807176) (lf 29140480991253) (lf 29140480991253)) (node (lf 17114587295) (lf 7748380189865518874644) (lf 17114587295) (lf 17114587295)) (node (lf 3318163) (lf 1126008766681907270) (lf 3318163) (lf 3318163))) (node (node (lf 1253401) (lf 738665108095639560) (lf 1253401) (lf 1253401)) (node (lf 104466222637226) (lf 9076437672385918910476) (lf 104466222637226) (lf 104466222637226)) (node (lf 1126035163149394130) (lf 1107967979624480790) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 1134996726496591896)) (node (node (lf 3557138469) (lf 1107967979624341526) (lf 3557138469) (lf 3557138469)) (node (lf 13893165191) (lf 1125976880844259340) (lf 13893165191) (lf 13893165191)) (node (lf 14020102025499227619420) (lf 7305658340891777351716) (lf 14020102025499227619420) (lf 14020102025499227619420)) (lf 981884785264377910))) (node (node (node (lf 9597689991) (lf 711654508132024348) (lf 9597689991) (lf 9597689991)) (node (lf 25841409253391) (lf 9076428662987640897544) (lf 25841409253391) (lf 25841409253391)) (node (lf 1108007568553951430) (lf 1098956382189010958) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3490079) (lf 945849385739501610) (lf 3490079) (lf 3490079))) (node (node (lf 96217938927759) (lf 9298140884738121613342) (lf 96217938927759) (lf 96217938927759)) (node (lf 30239992635415) (lf 8781397851398063046664) (lf 30239992635415) (lf 30239992635415)) (node (lf 958501) (lf 81370840186900) (lf 958501) (lf 958501)) (node (lf 3482023) (lf 9224480056511715786868) (lf 3482023) (lf 3482023))) (node (node (lf 50031738707979) (lf 747686058225090572) (lf 50031738707979) (lf 50031738707979)) (node (lf 12685107381) (lf 6124994649384040972300) (lf 12685107381) (lf 12685107381)) (node (lf 66528440148023) (lf 90166933094426) (lf 66528440148023) (lf 66528440148023)) (lf 819744752982736926)) (node (node (lf 100617059377319) (lf 747687708901818404) (lf 100617059377319) (lf 100617059377319)) (node (lf 61028197523471) (lf 9224443970540092112908) (lf 61028197523471) (lf 61028197523471)) (node (lf 115457138711701987074490430) (lf 945846087204618276) (lf 115457138711701987074490430) (lf 115457138711701987074490430)) (lf 1144031964036055126))) (node (node (node (lf 9740061023700435124228) (lf 7896026204447548293148) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8781505959783715651750) (lf 5534689829625983565832) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 138003676356819) (lf 9224443971639603740686) (lf 138003676356819) (lf 138003676356819)) (node (lf 3457325) (lf 1071950177185366058) (lf 3457325) (lf 3457325))) (node (node (lf 7674638256168252850312) (lf 9297996778346138517550) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1107989974220062870) (lf 1098953083654127624) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2064556) (lf 765694402843852822) (lf 2064556) (lf 2064556)) (lf 3342715)) (node (node (lf 17044242358287) (lf 765700456868823054) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228243487) (lf 6125057699778824273932) (lf 4228243487) (lf 4228243487)) (node (lf 9372063017957968363734) (lf 93465468026906) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 981877088682983464)) (node (node (lf 57727649128487) (lf 1098969579348983846) (lf 57727649128487) (lf 57727649128487)) (node (lf 5436465229) (lf 6272568603073497448462) (lf 5436465229) (lf 5436465229)) (node (lf 2105593) (lf 9224317882944665042980) (lf 2105593) (lf 2105593)) (lf 6862963493724590800912))) (node (node (node (lf 1155211) (lf 8043555122140730982430) (lf 1155211) (lf 1155211)) (node (lf 16174686383) (lf 6272568599774962565128) (lf 16174686383) (lf 16174686383)) (node (lf 1826911) (lf 1098959680723697684) (lf 1826911) (lf 1826911)) (node (lf 3506497) (lf 1098993765584617522) (lf 3506497) (lf 3506497))) (node (node (lf 12147990677) (lf 8043744288718243676218) (lf 12147990677) (lf 12147990677)) (node (lf 16711622825) (lf 9076870015751124008968) (lf 16711622825) (lf 16711622825)) (node (lf 1144046262788341966) (lf 8781397859094644441110) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 783715955024183312)) (node (node (lf 270361) (lf 945844442366623764) (lf 270361) (lf 270361)) (node (lf 1564849) (lf 9076545758776975998988) (lf 1564849) (lf 1564849)) (node (lf 68727731871803) (lf 1126008766681628698) (lf 68727731871803) (lf 68727731871803)) (lf 1080959579020197934)) (node (node (lf 828759099802157192) (lf 137449758998578) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 22683533395) (lf 1107963581577773070) (lf 22683533395) (lf 22683533395)) (node (lf 3211529) (lf 9002776811174164250662) (lf 3211529) (lf 3211529)) (lf 6862891440528599253016))))) (node (node (node (node (node (lf 90117) (lf 6641539518842936737816) (lf 90117) (lf 90117)) (node (lf 1342097980676988938) (lf 1107994370789785670) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 133605361377491) (lf 7305649321597894688782) (lf 133605361377491) (lf 133605361377491)) (node (lf 3244303) (lf 91266444836902) (lf 3244303) (lf 3244303))) (node (node (lf 15944059559941) (lf 6862999530218191224862) (lf 15944059559941) (lf 15944059559941)) (node (lf 16174686377) (lf 9224047651573859532808) (lf 16174686377) (lf 16174686377)) (node (lf 8523604047) (lf 738671706104954900) (lf 8523604047) (lf 8523604047)) (node (lf 3260743) (lf 137447141605426) (lf 3260743) (lf 3260743))) (node (node (lf 47832447000599) (lf 9298239979323086733370) (lf 47832447000599) (lf 47832447000599)) (node (lf 67624059232283) (lf 5534662810227242549260) (lf 67624059232283) (lf 67624059232283)) (node (lf 111225898279995991730552880) (lf 7305676347593705472022) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 734172511369134104)) (node (node (lf 1319057) (lf 88520752578582) (lf 1319057) (lf 1319057)) (node (lf 1515697) (lf 765688909446594572) (lf 1515697) (lf 1515697)) (node (lf 140204713140467) (lf 130849266532378) (lf 140204713140467) (lf 140204713140467)) (lf 98966985867316))) (node (node (node (lf 1105927) (lf 9371765728147973521432) (lf 1105927) (lf 1105927)) (node (lf 103915460059301) (lf 5534653800828964536328) (lf 103915460059301) (lf 103915460059301)) (node (lf 65426780905495) (lf 7305676343195658960910) (lf 65426780905495) (lf 65426780905495)) (node (lf 3244315) (lf 1071947978162110502) (lf 3244315) (lf 3244315))) (node (node (lf 94568470151309) (lf 9297996769550045495326) (lf 94568470151309) (lf 94568470151309)) (node (lf 134702591025317) (lf 7748371176069194350600) (lf 134702591025317) (lf 134702591025317)) (node (lf 1826977) (lf 9224119715764967358484) (lf 1826977) (lf 1826977)) (node (lf 3490145) (lf 1098993765584797778) (lf 3490145) (lf 3490145))) (node (node (lf 84122774184073) (lf 945844441561317384) (lf 84122774184073) (lf 84122774184073)) (node (lf 137451705688234) (lf 6124985642184786214924) (lf 137451705688234) (lf 137451705688234)) (node (lf 16980549875) (lf 9076743922658138800150) (lf 16980549875) (lf 16980549875)) (lf 819744752848519196)) (node (node (lf 810742502202319010) (lf 91270269943834) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1712265) (lf 9224263826554996965388) (lf 1712265) (lf 1712265)) (node (lf 16980599005) (lf 9076545771971115532324) (lf 16980599005) (lf 16980599005)) (lf 963872585778118714))) (node (node (node (lf 11208351879) (lf 9297870667660967264284) (lf 11208351879) (lf 11208351879)) (node (lf 97318524477583) (lf 6051171642093026263048) (lf 97318524477583) (lf 97318524477583)) (node (lf 8120901719) (lf 9002902898769591320590) (lf 8120901719) (lf 8120901719)) (node (lf 3211559) (lf 1125993373518676010) (lf 3211559) (lf 3211559))) (node (node (lf 7600842263877932630150) (lf 8043618178033072422952) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93696104730989123407757334) (lf 7305676339897124077576) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16577781927) (lf 8781541973183208931348) (lf 16577781927) (lf 16577781927)) (lf 3277175)) (node (node (lf 15944730714125) (lf 1157540562351046668) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685058205) (lf 738667307118837772) (lf 12685058205) (lf 12685058205)) (node (lf 140204444672231) (lf 765703198936973338) (lf 140204444672231) (lf 140204444672231)) (lf 1080953531370700830)) (node (node (lf 127005875364007) (lf 1098968479837356068) (lf 127005875364007) (lf 127005875364007)) (node (lf 14966972615) (lf 6124985643284297842702) (lf 14966972615) (lf 14966972615)) (node (lf 140204310388959) (lf 1125990074983792676) (lf 140204310388959) (lf 140204310388959)) (lf 7895891089861657165840))) (node (node (node (lf 11342651529) (lf 9297996768450533867548) (lf 11342651529) (lf 11342651529)) (node (lf 1450033) (lf 666607514997129224) (lf 1450033) (lf 1450033)) (node (lf 8389369947) (lf 6272568606372032331796) (lf 8389369947) (lf 8389369947)) (node (lf 3326259) (lf 9224443987032766529578) (lf 3326259) (lf 3326259))) (node (node (lf 115458788458643) (lf 8043618185729653817398) (lf 115458788458643) (lf 115458788458643)) (node (lf 3825639449) (lf 8781541966586139164680) (lf 3825639449) (lf 3825639449)) (node (lf 1648379043718479918) (lf 738672805616582678) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3473789)) (node (node (lf 86441664369572614550798350) (lf 1071945231530573838) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12819325087) (lf 738667311682322444) (lf 12819325087) (lf 12819325087)) (node (lf 66528440393833) (lf 108856349179930) (lf 66528440393833) (lf 66528440393833)) (lf 783720904101576748)) (node (node (lf 101716168335525) (lf 1071950180607967274) (lf 101716168335525) (lf 101716168335525)) (node (lf 7583965201) (lf 9002686725987477143566) (lf 7583965201) (lf 7583965201)) (node (lf 3227907) (lf 9003083054849314373668) (lf 3227907) (lf 3227907)) (lf 6863008529720864587792)))) (node (node (node (node (lf 1204359) (lf 8043492068447412797464) (lf 1204359) (lf 1204359)) (node (lf 837765199746654370) (lf 1098993768604794962) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 2007251) (lf 9002749776382260445198) (lf 2007251) (lf 2007251)) (node (lf 3178773) (lf 1125991174495420454) (lf 3178773) (lf 3178773))) (node (node (lf 42334217707533) (lf 7600878300367170224158) (lf 42334217707533) (lf 42334217707533)) (node (lf 1378133375436881971) (lf 74770146344968) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 17114587355) (lf 8781388850795878055956) (lf 17114587355) (lf 17114587355)) (node (lf 3457357) (lf 1126035154961088562) (lf 3457357) (lf 3457357))) (node (node (lf 10256777044239291965446) (lf 9372080998813587701818) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 67623924949035) (lf 6272532573176966791180) (lf 67623924949035) (lf 67623924949035)) (node (lf 1153054011731607728) (lf 9002776802378071228438) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 783715955561054232)) (node (node (lf 1351717) (lf 88520752775190) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 9224137725765430362124) (lf 1630279) (lf 1630279)) (node (lf 140204578857179) (lf 1108016358136594458) (lf 140204578857179) (lf 140204578857179)) (lf 1116991674574110772))) (node (node (node (lf 4764803079) (lf 8855401009271242670104) (lf 4764803079) (lf 4764803079)) (node (lf 103915460010125) (lf 6272523563778688778248) (lf 103915460010125) (lf 103915460010125)) (node (lf 122609976631447) (lf 9002776797980024717326) (lf 122609976631447) (lf 122609976631447)) (node (lf 3391773) (lf 9003083055948826001446) (lf 3391773) (lf 3391773))) (node (node (lf 43433863553039) (lf 7896134291938117009438) (lf 43433863553039) (lf 43433863553039)) (node (lf 846777897163456660) (lf 9076536749378697986056) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1153043565163184288) (lf 765693307493105684) (lf 1153043565163184288) (lf 1153043565163184288)) (node (lf 3244399) (lf 9076897078030818508882) (lf 3244399) (lf 3244399))) (node (node (lf 828750302635262088) (lf 1107974028146950152) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 4094124061) (lf 7748299120674179547148) (lf 4094124061) (lf 4094124061)) (node (lf 139104933028021) (lf 9076870023447705403414) (lf 139104933028021) (lf 139104933028021)) (lf 981874339434151964)) (node (node (lf 1368103) (lf 115459526115354) (lf 1368103) (lf 1368103)) (node (lf 1687690) (lf 9076743917160580661260) (lf 1687690) (lf 1687690)) (node (lf 2089087) (lf 7748398213060121411620) (lf 2089087) (lf 2089087)) (lf 117658683621452))) (node (node (node (lf 13356032135) (lf 6862963500321660567580) (lf 13356032135) (lf 13356032135)) (node (lf 131403384971431) (lf 7305550239107557474312) (lf 131403384971431) (lf 131403384971431)) (node (lf 67626206978075) (lf 9224317870850037137422) (lf 67626206978075) (lf 67626206978075)) (node (lf 3326247) (lf 9076689890457726533674) (lf 3326247) (lf 3326247))) (node (node (lf 1187857) (lf 7600878309163263246382) (lf 1187857) (lf 1187857)) (node (lf 135802505322663) (lf 9002776794681489833992) (lf 135802505322663) (lf 135802505322663)) (node (lf 7584161833) (lf 945837292588253204) (lf 7584161833) (lf 7584161833)) (lf 3473785)) (node (node (lf 85837127663781805736280076) (lf 1107974028415385612) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16980091037) (lf 891789696731136012) (lf 16980091037) (lf 16980091037)) (node (lf 136905775440055) (lf 91266444738586) (lf 136905775440055) (lf 136905775440055)) (lf 783718705078321192)) (node (node (lf 8486285992611741450374) (lf 765703206922960934) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14966972559) (lf 666610817155891214) (lf 14966972559) (lf 14966972559)) (node (lf 9445881518900173848766) (lf 9002902910864219226148) (lf 9445881518900173848766) (lf 9445881518900173848766)) (lf 9371648630159615164432))) (node (node (node (lf 1812045835) (lf 9150566931048665137180) (lf 1812045835) (lf 1812045835)) (node (lf 3288703017) (lf 8781316786604770230280) (lf 3288703017) (lf 3288703017)) (node (lf 8389369885) (lf 9224047658170929299476) (lf 8389369885) (lf 8389369885)) (node (lf 3391803) (lf 108858631045170) (lf 3391803) (lf 3391803))) (node (node (lf 29139004465157) (lf 9150548930943806783542) (lf 29139004465157) (lf 29139004465157)) (node (lf 12416639145) (lf 8781596009781667708936) (lf 12416639145) (lf 12416639145)) (node (lf 132507192058031) (lf 8781388851895389683734) (lf 132507192058031) (lf 132507192058031)) (lf 3383707)) (node (node (lf 855771900802154638) (lf 88520618360852) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 12819226783) (lf 9224110704167666089996) (lf 12819226783) (lf 12819226783)) (node (lf 140754200477940) (lf 134148203626522) (lf 140754200477940) (lf 140754200477940)) (lf 1144008874291871788)) (node (node (lf 97318121808009) (lf 108862456250418) (lf 97318121808009) (lf 97318121808009)) (node (lf 1974481) (lf 747675606019424270) (lf 1974481) (lf 1974481)) (node (lf 3326211) (lf 9224471005331995918372) (lf 3326211) (lf 3326211)) (lf 8043618164838932889616)))) (node (node (node (node (lf 1335443) (lf 7895963151853741735960) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 135250735710312) (lf 1417261) (lf 1417261)) (node (lf 1810581) (lf 747675606824828942) (lf 1810581) (lf 1810581)) (node (lf 3277079) (lf 9002902911963730853926) (lf 3277079) (lf 3277079))) (node (node (lf 81000834017446539126980612) (lf 9150404802561591132190) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1482805) (lf 1071931485487054856) (lf 1482805) (lf 1482805)) (node (lf 14967038111) (lf 6272640663966070390804) (lf 14967038111) (lf 14967038111)) (node (lf 3293523) (lf 1071965570348154950) (lf 3293523) (lf 3293523))) (node (node (lf 7896026202252887867526) (lf 725160912994074632) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 94905178124558541550600218) (lf 639588119879991308) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16846348531) (lf 945838390623223830) (lf 16846348531) (lf 16846348531)) (lf 89620398833688)) (node (node (lf 3557105701) (lf 141297311350806) (lf 3557105701) (lf 3557105701)) (node (lf 1468220762757849094) (lf 1071933684510507020) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1144052310303523002) (lf 1126035154961088538) (lf 1144052310303523002) (lf 1144052310303523002)) (lf 100066497495094))) (node (node (node (lf 2617434119) (lf 6641539521041959993372) (lf 2617434119) (lf 2617434119)) (node (lf 1433647) (lf 630578721601978376) (lf 1433647) (lf 1433647)) (node (lf 135804653068487) (lf 945833992576712718) (lf 135804653068487) (lf 135804653068487)) (node (lf 3408159) (lf 9224471006431507546150) (lf 3408159) (lf 3408159))) (node (node (lf 81605370723245044522893318) (lf 9371909846634584522782) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1098981675319459988) (lf 7305658325498614562824) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 16242229410) (lf 9224137730163476873236) (lf 16242229410) (lf 16242229410)) (node (lf 3342703) (lf 1126034055449444456) (lf 3342703) (lf 3342703))) (node (node (lf 32437673615371) (lf 725162012774154252) (lf 32437673615371) (lf 32437673615371)) (node (lf 8389107765) (lf 9076464693983683182604) (lf 8389107765) (lf 8389107765)) (node (lf 2023543) (lf 90163309215770) (lf 2023543) (lf 2023543)) (lf 774708756708950046)) (node (node (lf 1324083581899038726) (lf 134151224066074) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 1495245659191222284) (lf 1107962482066784268) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 115457138711704186634747966) (lf 9076563786369625047076) (lf 115457138711704186634747966) (lf 115457138711704186634747966)) (lf 1080981569252753494))) (node (node (node (lf 22541666164741) (lf 6862999529118679597084) (lf 22541666164741) (lf 22541666164741)) (node (lf 131404458746023) (lf 9002650693891923230728) (lf 131404458746023) (lf 131404458746023)) (node (lf 138003542139091) (lf 1125977980356329486) (lf 138003542139091) (lf 138003542139091)) (node (lf 3260715) (lf 9002956957358282653738) (lf 3260715) (lf 3260715))) (node (node (lf 79724190736521) (lf 8043618181331607306286) (lf 79724190736521) (lf 79724190736521)) (node (lf 1107989974287310998) (lf 945830694041829384) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 2064624) (lf 1125981278891212820) (lf 2064624) (lf 2064624)) (lf 3244411)) (node (node (lf 990895282853224588) (lf 88520215707662) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 8523341883) (lf 1098955282677186572) (lf 8523341883) (lf 8523341883)) (node (lf 135805995245751) (lf 1125991174495322138) (lf 135805995245751) (lf 135805995245751)) (lf 92369916100648)) (node (node (lf 26940786663461) (lf 945847192018108454) (lf 26940786663461) (lf 26940786663461)) (node (lf 131405532684431) (lf 9224038647673139658766) (lf 131405532684431) (lf 131405532684431)) (node (lf 1056881) (lf 8781596025174830497828) (lf 1056881) (lf 1056881)) (lf 7895918111459421437968))) (node (node (node (lf 2885902347) (lf 7895963155152276619294) (lf 2885902347) (lf 2885902347)) (node (lf 11879702701) (lf 675614712641273864) (lf 11879702701) (lf 11879702701)) (node (lf 2072797) (lf 945837291111399444) (lf 2072797) (lf 2072797)) (node (lf 3408193) (lf 1126008766681628722) (lf 3408193) (lf 3408193))) (node (node (lf 99516339626131) (lf 7896134307331279798330) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416622745) (lf 1098953083654569992) (lf 12416622745) (lf 12416622745)) (node (lf 140203773452463) (lf 7305658333195195957270) (lf 140203773452463) (lf 140203773452463)) (lf 3539327)) (node (node (lf 1318945) (lf 765700457271476244) (lf 1318945) (lf 1318945)) (node (lf 96718788214909369626001440) (lf 7748380185467472363532) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 2056315) (lf 108858631045146) (lf 2056315) (lf 2056315)) (lf 95668450983982)) (node (node (lf 792726454291169416) (lf 134151224066098) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 185823505596499) (lf 945833992576516110) (lf 185823505596499) (lf 185823505596499)) (node (lf 3514795) (lf 7748398214159633039398) (lf 3514795) (lf 3514795)) (lf 1143993478645645328)))) (node (node (node (node (lf 2483101701) (lf 6863008534118911098904) (lf 2483101701) (lf 2483101701)) (node (lf 11068316686594672508940) (lf 1126034058066739316) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 48934106488855) (lf 9002758783581515202574) (lf 48934106488855) (lf 48934106488855)) (node (lf 3408153) (lf 8781596026274342125606) (lf 3408153) (lf 3408153))) (node (node (lf 95118293082253) (lf 7896044219945569435678) (lf 95118293082253) (lf 95118293082253)) (node (lf 64324987412517) (lf 6125057697579801018376) (lf 64324987412517) (lf 64324987412517)) (node (lf 106390194915959185433296928) (lf 747678908983590932) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3375457) (lf 9003083073541012045894) (lf 3375457) (lf 3375457))) (node (node (lf 13745439023113) (lf 738678858701897736) (lf 13745439023113) (lf 13745439023113)) (node (lf 1126004373065261226) (lf 9224011624975863758860) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 2007157) (lf 891795196571336726) (lf 2007157) (lf 2007157)) (lf 1144003925751349272)) (node (node (lf 3020201989) (lf 1107974029086474262) (lf 3020201989) (lf 3020201989)) (node (lf 15503909063) (lf 891789699013197836) (lf 15503909063) (lf 15503909063)) (node (lf 14020102025499227619388) (lf 7748380198661611896868) (lf 14020102025499227619388) (lf 14020102025499227619388)) (lf 1080963977066709046))) (node (node (node (lf 10134560903) (lf 7895918118056491204636) (lf 10134560903) (lf 10134560903)) (node (lf 61026049810471) (lf 9224002615577585745928) (lf 61026049810471) (lf 61026049810471)) (node (lf 999917328870719638) (lf 1107963581577969678) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3522847) (lf 93465468092458) (lf 3522847) (lf 3522847))) (node (node (lf 96217938911371) (lf 9371927861033094037534) (lf 96217938911371) (lf 96217938911371)) (node (lf 65424633258023) (lf 9002758780282980319240) (lf 65424633258023) (lf 65424633258023)) (node (lf 16577847527) (lf 1071938082557018132) (lf 16577847527) (lf 16577847527)) (lf 3506545)) (node (node (lf 10404224882845128286218) (lf 765700456734605324) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 12685107373) (lf 6272568601973985820684) (lf 12685107373) (lf 12685107373)) (node (lf 69826975031351) (lf 1071946878649925658) (lf 69826975031351) (lf 69826975031351)) (lf 837759151492251678)) (node (node (lf 127005338443943) (lf 90170758414372) (lf 127005338443943) (lf 127005338443943)) (node (lf 14027448519) (lf 9076897039547911536652) (lf 14027448519) (lf 14027448519)) (node (lf 140204578889967) (lf 90166933209124) (lf 140204578889967) (lf 140204578889967)) (lf 1144050655733727352))) (node (node (node (lf 9740061028098481635332) (lf 837755297698627612) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8781442908838841073806) (lf 666607513386516488) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16846151899) (lf 9076897040647423164430) (lf 16846151899) (lf 16846151899)) (node (lf 3195187) (lf 1098971775352242218) (lf 3195187) (lf 3195187))) (node (node (lf 7674638256168252833928) (lf 9371783754641110941742) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1515577) (lf 1107960283043086344) (lf 1515577) (lf 1515577)) (node (lf 1957999) (lf 1107967979624284182) (lf 1957999) (lf 1957999)) (lf 3375485)) (node (node (lf 52228882915351) (lf 88520215904270) (lf 52228882915351) (lf 52228882915351)) (node (lf 8523341871) (lf 6272631652368769122316) (lf 8523341871) (lf 8523341871)) (node (lf 9372063017957968232630) (lf 1071950177184858138) (lf 9372063017957968232630) (lf 9372063017957968232630)) (lf 1080956280485314600)) (node (node (lf 57727112241161) (lf 1125991177113255974) (lf 57727112241161) (lf 57727112241161)) (node (lf 7583965263) (lf 675618012786769934) (lf 7583965263) (lf 7583965263)) (node (lf 2105585) (lf 1071946878650482724) (lf 2105585) (lf 2105585)) (lf 9371720687753653223440))) (node (node (node (lf 11476787339) (lf 6715398556030482104350) (lf 11476787339) (lf 11476787339)) (node (lf 11879686313) (lf 675614714251886600) (lf 11879686313) (lf 11879686313)) (node (lf 8523604059) (lf 1107966880112656404) (lf 8523604059) (lf 8523604059)) (node (lf 3522881) (lf 1108000964973576242) (lf 3522881) (lf 3522881))) (node (node (lf 810733705035423890) (lf 8855419042361449857082) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 16711622809) (lf 9224443968341068857352) (lf 16711622809) (lf 16711622809)) (node (lf 1144046262788341934) (lf 9002758787979561713686) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 810737552788455440)) (node (node (lf 270353) (lf 88520618999828) (lf 270353) (lf 270353)) (node (lf 1564833) (lf 9224119711366920847372) (lf 1564833) (lf 1564833)) (node (lf 69827243499579) (lf 115455700910106) (lf 69827243499579) (lf 69827243499579)) (lf 1116988376039227438)) (node (node (lf 1400875) (lf 945864784204152902) (lf 1400875) (lf 1400875)) (node (lf 185823505596499) (lf 1125977980355690510) (lf 185823505596499) (lf 185823505596499)) (node (lf 3326217) (lf 9076563787469136674854) (lf 3326217) (lf 3326217)) (lf 7895909108658213191704))))) (node (node (node (node (node (lf 90119) (lf 6862900447727854010392) (lf 90119) (lf 90119)) (node (lf 1342104577746755594) (lf 1126008769299300422) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 133605361344659) (lf 7748371179367729233934) (lf 133605361344659) (lf 133605361344659)) (node (lf 3293455) (lf 1071947978161668134) (lf 3293455) (lf 3293455))) (node (node (lf 42332338626565) (lf 7896017198347805163550) (lf 42332338626565) (lf 42332338626565)) (node (lf 16174686353) (lf 738665108095582216) (lf 16174686353) (lf 16174686353)) (node (lf 8523603999) (lf 7305649324896429572116) (lf 8523603999) (lf 8523603999)) (node (lf 3293511) (lf 1099009158747635762) (lf 3293511) (lf 3293511))) (node (node (lf 30238650327047) (lf 9372026955618059157562) (lf 30238650327047) (lf 30238650327047)) (node (lf 34638576115755) (lf 639588114645499916) (lf 34638576115755) (lf 34638576115755)) (node (lf 13577380161131920359472) (lf 7748398205363540017174) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 734173610880778264)) (node (node (lf 1351843) (lf 738678859641421846) (lf 1351843) (lf 1351843)) (node (lf 1515681) (lf 8781415867995595816972) (lf 1515681) (lf 1515681)) (node (lf 139105067229403) (lf 134148204068890) (lf 139105067229403) (lf 139105067229403)) (lf 927840490224205876))) (node (node (node (lf 1006706695) (lf 8043618169236979400728) (lf 1006706695) (lf 1006706695)) (node (lf 11611234469) (lf 630578716367486984) (lf 11611234469) (lf 11611234469)) (node (lf 103367511432038939215151126) (lf 7748398200965493506062) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3277083) (lf 1098969576328986662) (lf 3277083) (lf 3277083))) (node (node (lf 1171471) (lf 9371783745845017919518) (lf 1171471) (lf 1171471)) (node (lf 103915996881045) (lf 738665112659066888) (lf 103915996881045) (lf 103915996881045)) (node (lf 1810641) (lf 765693303869227028) (lf 1810641) (lf 1810641)) (node (lf 3514795) (lf 1108000964973756498) (lf 3514795) (lf 3514795))) (node (node (lf 6789122479188201341064) (lf 88519813693448) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1548349) (lf 6272559594774731063308) (lf 1548349) (lf 1548349)) (node (lf 139104664576181) (lf 9224317875248083648534) (lf 139104664576181) (lf 139104664576181)) (lf 837759151358033948)) (node (node (lf 94569275629730) (lf 93469293232154) (lf 94569275629730) (lf 94569275629730)) (node (lf 13960265864) (lf 945832894541742092) (lf 13960265864) (lf 13960265864)) (node (lf 16980598973) (lf 9224119724561060380708) (lf 16980598973) (lf 16980598973)) (lf 981886984287633466))) (node (node (node (lf 13355835527) (lf 9371657643955939688476) (lf 13355835527) (lf 13355835527)) (node (lf 131403519221927) (lf 6124958618387998687240) (lf 131403519221927) (lf 131403519221927)) (node (lf 5973401625) (lf 9224263827654508593166) (lf 5973401625) (lf 5973401625)) (node (lf 3227943) (lf 7748524317148222898218) (lf 3227943) (lf 3227943))) (node (node (lf 7600842271574581174410) (lf 9371783751342576058408) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 101717107859607) (lf 7748398197666958622728) (lf 101717107859607) (lf 101717107859607)) (node (lf 15503777959) (lf 9002902902068126203924) (lf 15503777959) (lf 15503777959)) (lf 3408249)) (node (node (lf 51129237069845) (lf 88520082128908) (lf 51129237069845) (lf 51129237069845)) (node (lf 16980091061) (lf 747674506507796492) (lf 16980091061) (lf 16980091061)) (node (lf 140204444672215) (lf 91262820859930) (lf 140204444672215) (lf 140204444672215)) (lf 1116982328389730334)) (node (node (lf 127005875298439) (lf 1107975676205760545) (lf 127005875298439) (lf 127005875298439)) (node (lf 16040714439) (lf 6272559595874242691086) (lf 16040714439) (lf 16040714439)) (node (lf 140204310388927) (lf 7748524313849688014884) (lf 140204310388927) (lf 140204310388927)) (lf 5829873768000938803216))) (node (node (node (lf 756688309946753158) (lf 9371783744745506291740) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 3288719401) (lf 7305577260705321746440) (lf 3288719401) (lf 3288719401)) (node (lf 6241869853) (lf 7305586274501646270484) (lf 6241869853) (lf 6241869853)) (node (lf 3359031) (lf 9076897056040585953322) (lf 3359031) (lf 3359031))) (node (node (lf 1220629) (lf 9297996782744185028662) (lf 1220629) (lf 1220629)) (node (lf 8120639541) (lf 9002902895471056437256) (lf 8120639541) (lf 8120639541)) (node (lf 1648386740299874350) (lf 7305649325995941199894) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3506557)) (node (node (lf 86441664369572614550765582) (lf 1098966829294845966) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819292335) (lf 8781388846397831544844) (lf 12819292335) (lf 12819292335)) (node (lf 113643749955258445950812216) (lf 115454224252954) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 819749701120606252)) (node (node (lf 92919941079177) (lf 1098971778372239402) (lf 92919941079177) (lf 92919941079177)) (node (lf 1712335) (lf 9076473702282449567758) (lf 1712335) (lf 1712335)) (node (lf 3260675) (lf 9076870031144286797860) (lf 3260675) (lf 3260675)) (lf 7896026197850478526480)))) (node (node (node (node (lf 1335431) (lf 8855148807692109463576) (lf 1335431) (lf 1335431)) (node (lf 783720904639398026) (lf 1108000967859552338) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1728661) (lf 9076536752677232869390) (lf 1728661) (lf 1728661)) (node (lf 3277077) (lf 7748524314949199642662) (lf 3277077) (lf 3277077))) (node (node (lf 42333143932933) (lf 7896026205547059920926) (lf 42333143932933) (lf 42333143932933)) (node (lf 168228903354419) (lf 891787497707880456) (lf 168228903354419) (lf 168228903354419)) (node (lf 14967070879) (lf 9002749779680795328532) (lf 14967070879) (lf 14967070879)) (node (lf 3195219) (lf 945864780378947654) (lf 3195219) (lf 3195219))) (node (node (lf 6715326495144419672198) (lf 9372081032898448162936) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 67623924949019) (lf 639588116256112652) (lf 67623924949019) (lf 67623924949019)) (node (lf 16577896691) (lf 9076563778673043652630) (lf 16577896691) (lf 16577896691)) (lf 810737553325326360)) (node (node (lf 29140078370853) (lf 891801246972297238) (lf 29140078370853) (lf 29140078370853)) (node (lf 179226167328839) (lf 891789696731332620) (lf 179226167328839) (lf 179226167328839)) (node (lf 1144052860663513306) (lf 1126030756914511898) (lf 1144052860663513306) (lf 1144052860663513306)) (lf 1135006073083625524))) (node (node (node (lf 1543626759) (lf 9371909843336049639448) (lf 1543626759) (lf 1543626759)) (node (lf 12684992677) (lf 630578717978099720) (lf 12684992677) (lf 12684992677)) (node (lf 135804116164807) (lf 9076563774274997141518) (lf 135804116164807) (lf 135804116164807)) (node (lf 3473693) (lf 9076870032243798425638) (lf 3473693) (lf 3473693))) (node (node (lf 43433863667727) (lf 8043708244528061857822) (lf 43433863667727) (lf 43433863667727)) (node (lf 1098981675520925860) (lf 9224110701968642834440) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1990887) (lf 8781415872393642328084) (lf 1990887) (lf 1990887)) (node (lf 3260783) (lf 1099009158747635816) (lf 3260783) (lf 3260783))) (node (node (lf 32437673631771) (lf 1125988426656464904) (lf 32437673631771) (lf 32437673631771)) (node (lf 8389107771) (lf 666609717644263436) (lf 8389107771) (lf 8389107771)) (node (lf 16712114357) (lf 9076897045045469675542) (lf 16712114357) (lf 16712114357)) (lf 1116982328255512604)) (node (node (lf 30239724216359) (lf 141301337702426) (lf 30239724216359) (lf 30239724216359)) (node (lf 1785994) (lf 9224317869750525509644) (lf 1785994) (lf 1785994)) (node (lf 69827243729007) (lf 765702103586127908) (lf 69827243729007) (lf 69827243729007)) (lf 119857706909772))) (node (node (node (lf 7305658333200028598407) (lf 8043555121041219354652) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131404458746027) (lf 7748272096877392019464) (lf 131404458746027) (lf 131404458746027)) (node (lf 67626341195803) (lf 1071934784022577166) (lf 67626341195803) (lf 67626341195803)) (node (lf 3522857) (lf 9224263843047671382058) (lf 3522857) (lf 3522857))) (node (node (lf 9346855575561) (lf 7896026214343152943150) (lf 9346855575561) (lf 9346855575561)) (node (lf 135801968320663) (lf 9076563770976462258184) (lf 135801968320663) (lf 135801968320663)) (node (lf 8121032745) (lf 8781596016378737475604) (lf 8121032745) (lf 8121032745)) (lf 3506553)) (node (node (lf 85837127663781805736230924) (lf 1125988426924900364) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564735) (lf 945832893064888332) (lf 1564735) (lf 1564735)) (node (lf 136905775308983) (lf 1071947978161569818) (lf 136905775308983) (lf 136905775308983)) (lf 810740302842593320)) (node (node (lf 8486322021408760414342) (lf 1157518573862993958) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 16040714383) (lf 8781316789903305113614) (lf 16040714383) (lf 16040714383)) (node (lf 1056895) (lf 9076689887159191650340) (lf 1056895) (lf 1056895)) (lf 6346391609265000529936))) (node (node (node (lf 2885787659) (lf 9298140883638609985564) (lf 2885787659) (lf 2885787659)) (node (lf 3288702993) (lf 9002677715489687502856) (lf 3288702993) (lf 3288702993)) (node (lf 1810651) (lf 738671705165348884) (lf 1810651) (lf 1810651)) (node (lf 3506491) (lf 1071965570347876402) (lf 3506491) (lf 3506491))) (node (node (lf 1243008891927830532) (lf 9371909859828724056118) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 12416639129) (lf 9076743914961557405704) (lf 12416639129) (lf 12416639129)) (node (lf 140203907735759) (lf 9002749780780306956310) (lf 140203907735759) (lf 140203907735759)) (lf 3408255)) (node (node (lf 999887088878010510) (lf 738678859507204116) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 17114325167) (lf 6272640659568023879692) (lf 17114325167) (lf 17114325167)) (node (lf 1153058410315284664) (lf 135247849472026) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 810743601377476654)) (node (node (lf 101716168319113) (lf 115459526115378) (lf 101716168319113) (lf 101716168319113)) (node (lf 1712273) (lf 765690004797341710) (lf 1712273) (lf 1712273)) (node (lf 3350935) (lf 9224480012531250675748) (lf 3350935) (lf 3350935)) (lf 8855274904083629555728)))) (node (node (node (node (lf 89070240874630) (lf 6862972505321892069400) (lf 89070240874630) (lf 89070240874630)) (node (lf 26941055131685) (lf 137449758998632) (lf 26941055131685) (lf 26941055131685)) (node (lf 2007189) (lf 7305658328797149446158) (lf 2007189) (lf 2007189)) (node (lf 3293463) (lf 9076689888258703278118) (lf 3293463) (lf 3293463))) (node (node (lf 81000834017453136196747268) (lf 9371765731446508404766) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 33538661834789) (lf 1098953083653931016) (lf 33538661834789) (lf 33538661834789)) (node (lf 17114587343) (lf 747678905359712276) (lf 17114587343) (lf 17114587343)) (node (lf 3342675) (lf 1098987168515031110) (lf 3342675) (lf 3342675))) (node (node (lf 7896026205551489900678) (lf 725162012505718792) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 138001394393259) (lf 8781289767206029213708) (lf 138001394393259) (lf 138001394393259)) (node (lf 16577880275) (lf 82470351814678) (lf 16577880275) (lf 16577880275)) (lf 927831143637172248)) (node (node (lf 2751766533) (lf 1071945232067444758) (lf 2751766533) (lf 2751766533)) (node (lf 14430101703) (lf 1098955282677383180) (lf 14430101703) (lf 14430101703)) (node (lf 2072701) (lf 6272640672762163413028) (lf 2072701) (lf 2072701)) (lf 927841589735833654))) (node (node (node (lf 4764917767) (lf 6715326497336932417564) (lf 4764917767) (lf 4764917767)) (node (lf 26941189349415) (lf 8781280757807751200776) (lf 26941189349415) (lf 26941189349415)) (node (lf 122609976533143) (lf 78072305303566) (lf 122609976533143) (lf 122609976533143)) (node (lf 3440927) (lf 9224480013630762303526) (lf 3440927) (lf 3440927))) (node (node (lf 96216999387275) (lf 8855419026968287068190) (lf 96216999387275) (lf 96216999387275)) (node (lf 1499191) (lf 7748380183268449107976) (lf 1499191) (lf 1499191)) (node (lf 958569) (lf 891794094777843732) (lf 958569) (lf 958569)) (node (lf 3375473) (lf 1126035154961088616) (lf 3375473) (lf 3375473))) (node (node (lf 50029859659787) (lf 88520081489932) (lf 50029859659787) (lf 50029859659787)) (node (lf 8389107757) (lf 9224038646573628030988) (lf 8389107757) (lf 8389107757)) (node (lf 69827109511255) (lf 891802890870751258) (lf 69827109511255) (lf 69827109511255)) (lf 783715955963707422)) (node (node (lf 1324087979945549830) (lf 135250735710234) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 1495245659191222284) (lf 1125976880844701708) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 115457138711704186634616894) (lf 9224137738959569895460) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 1117010366271782998))) (node (node (node (lf 22541666230281) (lf 8043591149838238384156) (lf 22541666230281) (lf 22541666230281)) (node (lf 131403384938639) (lf 9076437670186895654920) (lf 131403384938639) (lf 131403384938639)) (node (lf 16846135515) (lf 9003083042754686468110) (lf 16846135515) (lf 16846135515)) (node (lf 3309867) (lf 9076743933653255077930) (lf 3309867) (lf 3309867))) (node (node (lf 7674566190327676371080) (lf 8855274920576303972398) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1107986675685179542) (lf 74773770420232) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 16913399980) (lf 9076870022348193775636) (lf 16913399980) (lf 16913399980)) (lf 3277179)) (node (node (lf 8117414157133615890572) (lf 738678859104550926) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4228309023) (lf 1107962482066145292) (lf 4228309023) (lf 4228309023)) (node (lf 140204310323383) (lf 891806189405683738) (lf 140204310323383) (lf 140204310323383)) (lf 927833893154439208)) (node (node (lf 22542605918217) (lf 91270270484518) (lf 22542605918217) (lf 22542605918217)) (node (lf 8781650092566125265038) (lf 675618011176157198) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2105599) (lf 9002956954059747770404) (lf 2105599) (lf 2105599)) (lf 8043492064049366286352))) (node (node (node (lf 9597722763) (lf 6862963501421172195358) (lf 9597722763) (lf 9597722763)) (node (lf 11879702697) (lf 6051207670890045292552) (lf 11879702697) (lf 11879702697)) (node (lf 1810589) (lf 81370839990292) (lf 1810589) (lf 1810589)) (node (lf 3440961) (lf 115455700910130) (lf 3440961) (lf 3440961))) (node (node (lf 10537345173) (lf 8043708259921224646714) (lf 10537345173) (lf 10537345173)) (node (lf 16711622837) (lf 1107960283043528712) (lf 16711622837) (lf 16711622837)) (node (lf 131407143362735) (lf 7748380190965030502422) (lf 131407143362735) (lf 131407143362735)) (lf 734173610343907344)) (node (node (lf 270367) (lf 88520618557460) (lf 270367) (lf 270367)) (node (lf 1564861) (lf 8781397853597086302220) (lf 1564861) (lf 1564861)) (node (lf 69827377979483) (lf 1098987168514752538) (lf 69827377979483) (lf 69827377979483)) (lf 927837191689322542)) (node (node (lf 828755251310133384) (lf 135247849472033) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 185823505596499) (lf 78072305106958) (lf 185823505596499) (lf 185823505596499)) (node (lf 3547567) (lf 765703203097755686) (lf 3547567) (lf 3547567)) (lf 9372080975723843518480)))) (node (node (node (node (lf 1409392645) (lf 7896026202248525037592) (lf 1409392645) (lf 1409392645)) (node (lf 11068316686594672459788) (lf 1126035157578367094) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 65426781003847) (lf 9076545759876487626766) (lf 65426781003847) (lf 65426781003847)) (node (lf 3424537) (lf 9002956955159259398182) (lf 3424537) (lf 3424537))) (node (node (lf 85771571798154) (lf 8043618172535514284062) (lf 85771571798154) (lf 85771571798154)) (node (lf 64324987412501) (lf 6272631650169745866760) (lf 64324987412501) (lf 64324987412501)) (node (lf 1827037) (lf 8781397857995132813332) (lf 1827037) (lf 1827037)) (node (lf 3408225) (lf 9076897071433748742214) (lf 3408225) (lf 3408225))) (node (node (lf 84626873552489231146975240) (lf 747686057956655112) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 137451705696443) (lf 5534689831825006821388) (lf 137451705696443) (lf 137451705696443)) (node (lf 8389599349) (lf 9002902903167637831702) (lf 8389599349) (lf 8389599349)) (lf 734173611149213724)) (node (node (lf 3557072901) (lf 1107967980363235350) (lf 3557072901) (lf 3557072901)) (node (lf 1035945575865442438) (lf 8781541968785162420236) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 114852675792889672658288700) (lf 747687705076613156) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 1116992774085738550))) (node (node (node (lf 11208302727) (lf 8043492070646436053020) (lf 11208302727) (lf 11208302727)) (node (lf 61026049810447) (lf 5460875831733246869512) (lf 61026049810447) (lf 61026049810447)) (node (lf 1108007568553951382) (lf 1125977980355887118) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3178789) (lf 1071950177184923690) (lf 3178789) (lf 3178789))) (node (node (lf 113811198828687) (lf 9372080983420424912926) (lf 113811198828687) (lf 113811198828687)) (node (lf 65424633258007) (lf 9076545756577952743432) (lf 65424633258007) (lf 65424633258007)) (node (lf 16040911047) (lf 1098959680723894292) (lf 16040911047) (lf 16040911047)) (lf 3539313)) (node (node (lf 10404368998033204142090) (lf 88520081686540) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 12685107357) (lf 675616913275142156) (lf 12685107357) (lf 12685107357)) (node (lf 1684412239320891446) (lf 1098968476816801818) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 927831144039825438)) (node (node (lf 100616656707719) (lf 891802896977936420) (lf 100616656707719) (lf 100616656707719)) (node (lf 16040730831) (lf 9224470992137856385036) (lf 16040730831) (lf 16040730831)) (node (lf 140204578889951) (lf 1071946878650040356) (lf 140204578889951) (lf 140204578889951)) (lf 1144052854756982908))) (node (node (node (lf 9731907719) (lf 8043618171436002656284) (lf 9731907719) (lf 9731907719)) (node (lf 8781505959783715651726) (lf 6051198663690790535176) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16846119123) (lf 9224470993237368012814) (lf 16846119123) (lf 16846119123)) (node (lf 3227955) (lf 1107978974741200938) (lf 3227955) (lf 3227955))) (node (node (lf 10134659219) (lf 9372080992216517935150) (lf 10134659219) (lf 10134659219)) (node (lf 3825655861) (lf 1125974681821003784) (lf 3825655861) (lf 3825655861)) (node (lf 69826572574799) (lf 1125982378402201622) (lf 69826572574799) (lf 69826572574799)) (lf 3391869)) (node (node (lf 52228882915343) (lf 891801246435426318) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341855) (lf 738667308058443788) (lf 8523341855) (lf 8523341855)) (node (lf 9150697582724241866934) (lf 1098971775351734298) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 1116985077504344104)) (node (node (lf 57727112224777) (lf 93469293297706) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436465169) (lf 7305586271203111387150) (lf 5436465169) (lf 5436465169)) (node (lf 3162371) (lf 1098968476817358884) (lf 3162371) (lf 3162371)) (lf 6715398548333900709904))) (node (node (node (lf 1171595) (lf 6862972508620426952734) (lf 1171595) (lf 1171595)) (node (lf 11879686289) (lf 7305586267904576503816) (lf 11879686289) (lf 11879686289)) (node (lf 6376087583) (lf 1125981278890573844) (lf 6376087583) (lf 6376087583)) (node (lf 3547567) (lf 130849266532402) (lf 3547567) (lf 3547567))) (node (node (lf 1237015) (lf 9150566947541339553850) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 9224470989938833129480) (lf 1531963) (lf 1531963)) (node (lf 1144045712428351662) (lf 9076545764274534137878) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 819744752043212816)) (node (node (lf 1319071) (lf 1098966829697499156) (lf 1319071) (lf 1319071)) (node (lf 1548473) (lf 765688905822715916) (lf 1548473) (lf 1548473)) (node (lf 1702429936701104218) (lf 1071972167417741338) (lf 1702429936701104218) (lf 1702429936701104218)) (lf 1135002774548742190)) (node (node (lf 32438747504683) (lf 108862456528966) (lf 32438747504683) (lf 32438747504683)) (node (lf 16309215443) (lf 6125057700878335901710) (lf 16309215443) (lf 16309215443)) (node (lf 3178765) (lf 9224137740059081523238) (lf 3178765) (lf 3178765)) (lf 8043483061248158040088))))) (node (node (node (node (node (lf 141837671120900) (lf 7600770210677578252312) (lf 141837671120900) (lf 141837671120900)) (node (lf 1342104577880973322) (lf 115459526295634) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 1089990970954113170) (lf 738668411193950222) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 3457297) (lf 1098969576328544294) (lf 3457297) (lf 3457297))) (node (node (lf 24740957921293) (lf 8043591150937750011934) (lf 24740957921293) (lf 24740957921293)) (node (lf 32439284441139) (lf 747672307484540936) (lf 32439284441139) (lf 32439284441139)) (node (lf 14967070935) (lf 7748371182666264117268) (lf 14967070935) (lf 14967070935)) (node (lf 3342663) (lf 1108016358136594482) (lf 3342663) (lf 3342663))) (node (node (lf 47832447049751) (lf 9298276008120105762874) (lf 47832447049751) (lf 47832447049751)) (node (lf 67624193450027) (lf 6051171644292049518604) (lf 67624193450027) (lf 67624193450027)) (node (lf 16175194321) (lf 765694407004733462) (lf 16175194321) (lf 16175194321)) (lf 756694357796782104)) (node (node (lf 1368227) (lf 747686058896179222) (lf 1368227) (lf 1368227)) (node (lf 1450145) (lf 9002776796880513089548) (lf 1450145) (lf 1450145)) (node (lf 139105067229371) (lf 135247849914394) (lf 139105067229371) (lf 139105067229371)) (lf 963869287243235380))) (node (node (node (lf 1543577607) (lf 9297996766251510611992) (lf 1543577607) (lf 1543577607)) (node (lf 11611234445) (lf 6051162634893771505672) (lf 11611234445) (lf 11611234445)) (node (lf 122609976631495) (lf 765690008958222350) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293467) (lf 1107976775717945382) (lf 3293467) (lf 3293467))) (node (node (lf 25840603766799) (lf 963857187447865374) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702859460773) (lf 8781388844198808289288) (lf 134702859460773) (lf 134702859460773)) (node (lf 1810593) (lf 7305676346494193844244) (lf 1810593) (lf 1810593)) (node (lf 3539297) (lf 1126015363751673938) (lf 3539297) (lf 3539297))) (node (node (lf 828750302635278484) (lf 1071945231127920648) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 4094124085) (lf 666609714020384780) (lf 4094124085) (lf 4094124085)) (node (lf 16443662517) (lf 1098960780235964438) (lf 16443662517) (lf 16443662517)) (lf 89620667269148)) (node (node (lf 98967322140834) (lf 10804936730) (lf 98967322140834) (lf 98967322140834)) (node (lf 1786062) (lf 8781596011980690964492) (lf 1786062) (lf 1786062)) (node (lf 16980549821) (lf 765702099962249252) (lf 16980549821) (lf 16980549821)) (lf 1116994973108994106))) (node (node (node (lf 11208417415) (lf 8043537106642709839900) (lf 11208417415) (lf 11208417415)) (node (lf 105015105904807) (lf 6272532570977943535624) (lf 105015105904807) (lf 105015105904807)) (node (lf 8120901657) (lf 945833994053369870) (lf 8120901657) (lf 8120901657)) (node (lf 3260711) (lf 891806191687614506) (lf 3260711) (lf 3260711))) (node (node (lf 7600842271574581174406) (lf 837764093791649836) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 135802102669479) (lf 765686710423339016) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108016365720617126) (lf 9076689878363098628116) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3424633)) (node (node (lf 51129237069837) (lf 1071945231396356108) (lf 51129237069837) (lf 51129237069837)) (node (lf 12684992669) (lf 765688905285713932) (lf 12684992669) (lf 12684992669)) (node (lf 140204444672183) (lf 891803990382395418) (lf 140204444672183) (lf 140204444672183)) (lf 1134996726899245086)) (node (node (lf 6715398561535624495238) (lf 1125990077601628196) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13893165199) (lf 666610813532012558) (lf 13893165199) (lf 13893165199)) (node (lf 9445881521099733975230) (lf 891802893152731172) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 6862891436130552741904))) (node (node (node (lf 1138699) (lf 981870486714155036) (lf 1138699) (lf 1138699)) (node (lf 3288719377) (lf 7748299118475156291592) (lf 3288719377) (lf 3288719377)) (node (lf 8389369933) (lf 8781325800401094754324) (lf 8389369933) (lf 8389369933)) (node (lf 3424567) (lf 9224480015829785559082) (lf 3424567) (lf 3424567))) (node (node (lf 29139004497941) (lf 9371783759039157452854) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120639513) (lf 9076689871766028861448) (lf 8120639513) (lf 8120639513)) (node (lf 140203907735783) (lf 7748371183765775745046) (lf 140203907735783) (lf 140203907735783)) (lf 3539325)) (node (node (lf 105014031999119) (lf 1107974028549603342) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819292319) (lf 9002749775282748817420) (lf 12819292319) (lf 12819292319)) (node (lf 113643749955257345633878072) (lf 6979731482) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 927836092177694764)) (node (node (lf 97318121824393) (lf 1107978977626996778) (lf 97318121824393) (lf 97318121824393)) (node (lf 16174948559) (lf 9224047654872394416142) (lf 16174948559) (lf 16174948559)) (node (lf 3293443) (lf 9224443983734231646244) (lf 3293443) (lf 3293443)) (lf 837748700628860944)))) (node (node (node (node (lf 1204363) (lf 9371657641756916432920) (lf 1204363) (lf 1204363)) (node (lf 837764100167843978) (lf 130852689133672) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 16443400341) (lf 9224110705267177717774) (lf 16443400341) (lf 16443400341)) (node (lf 3293461) (lf 891803992664358950) (lf 3293461) (lf 3293461))) (node (node (lf 42334217805837) (lf 8043600158137004769310) (lf 42334217805837) (lf 42334217805837)) (node (lf 168229171789875) (lf 945830694041632776) (lf 168229171789875) (lf 168229171789875)) (node (lf 14967038159) (lf 9076536755975767752724) (lf 14967038159) (lf 14967038159)) (node (lf 3227987) (lf 9002956972751445442630) (lf 3227987) (lf 3227987))) (node (node (lf 7895918115861830975622) (lf 10805583898) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 67623924883483) (lf 7305550241306580729868) (lf 67623924883483) (lf 67623924883483)) (node (lf 16846332147) (lf 9224137731262988501014) (lf 16846332147) (lf 16846332147)) (lf 819744752580083736)) (node (node (lf 3020234789) (lf 945844442500841494) (lf 3020234789) (lf 3020234789)) (node (lf 179225630400518) (lf 945832893065084940) (lf 179225630400518) (lf 179225630400518)) (node (lf 1144052860663513274) (lf 1108019656671526938) (lf 1144052860663513274) (lf 1144052860663513274)) (lf 1144013272338382900))) (node (node (node (lf 2617368583) (lf 9372080980121890029592) (lf 2617368583) (lf 2617368583)) (node (lf 11611185293) (lf 7305541231908302716936) (lf 11611185293) (lf 11611185293)) (node (lf 118211661586583) (lf 9224137726864941989902) (lf 118211661586583) (lf 118211661586583)) (node (lf 3490077) (lf 9224443984833743274022) (lf 3490077) (lf 3490077))) (node (node (lf 81604190059559036492267526) (lf 8043744273325080887326) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1098981675520925844) (lf 6272640657369000624136) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1892515) (lf 9002776801278559600660) (lf 1892515) (lf 1892515)) (node (lf 3285391) (lf 1126030756914511976) (lf 3285391) (lf 3285391))) (node (node (lf 50029859676187) (lf 725157614727577612) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094074925) (lf 8781316788803793485836) (lf 4094074925) (lf 4094074925)) (node (lf 16980549813) (lf 747687700647411738) (lf 16980549813) (lf 16980549813)) (lf 1144003926019784732)) (node (node (lf 30239321546759) (lf 10805379098) (lf 30239321546759) (lf 30239321546759)) (node (lf 14631420042) (lf 1071933684510949388) (lf 14631420042) (lf 14631420042)) (node (lf 69827243728991) (lf 8781415881189735350308) (lf 69827243728991) (lf 69827243728991)) (lf 963883580894396494))) (node (node (node (lf 1122313) (lf 9371720694350722990108) (lf 1122313) (lf 1122313)) (node (lf 131403384971407) (lf 639585920856735752) (lf 131403384971407) (lf 131403384971407)) (node (lf 67626072694811) (lf 1098956382189453326) (lf 67626072694811) (lf 67626072694811)) (node (lf 3195179) (lf 945849387216158762) (lf 3195179) (lf 3195179))) (node (node (lf 82209907429036952849072140) (lf 9371765740242601426990) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 855785096552431766) (lf 9224137723566407106568) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 66528037642281) (lf 9002956945263654748180) (lf 66528037642281) (lf 66528037642281)) (lf 3187075)) (node (node (lf 846764701413179532) (lf 725160913396727822) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 4228341815) (lf 76972793479180) (lf 4228341815) (lf 4228341815)) (node (lf 140204310421719) (lf 1098969576328445978) (lf 140204310421719) (lf 140204310421719)) (lf 819747502097350696)) (node (node (lf 8486322024707295297670) (lf 91270270042150) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131406606491847) (lf 9002677718788222386190) (lf 131406606491847) (lf 131406606491847)) (node (lf 1056893) (lf 9224263839749136498724) (lf 1056893) (lf 1056893)) (lf 6862900443329807499280))) (node (node (node (lf 1812062219) (lf 9371927859933582409756) (lf 1812062219) (lf 1812062219)) (node (lf 7583703081) (lf 9076464691784659927048) (lf 7583703081) (lf 7583703081)) (node (lf 16980353243) (lf 765693303332225044) (lf 16980353243) (lf 16980353243)) (node (lf 3350935) (lf 1098987168514752562) (lf 3350935) (lf 3350935))) (node (node (lf 1243022086067363844) (lf 981886979388571706) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 16711622839) (lf 9224317867551502254088) (lf 16711622839) (lf 16711622839)) (node (lf 140203907735727) (lf 9076536757075279380502) (lf 140203907735727) (lf 140203907735727)) (lf 3441023)) (node (node (lf 999903581619609742) (lf 747686058761961492) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 17114325151) (lf 747674507313201164) (lf 17114325151) (lf 17114325151)) (node (lf 140754200477880) (lf 137447141163034) (lf 140754200477880) (lf 140754200477880)) (lf 819750800632234030)) (node (node (lf 6789194545579406164104) (lf 10805379122) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 16174948497) (lf 78068681228302) (lf 16174948497) (lf 16174948497)) (node (lf 3449251) (lf 765703199473877030) (lf 3449251) (lf 3449251)) (lf 9297996761853464100880)))) (node (node (node (node (lf 872488965) (lf 7895990173451506008088) (lf 872488965) (lf 872488965)) (node (lf 33538124898341) (lf 1108016361022341230) (lf 33538124898341) (lf 33538124898341)) (node (lf 134155184259220) (lf 7748380186566983991310) (lf 134155184259220) (lf 134155184259220)) (node (lf 3326231) (lf 9224263840848648126502) (lf 3326231) (lf 3326231))) (node (node (lf 95117487743115) (lf 837756397210255390) (lf 95117487743115) (lf 95117487743115)) (node (lf 64325524299827) (lf 1107960283042889736) (lf 64325524299827) (lf 64325524299827)) (node (lf 14966972575) (lf 7305658332095684329492) (lf 14966972575) (lf 14966972575)) (node (lf 3424599) (lf 1107994367903989830) (lf 3424599) (lf 3424599))) (node (node (lf 7896026205551422750854) (lf 88519813054472) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 138001528610987) (lf 9002650696090946486284) (lf 138001528610987) (lf 138001528610987)) (node (lf 16846315731) (lf 1098960780235522070) (lf 16846315731) (lf 16846315731)) (lf 963859940656201752)) (node (node (lf 29140078338053) (lf 1098966829831716886) (lf 29140078338053) (lf 29140078338053)) (node (lf 15503843527) (lf 1107962482066341900) (lf 15503843527) (lf 15503843527)) (node (lf 68727732084797) (lf 747687701452734500) (lf 68727732084797) (lf 68727732084797)) (lf 963870386754863158))) (node (node (node (lf 4765048839) (lf 6862900449926877265948) (lf 4765048839) (lf 4765048839)) (node (lf 26941189349391) (lf 9002641686692668473352) (lf 26941189349391) (lf 26941189349391)) (node (lf 135804116066455) (lf 1071934784022134798) (lf 135804116066455) (lf 135804116066455)) (node (lf 3473695) (lf 891806189405749290) (lf 3473695) (lf 3473695))) (node (node (lf 113809185431687) (lf 9150566932148176764958) (lf 113809185431687) (lf 113809185431687)) (node (lf 31339772796967) (lf 747672311913824264) (lf 31339772796967) (lf 31339772796967)) (node (lf 860197) (lf 945837291111596052) (lf 860197) (lf 860197)) (node (lf 3457393) (lf 9076897093423981297774) (lf 3457393) (lf 3457393))) (node (node (lf 50031738740763) (lf 738678858970333196) (lf 50031738740763) (lf 50031738740763)) (node (lf 8389107741) (lf 6051207673089068548108) (lf 8389107741) (lf 8389107741)) (node (lf 69827109511223) (lf 945846087204503578) (lf 69827109511223) (lf 69827109511223)) (lf 810737553727979550)) (node (node (lf 1324087980348203014) (lf 137449758998554) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1695823) (lf 9076870017950147264524) (lf 1695823) (lf 1695823)) (node (lf 115457138711704186097745982) (lf 891802890870865956) (lf 115457138711704186097745982) (lf 115457138711704186097745982)) (lf 1135024764781297750))) (node (node (node (lf 9739988966106397196292) (lf 6863008536317934354460) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7010555477762724118670) (lf 9224011622776840503304) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14967070931) (lf 9076870019049658892302) (lf 14967070931) (lf 14967070931)) (node (lf 3326251) (lf 9224317886243199926314) (lf 3326251) (lf 3326251))) (node (node (lf 7674638256168252850316) (lf 9150422825756193669166) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9076653869361651826838) (lf 1071931485487251464) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1966252) (lf 738672804676976662) (lf 1966252) (lf 1966252)) (lf 3309947)) (node (node (lf 1302559) (lf 747686058359308302) (lf 1302559) (lf 1302559)) (node (lf 8523341879) (lf 1125976880844062732) (lf 8523341879) (lf 8523341879)) (node (lf 135805189939383) (lf 945849385739436058) (lf 135805189939383) (lf 135805189939383)) (lf 963862690173468712)) (node (node (lf 57727112241189) (lf 1071947981584711718) (lf 57727112241189) (lf 57727112241189)) (node (lf 1712209) (lf 6124994650483552600078) (lf 1712209) (lf 1712209)) (node (lf 2105597) (lf 9076743930354720194596) (lf 2105597) (lf 2105597)) (lf 6420241635954756255760))) (node (node (node (lf 11476770955) (lf 774706002426953758) (lf 11476770955) (lf 11476770955)) (node (lf 11879702673) (lf 6124994647185017716744) (lf 11879702673) (lf 11879702673)) (node (lf 16980353181) (lf 1071938082556821524) (lf 16980353181) (lf 16980353181)) (node (lf 3473729) (lf 1071972167417741362) (lf 3473729) (lf 3473729))) (node (node (lf 12147957909) (lf 9298086856935755857978) (lf 12147957909) (lf 12147957909)) (node (lf 12416524441) (lf 9003083039456151584776) (lf 12416524441) (lf 12416524441)) (node (lf 140203773255855) (lf 747680008495218710) (lf 140203773255855) (lf 140203773255855)) (lf 756694357259911184)) (node (node (lf 270365) (lf 891801246838079508) (lf 270365) (lf 270365)) (node (lf 1564857) (lf 9002758782482003574796) (lf 1564857) (lf 1564857)) (node (lf 69827377979451) (lf 1107994367903711258) (lf 69827377979451) (lf 69827377979451)) (lf 963865988708352046)) (node (node (lf 828759099802173576) (lf 135250735710258) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 22683500627) (lf 1098956382188814350) (lf 22683500627) (lf 22683500627)) (node (lf 3178761) (lf 8781415882289246978086) (lf 3178761) (lf 3178761)) (lf 6715317487938654404632)))) (node (node (node (node (lf 2483134469) (lf 8855256894083166552088) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292645) (lf 5239505895649074839560) (lf 97318390292645) (lf 97318390292645)) (node (lf 47834326425623) (lf 9224119712466432475150) (lf 47834326425623) (lf 47834326425623)) (node (lf 3490073) (lf 9076743931454231822374) (lf 3490073) (lf 3490073))) (node (node (lf 94567664820362) (lf 8855274911780210950174) (lf 94567664820362) (lf 94567664820362)) (node (lf 64324987297813) (lf 738665109035188232) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827025) (lf 9002758786880050085908) (lf 1827025) (lf 1827025)) (node (lf 3440993) (lf 9224471024023693590598) (lf 3440993) (lf 3440993))) (node (node (lf 84628054252200188107210772) (lf 88519813251080) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1126004373065261226) (lf 666609712409772044) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 8121131061) (lf 945838392099880982) (lf 8121131061) (lf 8121131061)) (lf 774708756574732316)) (node (node (lf 10773132750418941878276) (lf 1125988427595989014) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1712327) (lf 9002902897670079692812) (lf 1712327) (lf 1712327)) (node (lf 14020102025498824769596) (lf 8781397866791225835556) (lf 14020102025498824769596) (lf 14020102025498824769596)) (lf 1135007172595253302))) (node (node (node (lf 13355786375) (lf 8855148809891132719132) (lf 13355786375) (lf 13355786375)) (node (lf 61026049777679) (lf 5534662808028219293704) (lf 61026049777679) (lf 61026049777679)) (node (lf 1108003719927611542) (lf 7748524301755060109326) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3309861) (lf 1098971775351799850) (lf 3309861) (lf 3309861))) (node (node (lf 6420178585566483398790) (lf 6862999535715749363752) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 65424633159703) (lf 9224119709167897591816) (lf 65424633159703) (lf 65424633159703)) (node (lf 16040911015) (lf 1107966880112853012) (lf 16040911015) (lf 16040911015)) (lf 3211639)) (node (node (lf 10404369013426366930954) (lf 891801246301208588) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 16980091067) (lf 7305586270103599759372) (lf 16980091067) (lf 16980091067)) (node (lf 1684415537855774774) (lf 1107975676205760538) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 963859941058854942)) (node (node (lf 127005875314855) (lf 945846092506480676) (lf 127005875314855) (lf 127005875314855)) (node (lf 14027448463) (lf 666610811921399822) (lf 14027448463) (lf 14027448463)) (node (lf 140204578824415) (lf 1098968476816916516) (lf 140204578824415) (lf 140204578824415)) (lf 6715299469142098378768))) (node (node (node (lf 92919001391241) (lf 8855274910680699322396) (lf 92919001391241) (lf 92919001391241)) (node (lf 8781505959783715618958) (lf 6124985639985762959368) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1126021967399051474) (lf 6051207677487115059220) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3277107) (lf 1125993373519118378) (lf 3277107) (lf 3277107))) (node (node (lf 14161191059) (lf 8043618184630142189620) (lf 14161191059) (lf 14161191059)) (node (lf 3825655833) (lf 7748524298456525225992) (lf 3825655833) (lf 3825655833)) (node (lf 69826572574767) (lf 6125057705276382412822) (lf 69826572574767) (lf 69826572574767)) (lf 3416479)) (node (node (lf 52231030431771) (lf 945844441963970574) (lf 52231030431771) (lf 52231030431771)) (node (lf 12819325111) (lf 7305649320498383061004) (lf 12819325111) (lf 12819325111)) (node (lf 9372063017957162926262) (lf 1107978974740693018) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 1134999476013858856)) (node (node (lf 89464347826477860678565896) (lf 891806195512819754) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 7583965261) (lf 675618016410648590) (lf 7583965261) (lf 7583965261)) (node (lf 3195139) (lf 1107975676206317604) (lf 3195139) (lf 3195139)) (lf 783705505100316688))) (node (node (node (lf 1400971) (lf 7895990176750040891422) (lf 1400971) (lf 1400971)) (node (lf 16174686381) (lf 675614717875765256) (lf 16174686381) (lf 16174686381)) (node (lf 8523604055) (lf 6125057704176870785044) (lf 8523604055) (lf 8523604055)) (node (lf 3211591) (lf 134148204068914) (lf 3211591) (lf 3211591))) (node (node (lf 30238650343447) (lf 9298140900131284402234) (lf 30238650343447) (lf 30238650343447)) (node (lf 33539064422427) (lf 9224479997138087886856) (lf 33539064422427) (lf 33539064422427)) (node (lf 1974385) (lf 9224119716864478986262) (lf 1974385) (lf 1974385)) (lf 837759150552727568)) (node (node (lf 1319069) (lf 1107974028952256532) (lf 1319069) (lf 1319069)) (node (lf 1548465) (lf 7305676342096147333132) (lf 1548465) (lf 1548465)) (node (lf 1702428837122097210) (lf 1098993765584617498) (lf 1702428837122097210) (lf 1702428837122097210)) (lf 1144009973803499566)) (node (node (lf 10994520702001000833034) (lf 1071965573770756166) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 16309248211) (lf 6272631653468280750094) (lf 16309248211) (lf 16309248211)) (node (lf 3244301) (lf 891803990382493734) (lf 3244301) (lf 3244301)) (lf 6198817661073102192664))))))
set_option maxRecDepth 524288 in
private def p26024 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3d1206dc18301b503560c180d481b3060c06c414f82fe053a0a9c17f02a505c60be817084170624105450b8bb6142a095c1810255049e0c08126838f061c0e341cb830e072a2b8c5d90ae107360c381cc839f061c0e741c9830e07222e5c5d50b9515be2ec856e8adb17642b6456b8bb215aa0d2c1850349068e0c281a2835306140d4416f82fa05ba107c189041d08460c48210841b062410645c98baa17222e3c5d50b8d16a62eb85a89f7701dc7dd428583060a12079c47101e53f6e03f83ae9eeb00ec7ba46a78522197c102467b86e6126c353867a8ce319c41b9467d86e619f433d4f378522081c32fcf370cbd0f4e25e83d3008a0e727ecc07501a6027a7ebc44907f13f5606980be84c308fc11e8df084b7096c1bc82609edb06247b64fd38a2212ca325c0370c953f4603d8249008603227e7c51509653e160c4807b1f093f3628b84b29f7706247dd48f3913623cc05487e88bcb17940034fcb808e045a7e4c1890492010c0e74553821a154c0874fc7819a02c2302c6990c093f1621183929f87113c1fd45e38bc6001a7e0c03d00293efe0ed81b49f7b117418e46c38d5e1b0a36ac6af0da93eee113820e9f730e4c7dbcec70c9d3ed61e383aa9f6700dc7818ebc8d571b043554ef580d63bd27d8c3b7075d3ebe26581b29f5b113c1fc4fab836e179e00385e70c913c2601b8f089f5308cc2f04fa7843208127d2c41f006a3e827d1c5810da60fea32bc6570b0219bc36c4fa1872619fe003867f0da2177a7b0c6d11ec117b62f681b69f3f16b427246a98da21aa2784cf09036d3e7620c839291cb238c2ba88e49f370c642c748f18aea15ec4784f998a4612ca06bc27d01ad3e5e24585ca9f2b3b0c100428587de0a1406c45038ba6140a7c9c3ed01ad3e4629784730b5105560bf81549f1f045c088803b05e604aa7a8c48f1ea13e3602080be9adf04dc2bc82871add3e2e2228101023d3e2614d829f19693e1e03c83a88c97192c0da4f85849208427c1c07d00293e0603b80148c131a9430440cf84e20f8c06743b38dbe1a241d9442f885e043a7a1c6e50c5f1a943174f238a1a12ca437c1871e852116791886f10ca04dc4224f239f02229409789008c770f1c1d745f58bea18ea282cf230a093e06098812d1175213e18782048fb712f427c47cb909e1f2c04787da909f0224045884e9edb00e47b64f7f80fe00527b8c3d507551876364861c8ceb19d41b946eb80f20052332c6eb0cc9187e352861e8c0f01f47b845f18be2181a318c6eb0c613df601c83a48d7f14fc32d86d10d7d3dee0f281a69ef30fdc771828c9eef06d43238ed905193dd609180dd02253dce0c381f0834f06140d3462b8c561b7c30d46b78be21ada7b8c043002919362fa864c9edf09c41f185048d8b0cdc23585670b3e1b1436ec6df0db93db603d80149ed70fec348c0070d221abc2f24f69897613e2783c4bd07391b3e328868e8c83016432085f78d9e17da325c64b1e0e0e427a4c2b90bc11a6e2ea849509550d0e13d8f4882a3126c2da86e90d3503ce1a1817f01e605427afc17f08e23d7a7b3c33d1ecb05fc0a84ebb87060ddc75d4f638a1e12ca7b0c67f07213d7e24484aa9e3f08e478f4f5d9d863c5a7adc3e5091211b425544a18942128c1c446738ce60dca7acc48907593d4e7a983728abf06140c381ee82db05f40b64399873200522adc55b095a157a7abc2b919413d5628985588d8f0c2c14846a78bea1a9a2f7c5ef0d8d1a8e03b8227013d17ce2f986a309353d4e33886e98dd61ba27a8c3e50955184636886109e9f0fe47a6c1411e971a3c311c6c10c4527262f8868b0769271e4e389c907113d260d081f89e8f144c2594f4583420d041564f43898a12ca7a0c415055904960c0812482d705f40b54f3f897e094c2e084fc92e325bc4b883888fff05f40c087fe939b272c4e683889e7b0d7c18c4f3b830a0a840f181a69e7304a407d4ef79dee184279bc6af0ca504a60c081289e6b05f41b1816a9e670f141d54f318166180c3404f2f897a12ca796c6450c071b043014f2b897612ca794c5bb09761582334c6eb0cd116e62e684830b713c9e2e685b89e4b1b7c3154f2386e61adc35c86768da71a3c36086d29e4301e404e4f1f9e2e3c7676a864e9e37191c309c6af0c253c662278efe9e073c0c1c746858d321a122f6c64b07f617b434a4f1780e23c5611c82069e2700e40604f11803a3b5e77a80071dae188a787c5ed0cad3c3632a85e9800e179e2f485e69e1717b43254f098c960e4c783c5ed0d0d180636886008bc317840db4f05871e06cc781c6850d321922780cef907253bfe20e8efd87263bee1fd8ef98cfe3bde368868c8c430aec148460b8c421b3c3054ef5828604fa779c03b00293bc61478ee307f11a4e34c86929ddf1abc3484eed806e06d2775c23b04053ba62ed85d709a53b9e0c484b29dcb0fec1488ee38d261a643304ee1805e08fc0db46438286007407845e18c86178432d82909dbf06dc76ecec10cb518f6367863c9db70a6c14745fd8d9e17f276cc6af0cbd3b5e36085e29dab3b040d94ed380ea011400a4ed186120a42767c04100293b3603a803900293b2e03a80149d9319541034ec78da219fa328c6c10ca13b1611d8ebf036e3b0e3278ec18da2190a75fc0730476081a75ec037036d3aee0c3818904ad) (q (ReplayFast.packedGroup 6 0x8bc0d440c5818a0024063510388e2055206bc06507da035a3e1c7d301fe1f0a880c2e9034d05c624c8170a1ff00ec08b50fd805e009455950fb88e2117a87cc22d04520c8287bd01f09a6135c1cf84730a4608b419185a9078616141d34fb580fa3ed287ac27921951b0602184bf0d8143ce2618f46a1e30f341d550ef808e0b240e750ed883e0fda875c4bf007a079482890430da2069c12990e3128543a61f680d8a1cf0fa424483d4a1cb08bc04f46818d020e3a871c03d21c20bcc0d350e19e8a019286fc22509ad437603f90bd21b712ac1d650d981ba421286bc22509b14356249902ea1a708cc10650d18012433e107820d034a06a4866833906c209d419050cd83520bc40d241ed83da069a865c3eb0a1543260f28340a18f010c25f8255039d0d060d28341034d4316025839ca187088c860c1a9217f0d1426c50bd80fe0eaa81bc495206d42ee01e81e9038d40c62629030a173046c02d50b788ba3ff285ac21106760832859c24b041942c603f84c5009641540e5820d06be0bac13d50af842209ec10650ad892e126427e427b84f60cec19050ab87d60e92850c043214142a64c28915214b060c0c0803d2149429e4b48143130525be4d1814312dd42960f28064a147060c0be90a1849202fa08ac4c10229427e34a83f6a13b01c42ef509b937612dc4f75099868a175a84bc3e709e209e42855095849612fc1088009039d424e08583930c2e1a1a848c119056a044a847c45d0759423615c908b8bce06d2832c3471ec9035606d80d504ee4192844c2f90ae1421e0738445023d42160c2801489d712cc275850a822b012421b839c8223044400581149ebf144c7954f5b84964122774c0a1013a09f406c49439dd2250a229cee908a53d467748f5089573ba47ad43899dd23d7a191cee909550c86774838885670c841ba832285630acc1be82b0871b10741c650838a1609e4110c22104194206774820d0396073c11082eb071141fe0ac82bd111941f6018838e9f6311247d8506ba0d622e27c0c12f10c5236e7f082008c0f061c30348d991b2236c2ba88d2907707440d3483583123e020a8c48506ba05423fdc83b01fe1fea3fbc83502021fda83dc5171dcd41e62898ee6a0ef1ba42db507590ce22a409688ee90f30abc0d44875906221e4098887491230ae44485073861e081a838c87111820404408506f85720a32836c43705a141ae47f812d10d941a61858f36a0cf01dc04f506580f60832831c04b0399418677783f8a0bf11241d3505d808e072a82dc5ad1f45181630280b29137226c4448103100941662ba88a4a0af01fc107505580fe0842829c1d7036541460f281a4a01b0744806504f82b202ca32bc657040d41360eb900aa09708fc01781b2a093089c03b820ca08f1b742f548e1855a0a6c47048918066178240fc81f0202224235cc0690d71411603686a68bf717ec343504383ca40fa820c079075540fe01e81caa07b01b4101503b80da0c2c3535039805640aa81bc4f70b9540d623a833d02a540ce05e902ea063012c0e7502f86d605ba816c06305ee04aa815c67f071d40a61b282ed05a1409e06480c104ee036a812c029006629f2362c2330d89408e0d281a704260a4c7ff4fef86123fba4c9c99313220e2203acb4500ea2faa339c6dd0ce540867868204a03f0614259501d857a0a427f0c2131fc1406e2f286250279250e1a08273071125064a18941071126b64d689ab071140667868202a02f0aec0d8501585760a32809c69f051940461d081f6a01f069c0d2829304260a3432f8202a01b0a4c0d3500b806606d27c9c0291f2540267a985b6a00f0a8c0d35005950e0c245584ffb80563fea801ced90bc940062c8858f06d217527ffc20505b3197c14742d585b20ddc16a445986121882229c45308b212aa7fec517080d3fee0128c028c0b181432a4ff98d220fda7fbc2e70cf53fd611e82029fe700ac53b4ff18c22042a7f7c2bb1e6d3fb631c83729fd718e43364fe9847200bc0db4fe785da043a7f2c01d0bd13f8e11c82029fc307440d24fdf83a207327eec3911df20fda7e2c0250bd13e5e2f4866105193e4e00c85de9f230bac1694f8b897e061c7b14f6f8546078c0d346df854a06a2368c4bf048a07840e546c9806a0e42362c2b5039d1b0612a81ca8d73009406680170bc617fc04946af86121a82352c4bd0d311a86102828f0d3f084c14981a88d3b3d840bd4699830a3d8a24dc5010d6e126a34bc5cf0d8919be01a8fc48acf05e47c541778ba2159a0a5c177029505260bb8148829b05dc0a645b58b9a16d22dbc5cd0b6d16ce2e685b28acb17442b2459b8b9e166a08fc179023d04760bc811c824305e4090459d8b9e16722cfc5cf0b3d16662e785988a03174c28046398d4a18e22efc66f0bbd198e33786628c2f19bc30b45fb8cde17ea313c6990c4d185634c86148c1f1a64307468b8d721a2a32cc6b90cb11a2636486968ccf1b2433346798dbe1a22335c6df0cd5189635786248c1b1abc30645ff8d8217fa2fcc6d10bf1126e350849a8cef1a7c24d45eb8d3a126a1b9c67906e5177633b8372800f177400345df8bd6001a0bdc5df000d05860ba816082c705d40b140d182f603420b2c17502c917562ea8f968baf175c7c840d78306035a7a2c1831f25033e0bd80ce8bb7174c7b745d985e2) (ReplayFast.packedGroup 6 0x6e4865908911ce241448483550bad14064d389b3070a0e0447089a0840315dc10044f587a613d448044f78976269c4d9823303f60e1c1bd84f71346095c2f885010cba19441038067079a0eba280c17d03020a3c148829d057225ac4c1804101ba154a27bc9a7136608cc12a895300e2081c3298ed9051e3b6c14989a1018e429449a80cd122d0f4e0be89b703f6128c1c2818307020e1c1bd81810b92171c27984f707a6254c12b8187134e0c2c25985150a9e15444d690c5022223cc4d4841f13050f4e251837b0b9213dc1e9818302fa004400680c087a708cc251837b0b8e172412a89a3134e26dc18583d309e614042f843d382fa06042a7855107a604444d48983006e3d222f8c9b3134e268c1c28381070e407c4d789a1055a07c414d81d7117d1406251837b01a217242798f2289eb26dc1c084a70b5603442d4867b02fa05fc4d983850702060444e885d104a23fc1ae848508d6165c0b186331e4a052407280e7055e237a0a5c8ff0a3a23f2068c56302fa26dc0c0851b0a4a0344256850d134e26d4185889d104a24040a5835d090a16b447d89b107c613d427d86b5046618c40b1816100e203fc79b40d1936e07ec2b1851b0a4a18b433d80d089eb09c428040d1870a05f41c38181113a2094480848506ba052c47d827107c613d40b186370be21adc0688501009e015426f88c311a606ec0fb44f582fa22741c3837b014a02a405388f511a613d412e414b82fe21742bb88c909a223fc477846b066e02242cf8f43029518b6292862d0cf626da316c7a50965149629289a68c53235446b8447093709c41f1849a8baf09c41f184471fed14fe2d6853e8a4b26dc2b185250bae18b4185806d040a194c76c864f1d8207ec254838706f61f0480f89af0c5212ec26184c11362142c12c89a3135208ec46a80371f5d18a62548629098a42941d24629936a40741c2817d02fe0dec0c089a305a20aec40d888911ce0a2c42b828908fa0d7419884650c511f06040817f07020e1c118884b0112231a316c9350c1301e41d645d7936e0c2c2b185778426060c0bf80a3126a022c043885a8a4b05fc0c1850d134e15dc10980a309b224d410c89a10a4a06a22bbc30b136a0eb40be81810012003c03386a7056a0af408689828ac726dc3e585770bae269c0c1856302fa05fc0c0830b0f9e1f643e087c70fe21f8423e84d108ca0d7407383310c121fb4314814907be03fc31690451391175e1c089b703061f2c2eb85628f9726dc0c187eb0cf70c2c4d3457782fe26dc0c182130aee24d4304808f0f9615ec3e346098fce15ec3f9457782fe060c05145638ac615e42ba87f08ac71fbc2bd87f482bf01f40c1817d0466031405f83cd008626c411d89a282bb084c107415b82b615e42bb88ba82b7416444e41478466060c0be83b7018a02ac4a941458ac626ba067c15b07c609c433d8373028a051c304861f019e056408f415b84e2057c0ae815b06e6182430f88b68a8f05f40bf834f06a6223c2a388448ccb0e142b74547870a151c2b742c18ce2199416048a182fa05fc09b81310af2210a430c17d02fe228409788609f0305f40bf8f80900b05f40bf81810ff204bc40248b7819e050c08f486b90d604b445b48b9825a11ac45c480b82fa05fc0c0880b025a1ff28a7c0ff05be3fb40b2514d82fa05fc2bd857720d541d60be817f0aea3e067c088a291e305f40bf88f120e9452e11d8feea293436c82050378a2e11747ed90370b25451e20e83f6a28b44dc01b8687071d11c62388f64a28711c48324fe380e23f8a8a0c249039544fe11e84e2938b27d414d89c481b709f406d513d80de177a89dc411064544e603985dea26f00dc2ef513587ca0e72899c34904e608c2898c5130b25181630282069e9b3f0c2278f4c8b23143c2d08590a25f13a4896c3e70a1544ae11780c72243426426c40f18bca183476c80f102620a3a2bfc3f90da615fa474cf590755175628785a10b22163c773836d09e61752200d1210802112447483b7000a0e3c83086829fbf0ad47ef819ea243019c890912b00d626a2895c18302fe027449f51219f6a4484894506d870a05f41bd818100920434836810ea25344a4034806f126944a6497806b12a544860c1817f00ce027288cc4b713093df62dd8f6891db252403689e491d3019c1d548b385fa0a3a458c93300da2622415c17d030223a445880ff105520b60be818111da22cc07f882c9157043408880490871201e0be8181100e040c4554f6d93ca01c44b24f13883e0ae47724f05830605f47894401a22e12a40338f7d126a01a44a9911b074a019c0c1817d22323df488b893500d2254c850911b000a00e489280bf0182074411983b71eda10044fd8f0513a53df688b9119030605f4002806700de01ac497911b214224fc49c9121076e3df405f8233224644940e88f04a24f1a141c7512583060604032512389520e927bec4a91ef944860c1817d09523df4060511f830605f4127911d879a031288dc18302fa01141e380c0a233060c0bf911900e601b47908934a2332694035893b222f060c0bf8f20a22b0a64147442f82fa0604070842ea2270ae44e85111801a443e25d8fce8c5305240b086310c514436242835d02c5167619b859ca217076c4e05109a0060a42144c0e70511441e17681cca20b0bc417481cc818f))) (q (q (ReplayFast.packedGroup 6 0x57c1c6880505fe04bc39d8289108a14a483a817d0a5a220c073841513010bfe068838d0b22146c0be817f0e4a0a24422852902fa05fc41b835d08fa0e147c0907508c60bfc2cc438d8b22146c068838502fa05fc09881370e3a0a24422857b08f60d4c2948843065a166c17fc6db0dd216d4299856e82bf0e142b780d102be0e3416185d3036216440c1817d02fe0bfc09687d50e8209c41448845099605f40bf80d10b2204b43a08289108a151c19585331016146c0b98529060222e42cf86db0dce1ba433e85b505be11fc447854d115d0bfe0d8853301a2057c1c682c30ba6202c2c88385030605f40bf8381070e0dec39587c9107a0a241388351108a12142768a150b6a12dc37686f3138e1b74277832905fe213411289e889df146c0b9817f0b3619f443682e30a562152276c17d02fe03442c8872b05122114265c52922990e360af81b101a205fc33284cb025a1cac1c644cb82fa1d041c642c382fa05fc434812d1169057e1c2856f0f4a06c42868f2b02be06c43d286650a1a0b0c259449b925a24ac2d68926871b12a41c383598a1a3cac28542c3870e12a40d887a50a1a3cac28588fb030220940be889d070a130c2a4854b03e223e408888c30202132c4c8428989460dec2e385431e4506c61c28381094e06c42d4828905860c0428e8571060f03441ac88fc860303440be817f20d50b0e14484b50702129c0d885a901a20b0c4508a1485870a241c084a7036216a406883851f0214742b8886085130e0425381b10b520344251817d02fe0dec50d8a11096e270c161828920ea21142e483a709da134a161ca1b0702129c2d480d1094605f40bf837b061e45344f28845044a082c2e484ef09a90a2650884b713860e142b881b114360e0425385a901a2128c0c1817d02fe0dec0c0885d104a1fac47f88fd066e11ac22382e70b3e1b842f78565225614cc4a485c7011223c442241b185120c1c50c80d109460e141bd89f30362145c2c985cb142212dc4e1901f09e612fc16889d905760c0418483d313c906c618382c3060e282c4f984a9070e0e340d281b109ed0e3618380d105122864251817d0302084c117822511da279418486a7056a0af41d68997001e22aa0d8c1d1060e27cc144838502fa0e041bd818103520a4c15781b1071a0ad416981bd051a0374087866108321a4c1fb438d860e429449480d1212a431c7b689e512ca0c24012828f0cc218242f48017129106c618389f305122864068838506f60b444ec82bb202a0c0432d83091d8227940d8823304150c1e1c282890ada12e425a83070526270406884a9070e27bc509849b0a2e281c27a81a503a20e3427bc50b09ad0e3606884f5071a278410582330496275480a8edd202d0e360688309051e196c76383a7076e0f141c689fc89eb084c1178225128a278403583091ffd126e50989ef01a2128c1c2837b0b26407c2e584f3097e0b444ea82bb06020c244f083d3844a082a183c0d102fa05fc18383d3026204dc419851f10810f4e0be817f06b2147c443812d10a90d660be817f10d50c1e068830711fa147c46f430782fa05fc430851f110604bc429430181a205f40bf88e3111204bc42b428985120c0425c84b513810c0614482c3938612dc5084289a26216ec289815f894612a480f84c1075a01f41ea83a6829710747ee4147898612ca068c0d10b2226cc25a89ae81a303444d2814580fe0eb2068c0d1028a26dc0a5815f02fa060c4d3830b113a1fac053814712a60f3447a415f8cf6234a0a2c381094e057c2d4814482bf26dc0a5815f01a2128c1bd85250403171c0b1c4bb1e45057e0b182c2828b05f44db80d10946060c1bd8181028a158c2e384bb134e0c2c3e7815f203e153c2a881110fd21f8c083898282bf269c4d9838503060e044d082ad05361f820a2c0d1029605f44db84a303060dec0a285c702be080488e89528403243c1448541134e0c2c10042c38cf61dc2144c9b30976407c25c89a08403136c0be817302fe060443e881510a211f4054846511a213b4314415f82c63cac0be81810a9e15444d381110616260c44d815f014e254a0b1c18302fa00440c3800d134602fc11c8952828b136c0a289b3121e0e14161857104ce05f40b9818105120c1c1808579105e22f4486847d014e08040b1428984ce05f40b98181114a20a4485890908fa029c1ac81630b2e08061738fec828b05f44d983850b5615ec23d857511b2228c1ad80a702c618e43788f270a6615b40a240d1829626dc2518381094e0dec2e480d10b52080414488d90af60b0e46c857911b90a264d8823d02be254a100c9b109520e1c4d3830b11b2240426f850b11f505160a2890682970e0425383d301a216a42b189b70402269c18589b3070a15b40a5890b0a3a24220a5c9b5134e0c2c487838506f616b44d8814b12a609544d182d1057623920a5c5af0b5a05f40b9817f0302052c2ba8863104e228c48384650152111c47b849b09e2240a100c17d02fe26dc4d3830b07a603444d98381094e16a42b1823303f60e1c1bd81810a6613dc4d8825d04b202940d584f50a0211ec2ba85b110c6209c451816308ca080431986350ca63c943338ed905860a2c144829702910b0e07f82df058514064d9890f02fa05cc0bf8387030222944328829121611f423285970a02429448b8055118a) (ReplayFast.packedGroup 6 0x1f1e0ac8f4e8f830ae477047a5861a39322f0c23b0bc114fe15e853e8e8300d408d81db00b51cae0ed81b28ddb0bbc2b846659a6e038466b45058cca0a420b8c5051e6a05c42c9460580e61812373c6e701be037467346e798be038464346e580da01cc5a446bf82b21afa370c2331f191b6e0348be88db3158c77c90ec8d9b0a6459846cb85360a64657466780d217a223dc47b1dba199a364c6270cc1149614e85248d8300c4798838e8d7f108c08546b7806a0ee411e815907c11ad61dc8d5a8d5f00dc0158ab48b3b00ac2ce46a3884641fa34bc6551fc519ee018867980de17a2333c2b920990bae0e782eb0395184615c86108ccb3fc432d46118216184c30886830d1a132232cc031227918de0f286c08c5b3c041fb4629990603746714605861208122ccc599191917ce15c900a8be30b1c0e745dd8d0e1a5426445db883e3bec2b145d7883a0e422d8c1cb039e0bac0fc45af9b76076c6cb459d806a29ea2ccc0dd19d904ce3468ee50c2204cc0854597857a1afa2c8c6630db103c6078869507f115ee09380648af336140398e5a8aef00d42bac69121d9158e20f86c88aa3092c0e74393883a0e4a250c4a1087513ce27990408a9f107c01a8efc8a9b00d42f4454b86720ab2079cee307ed028607980a08a930cfc18c454786be0c822a1c1cf1f22072a2a0d065013d1496184828e86d30da427e451d83d20732282c48d02d9140e281888501fe2062281c1070206200a27bc18109ed140661b829b18a913de0bf80fa89eb092c85a44f389123d6c35183e907a913be77b810889db08ec82944eb861e3afa266c46d0759132e03c83bd075513261c984839f620fea23ec21321a511ee14d906e88df01cc18490031db5119611984fc88c3117c067444d861a113c778444b806a107c89c909e888f1a441fc442f80e61aba1f1c179229d0f86038860487bb00cc846427984f213aa1d9c035212505460ba8150876301cc7f7438d80e6452a1b7c07922910d4681b9054866f0794871432da14a43aa134d0db0755034613480d086570bac88042e381ba3bca06dc2e3210d035606d80d4860f42c481841f5808645020f9c1f5070607ca181c03121f90c0611290d085ff01e487242e780f6428a161c07b21410a262898f2884db00dc0d94173808e05ca133c049085d087603e911a84371314862417186de05c2100c225035106c61dc823f1e1105de211839082e7130c16681ce82bf11bc2d4415b85e603dc1574131845e0692068c4e10a05033e0d881310402086c0678331066e237c29788fe819f04c40be821b113a05fc06881b10b221e940ad884506ba057c1838181104a0b9c22381830fd608042e8851b02e6033c464826d010e19d42ee85ef0cb205dc25b821c819f04c410d817301a205f444e81830fd608040c0882502be0c1c2e882e702fe06c42c887a502b621141ae8447019e23ec242851b09a20c04477846b0b3e0f84823421b8402057c09883070ba206c42c8851b01a2060c0be817302fe12a41c3880b025a0cac17387d50e82056c422835305120b0c10d8301229a22e42ce86db0dce142c374867d09b6099c2db88810906425c456421b81a204c40b9815f060e0804195880b05ce060c0be812d0faa05fc0d885910e82056c422835305120b0c2e884d1115221d4051808904da25342ee830f0cb2086a144c5d1099209c41f18504840304c40d8817f10ba0804196832710da14bc42a4201840205f40bf8131107a03440d885910e56056c422848510ba0d440af830703021ff4173844703061f242e8851b02e60bfc14483010b36219c36e83e108ce17aa17fc5d102e612a41c386750ce217bc37481770b6e132426d82fe840305f40bf80d103621644098872b02b6211442e883d06a2057c18381810ffa0b9c22385d10a3605cc2548387060645342918201051219d42f7817709920bfe28582c2851305fc0c187c910ba03441368271109a1344161420181a204c40bf885d02fa06c42c8872b02b621148a6815f060e0e141c384b3097e080426684c9108e0b0c14481f084030344098817f10ba0c344f7415b89460dec10041318362164406884a302fa05fc1bd815b026204dc38e82ff0af62114100c2010b910bfe068815b026205f40bf813702be21040c187c50362164428d883907c20bfc4218a15070a05f40bf8381070e0dec25b84c9138e0a2441f42ff88c20ecc371868b0761056e0af81b10b22146c068817f10c2056c17f838d10b50ece2318598871b05f40bf883708fa060c3e3880505ce111c2e8838502e60e041c3837b07c211842f986cd0dca05dc2cc84b709923e044e3828910bd0bfe0be817f02b620dc23e81830f8e0344402815f10c2111c2e881730896216c1f085eb0cf20ec20adc0d1100a057c43082e7088e17440c1817d02e604bc23287cf02b63e0417f844d112e0f8404483b30bd50bfe0be81830f9e06c42c8851b01a205fc17f81770d961adc2ed889f09a2028c44b88750116253217fc38502fa0e041c3837b096e13244e3889f0513134484c81a882b705f40c180d1025e1f3c232880502be218417384470ba206c42c8851b094605cc0bf84a9070e0dec19b859f0d2e1b6c37086e509921ba42f7889f0aca142c29984db0b8e21140ad847b0b6e17cc1ad83dd10fa425c44c415f83621644068817d02fe)) (q (ReplayFast.packedGroup 6 0x19e432449bf830241b41d0892301ba25e44e9838502fa0e1c21b90110222281c15a88690c8e3b6414682930532069c4df4f358306060432580649e63006400e89109e53144c80f4f27883e108c5064f25896a2642411c4bf203d2076410881d0a6a208a784c0191e0f17e40bd49f785720afc4fb464b83a2192a4f1c23913c53c067f18efd9d863fa2400c103020e200233fc67f20f9232e46587dd015221ea77dc2bd2075282e50584b5140d25664ac895712b6254c3f98950939b266c4c382bb1315222e1c28381070e0dec11e823f1399201e0ac817d100e222a77cc4a910de0e9277bc18302fa0b0c25184a91dce21bc25f83d4837706ec8924ee5852613da4b0c1dd03b626e24aac955096e258249bc937096e2512771c93b127a24cc49a83090f9d286e22e8a1a929f08e4136487d870a05f41c0838706f6253c4b8898112d225ac11c830f02b221f2762c44905fa033a66bc38106f6286e18c80ce9433104c1914a1580723e0a508c4a5074927a64f481cf06d60c824f4c1cd04ea073a1acc37906ee0fac2b783590ae12796187830b1a6527861b3811302d927661a285a89393010408949b3807604320a7c475029d1c46388801484fb09f4118473b8e76005210fc21f03d707ac0d2484d805e2134333c02f0ccd26be3098683072126b6036801d02f5151e174854685b30c2416c860492cb08ec0d9494d861219543308605125b0664147445988b201cc80146ad9f3e16b4356492b84a643ba494c03b0246035a493c2cd008e073248bc1a9034a0a4c0e88f7688eb03ec23a8152849b03dc0934241849a0902487c0470219243614181a48c173bd430586428dab01fc10646ad8b021b54356490b876e0eaa484c46d08bd241e179810c920307844804903864e240a482c043038d240e17086709203087c0d248ff851a196c763817691fb02741f480b71dd123ee08d801901dd23e626b84d311ef0d2447ac4730b5123ce2368487064523c617d856e91df061c0c28d95096e37d2476c30d1bf9239e0c38fc0910b01a444248e5847208fc71e48e38c063f1a154c2a9034d20ee149883b07b920ce3248661106606da470c06916b5237e03f8d3087c70d541f1474180321d0213cc3eb04f105462e68150828f061c0a3480583123caa139c03d04e5154600c8804866f0e0c19b451d807614721edc4bf0aa103461ed80d091bb01fc6a148db808a3e0a46cc2391811235e0348c2a91ab08e403887f085cf06247bf41f59f9207d47c282e706be3e42469c18721e5234611c8f36912308e4448424184820c8245ac50f10dd20be19d83188be316842c642e78986010c12482e70be222d2282c3c51e0d04e601985e70572217c41781b6826f0c2478b4135876e0e9a099c035083e0ae409b8133027204d42824137857200d420f85e51ed604dc42f47e780661f9a45ac1f5049222d485748c9891e15823e3c30d089e01bc3e348c785763fa2050c00f0141218e11288c310c5231625c8e3e9187168426c48bf844a168426a48bd854607b2316c3b70c5922ee18488b88c4300dc7ee448399ca037464241378c2604dc08543fb8bbe3e8434a8482826700d420f813307f503ce20e80f307ee1a3434a8ec10cc6188480a46698cd20c4a45cc037047622da310c293050e069c0e88eec81e710740798620916f22dc149828f0cb61974760865111b606ca45bc1a7035207441098f95036522d61658251039d22be20e905a915b1b742cf41478a1a051a279c4f30c11213e039884e91570c3477a48a9893e117a452c41d1f85228e324904a91431684269457d8b5a15f2050c609045e028406342818502036232bc5ad0cad227e4ba80dd131516462c88580913b112477a489b844e3eec304858909b12266039830910bd225e2878ee6911f108415e85e51ed6184c76c810b026e4072444c23d1095221e10984d6910b179c77048839e963bd2440c2bb1dc121e6017909c90eb01a459d486d8052206a435c02702360422434c0291f7d219e11281a490cb0894859486390ae08941c0838510f121863498fac90bf00cc15c910890bb08bc0988061013d081e11e82068bc300cc15c830b0bc1216e311813e90af003c11290ce90ab004c7a347eb805e0c2c03887ea90a7009455f446186f6129c1c0831d08c102f6260800b0179214614e844c817b037405e484d8c9206d2425c07320e5211e1878f168d2f01c434b4845889e0c343e7c06f005a05643e785e49087403480a48418892051241fc30b1559088e11186de9033195440c480b8bca17a4405483d863a033a139d0a504e520de0b285f58bea1bca40dc073047617a43248655103520ce148882f84660bf482a482980d62c32413cfad0ffb1a3c3fe8694904b08ec40dc2031fc206ca40cc661085d09ce864904303ca41440e681a704e60d948828320902b44144a1480b9db219542174805804e42e2401c2a703511fa6012913c817b1fa40b980bd022a125c81747fd8ca2198c21747f586120c346da47f380660c2415c8ec48fe300cc15c8faa8fdf0a746e540bd822a1fa405e81728fdb075c01787e08d2f00bc34b451d858a14723f5cf0d1e2d1fa61668437039a40b408847e785723e5a3f1c29d05191f862f3904a8fb3009c52143f588320fd234bc5e90d2d1f5611e90188f9f18940a047cb86123afa3e4c36504ad) (ReplayFast.packedGroup 6 0x1240128031122a0e844c6404580f6011244fc29d1e9121c61db91449043012479247d7904204044754397872e42f223ec049094641e423e424f809200dc019898c808b060c0be8045007202fc12784a9070e142c1618385224a437c0f8447da0f610f2022c18302fa0b0c44f87d7030605f4161847d22460114060889f0c960e141c381f71142426c024838502fa0dec0c082b9059e20444388101072a2302450c049070a0e041c3837b2232264a44fc387070a07dc4334849809227322f6c0491306108c4da447d88fa11740248915030605f4161891d123e0ae423e8033019e0bf4148865b1d8e3b042f68921008a3ea405f45ed830605f475e8233017e031400583b71f3a3ff223ec049122a060c0be82c3123a00cc491847d019e0bf448f82b90522198c10e8921083e177223ec4491246060c0be82c3123a012448a821d124211f417e8f13123d11f60248915043a248420f818302fa0b0c48e84490066084411985ed0092245415c891e873701ac7f242679e0e01620dcc93f003a25da024c4a903720e94024839b05ce099a1cdc849076e0e6c0dc891f043a256c012826700fe03f40c1817f113e269c00c806f02f6001c79086010bfa24f40668143016211f40484849a17a099a0dcc26700fe212410682330736062417189750076128c0c1817d02fe060479083a1127a27ac1738065003a03840e889a708c201ac44589cf11a606e4450488b806e179c13648498736099c424822513752126133818900fe0b8c01d83850306129c1c3818103160eac173806501c207c423084170a1e3bda232c5bb09761192133c26719ad1f5e4dc84b713a917fe0c189dd1376247c4e782390bfd1c7e4d48977028624fa325c64b12c22752370c88b13c5192e0ea910a8bff033410c87d689ef060c0be88ca87eb3bf478b4267830605fc790839b127a269c13389ed0946129c22f89dd0802112407e817d0302192c27b89eb009208741d0895b123e009400b80cd2272178c34a85ff0122050c44f83f5021d192e10984d90b4227bc25a89f289ef0e6c49e80fd09ee26ec3708017003a247c44f864a8dc30e6c27b89bb030a0e041bd8319134e12a41c386e1140e143c2d0858f09a6139c28546e1873627b4253841701ba0fe445f86950cb2256a27bc39b127a0e041c28387031608c437080dd1e8213da370c18b07160e6c4d3838502fe0e0425489750556050c424871f053e27cc50383a50716128c1c2818302fa0e1c0c0803b00ca07c437081bf114310e408842678736277488b893d0736099c4f580e1134e11744fc830f134e1004224840d12ea007477a86230bc600dc01889cf0c0e256a325d0a50c96273a42ac38106f6286a218d0a512ad0e6e450803b10aa4294218839b04ce255e4de84b713f925564ae89d10946060c0be84a9070e0dec4ff825f07aa08fc4654855873603841c2817d06f6060442a810e917f060c0be838706f60104303807d01823e341e682e704b10ec611c83b08aab0e041bd807f063110c64508385073603840c0817d13660dec01d810f08620b4485288e708320ad4206807d0aaa255432d80311ec122861cd82672245218e489801712612156086843105a11556146829105fa033c22e855505322604186896a8aab0e141c0838706f6271c18689a087370e6c2aa8a0a8c97060c0be8181007626cc0878065056a106432546e191a611822aac8a10aa9155e00483aa8aab0e6c2aa85568d333d1c23045578736129c77284168aab129c06e841687370e6c2308557030205f42aa81110832228408688550986004c7af800f070a060c1c3869900ca07440f8886307223f7434389d314123c2c825826d0dc2257a431c0dd001e060c0be838706f600dc01889571f1a218c12c48a187360e2c25488a08aab0e6c1c584a90aaa228601d83a48aab155c1668461070a060c25483870302228403281f1030a281c7af85550a1622fc230850f07020dec4df4ee18b42163a4dfc5a11f3522861cd86998716448a2abc4610a1e0e6c1c584a302fa060421c85570222061c0238a07037e449477c455789460e140be837b030210e4168811087373d2c2ab801308c21a641cd84c11ec50e6e34c85571e960e140be837b03023d0c168811100260e6c50346998aae118400580131e960e140c1817d09520dec0c08a071142044434c82d1037e01941d2469989520e1c34c48a1894612a41c384390d333d7c28588a08aaf05f40c08f770aae26cc89145579eda3ddc4bb8f4b137e05f40c082b51efe0b344e88ee1021e155c2308699137a0a647ad4ee180460034020803b12ba2484770806f13513b8600c85e90c923b840b189fe9eff128c1c2817d06f6060421c82d1008e043a7bbcf4b1e8641b2772cee51eb53db620a8f4b937e0e140be838106f606047a580dd09ee0a4c15681851eb6008c0238049008200ec4e8895d12423db420c8111056a0b44146865b1d823b844ff8f5f08c13db60c1817f07ee1a54331828f05fa033c22484011ed63c8400b893e9eb705f40c0810d021e0ad420c8f789e97129c20b4f49a0060a3a4dfc9bf13f53d0e45a8460937f26fc26281871416281e7b18461894611824dfc049070a05f41bd818120da274c00780dd135625e41d08923003226fc50682d1057604444e981830742248c014817d072a281c060886912be)))) (q (q (q (ReplayFast.packedGroup 6 0xe140bf8387030224e44b8891d12de13c408d87f8810701241c2818302fe0dec04182cf1e42021c2068515011a201425d84b3222206e4106871f085a1412106c039012600d41c0837b0632033c20085df0d0e004404a83aa8373024c0be817f03021c8c38180ff0e3902561db838e811b021c2068049070a0dec04182cf070e02542aa808d037204f412c820c827b05fc0c18f210072024c1c0837b008a0c74067905508921004119843b027a268c3f889a6887700e4049893d0fe224e209ec049070a0dec1678039012604f40a1896f0fe225d209ec0390bc6188c049817d02fe060409e90bd076e3e8408387f6837305fc0c18f210072024c4f589ff13a226a449f87f300d604e44ef408d811a1efa04ac51509460dec260842d1dce158442a85c8811b0e1c1bd825f09460e04254838b07aa023482a8fbd1fb5023625484a307160f540bf81831e4244a41c3837b04be0124206803907020c6442a8085012a13dc045814310fa25ca043c049070a0dec04182cf0072024c25184a9070e118404681b904b2021c1c5843b041a02141ea84f7100e0ee450489d7026627c2106c07d0d6e448a0dcc049070a0e041c3837b1ebe0a240088f330941021e04680830126021c10e89eb13be27fc4e887f31351021e046838701060dec12c83810632033c200809302fe060c7908039037202143df83a109821a640c28231010e17fc0ac89a3041a1fc23dfc049070a0dec167809313d6444c4aa40858092021227bc38706f609640248385059e024c4a989a3134e083415c84f683730e041bd8319019e112401c80b0811b118428984a309523b9c402807f008a13047b8408592b2258a041c18709863f3c34c4051812600d40138920807305fc0c18f210072021402880390f86020c046405180720074206897b096a102c4be4039928a12d44a4840b0f86251425a8949082a1efc1d081b91262024c1c28381070e0dec4a08051083e00e23e1c937003a007c4b689c1096a10544e147bf9e62218a046c01d002e244c85283a112ee024c02484a3070a0dec4bc843b083e023416787c28107024c02484a3070a060c0be817f06f6060420687bf05a610f404147bf881a0614049804909460e140c1817d02fe0dec0c0869909861304167843b010702343e181010fee020c3df47c3830605fc42c80830fc90236049818302fa05fc0c081070ff6020c3e14039803224448528939012600e415c893c8073006448890a51272024c79a8039125e056449a405186f60e141c083871282024c02484a3087624fc20f8050810b060c0be817f011a1f140428838811b060c0be808d01061f42028c09300920e140c1817d06f606043e9880900a22444852893d059e24e415c888c8fbf106434e47cd8b5a20b235bc18302fa00e405f44ff90fe03fc40b408b812600b42f286250115021e04386b68117056409d8ec509fd021e0c1817d02fe022c41c80870fa1022e0c1817d02fe023c04587c48e4b01f487846b7830605f40bf8877106202243e646a98892153a2d8c5e91d9115560498033006a274227fc02d02b2406a278c9cb13460c3c4ed424f876e3e82106c9a5047626c20ddc8e30bc502c60248ee3125d0256049893d126a24ec4a3892f127e0c2435b4093809220844cb840b0092445c4998871012a263c04989511142179477783f90892033c2aa83ac812701244c79117126621c404a807d043a024c05880c5888e0eb2049c049131603144108997222e24cc049818302fe0e041bd8ee71306281c18c88cb0dfe022439240c5809220844cb84ad096213fa058c049131a060c0be8023049e00ac05f89870376245204ac18302fe019c04e84010092051445840938092445c499809300d6260a049c0490162265488b8933012a024c1098219131201fc10690bd09e2135a049c0490b62261c04a80c512a222840249117126621c41c28381070e0dec2f480070d7219242fe891501260e844c69145132602ac82945b1809220844cb80b1132a061c25f84b309ff14445034095809203144a888a11042265c0588995130a06140b18095042606a427f84bf0a4e12ca27fc0491316261c4248916812b01244108997016226544c2818502c6266c06289511142445c499887109fe261c2d889150742263489b80070d0e17f404a86a90bae263a354c049222e24cc20690a68b63012488b86b9126513fe02491170b6224ca058c049018a254488b893309b602c4119823d047e26244c3807f041a084c27f818b0b631ae485444ff894612a41c383ab07aa131402583a10b6102c602480c512a2228426d8049018a254488b893310e2060c1c3837b09fe26342f186030742245406680b10fbe0edc85e825c89ff21c4271c3b90cfd095601885e8818b012488b8933030605f41c0838700fa087406282c30086262405f80c1046609541db8995124622fc0c58219046240f432786a909c613fc26b49238092060c0be80c50586262403e8043017e09544ca80c1076e08cc88b893310e2177c2f486b30caa138c48fc203110f13fc44340c5809208744c6807d222e24cc0628871809220844cb801d082a25a2062c049130e03144388f04818b01244c3818302fa245481c83b7018a08cc44581db1321232e0248309061a2624022899e917f01244c6824f005622fa223c449088d22fe85489869143) (ReplayFast.packedGroup 6 0x86400f8f0d207907ce0c38185009e01540f9874c82df27840b744a791ca30da251c29f164d128622a83ac8937075c655447d98f20a646b5413f8caa189c09f447780221332232c46117320c245ab4461861e0c2c5a4445386321c42225cab715ea0aec56a444186fe0e0c157443d891205f221dc009024624a404b8064829f003c09180fb01320d1c0a7443180223cba028c10f00a2045a0dbc033057206dc78d810a863f0c7c173442d81ba048c087428b857606dc76e828a880b196c76385d683d318b482041e783ce07a409e434b88ee0d2c7b2440388022a7c554829d14b910062008ad9053e298a200c29b053229b21fdcaf3154a0a6c56a43e1856a1b1a1ccc37d05e211d21cbc02f04720f821c3c00f0016030a1c2c3e507d63df21c0c4cb08aa05f201cc0391029090601c824086f700e450c436f807223ca191c0390a8d0c8601c89e8863f00e442b431d807244ea183c03906dd0c0601c90f885af00e418042cf807243da13dc03904f509a601c90dc84bf00e4183424f807209a210ec0392101083601c8942841300e422941f980723d420c1c0391f1d060601c84aa82ff00e434d417d80720c8a09ec0390641046e01c83c3078a0c8c23980b0819f0024006800b07320eaa058c4d309b2024e13f90ca811b17341ab8674811308a448640878d5619441dc823d123e44fa042c07d11d1020e018867e80a30bb40954049876e1192022c5e90cc2407201cc045010a020c01c8093030605fc1c0837b1e42012450e89b51406252c01a806b0bc6188c028840d12fe021c18f89e7019e0c3c44e4087810605fc0c18f210092252c4da8051081a024c03580851406046c01a817d058604f2028c04508c10126042808900a20114024840d08c10126024808502fe060c7908089127e01ac01c85e30ca20234043807d008a128c25383ad0816117a046c085008a022450280490702129c2d48a0109b2084c42789df21ae12e44de4089812600e401a842301121a72045c3b721790226022838106f6100441e404982fe060c79084a306f6020c02285c7009202142208093070a05f44db89a9126a17b4044912900da2694161911f05ae1f344d84089810602144d485ed012600d401c869c808b020c02484a3010a110401c8093030605fc790808d008a26a401a85ed0112093c0c04089811601fc0418045010a26a42f68093006a05fc0c18f21011a00e4044408b808a020c04289a902fe060c790808d10aa02c2044c3fb135501160bf81831e42023404180850072024c044804510aa022c5068a03083e00d4127807d0755022e0418089008a215403e809302fe060c790808d007207e47938035011507e60428089008a215403e817f03063c84046809313f610840fc80518aaa10c402841f993f600e47b581b988920eb2044c08502fe060c790808d037207e4044820d012600b401c8087081a0822106c093005a00e4211808b92163e82044c093037205640bf81831e420234041804909460214220803902fa280c4a5808b0236103479387d30112229a0fcc093010601242518085088200e4007807f216e07e450189e7089628320fcc0830092128c0428441001e42dc04981b9005a05fc0c18f21011a00e40fc820993f6223c4f541f98106012425180850882003c85b817f03063c8404680b08373024c0bf81831e420234041804909460214220803912ba259c01a84230bca3e8477783b703020fdc4af4181a16e117400783ae823700e44a5896712fe050c045408d811a046a058c039012600d4793869c810f021401c89a90e3e022c4ae408587020dec04280cf06320c741d0804901060e141698387010e219c0fb84c5009640c4437847d073a082484b858709a9021e1bd8381019e0c641cb83a1070a0e1c0fc838106f6033c18c831d0092020c1699063087611f42168180810b0e84041804909460e141c3808508ba10f404380b1098a07dc1cb82ce8163021425180490106117421e80870162161425483870a16134a058c08509460124041845d087a021c10e837b070a0b4c1d084a9070e142c10684b3031206140c3855f04ba06e42504087878a155c2824085843a0dec0248083070a0b4c1d084a3070e11842e38085097a0f1427e90bd04ae012c10d81cd0806208c0fc408586f60e0418e8461043a11241c380850312415403f825f098a012c00a84051dcd0216230840d09460dec04185c7043a05fc0c18f2100920e1416983a10072024c1c3825d2062021404386e113ee1f7446780b1019a126a216c42d012510ee32589251236075c48e4181812605f40c0907083730e1c1c281ef012606e421d842d885a041c08187fe887706b4325891c885b024c0be8181102603fc43942cf870a0dec02482d709460e1c2e5825908760834250842d059e137c0dc44a1870a15bc1bd84a30b96024c250882d119a23ac46084df099e283a250c3850ade0dec25185cb02fa128443d88951126137c29a8a1689430e142b78093030204043eb881d1022133c509420d812605f40c0820d103e20aa21dc4a9070e142a0dcc09302fa06040dc84fe859f024c16789d6885b024c0be8181105a041c081880e859f0afc50b420d812605f40c0882b020e040c40641b9812605f40c08800823724d4894806d008a2692046c07300d644a4022893a810f0dec1c0831f0126)) (q (ReplayFast.packedGroup 6 0x36ba046c18907060ddc0c3831b04b212c40068011095e023406484990ac10c6e25785c309f10b062998795030a062425782db06fa0e0c28584db0b8613f43d08ebb01721734069873904620d743b281df8b720cbc1358f52829b0bbc17a878103b202a4047818507f6075c25a8aa881a306140c487810f361dbc13780d10d761af4317864d03be06343b282310102026c3c9833101ce11a40a64297802600340868493022507ce3ca81ad0ee9076602a847702fa013c0aac08f001a12bc2b583a5018710cc1ce40ab80260034008818906fa0ddc229870e811b00340c38011031212bc1c183770922124c27c82590191015617a82fb011a015438681f307da1bea046c2fb05ea0be40aa808d0e1a0bbc3c080a9011e004c0068187031212bc1c1837707da0fac055825909f215ac2a281130f0e040c2f540ab8df61e14006818700221db406181ad015629120aac00d07da019202ac15507da0bec17780a903b2023c009800d030e00440c2818906fa0ddc2b585af070a0a1c18d86ff00aa1c420aac2fb05de0be405481d9011e061c0c4838306ee09640aa818911de06140c38297001a00441f680c305821c2c02a86f8858308f45fe84b918350a5e71181dd1b3d0766387805507da1bf20aac557035a01541f686f8811b02a40478013001a061c0c2818905de0bec1c18377011a044c0ec825902aa06140c3817f03120fec23185eb03ae0ae454e823b0edd076600982fb001a0bbc0468113030a061c047817f015212c40c484af06fa0ddc2b583fb08c617ac2b085bb03ae0ae418d83df0f210236047829701520bbc04681d8852f15142b5417f82fe2ac20ecc7a103120df41bb8463050e0c643d4408d811e061420180e50152061c0c482ef05f60b6c1c183770ad60fec231817f03ae076448c8aa9153a0a5c046815507d63da2046c1870312136c12c823b0e161dbc15c808d0c3a04720bfcabb05362a6a054c08f015215aa0aacaa702aa2b5a054c2f505f21d3417d808f05de02a41f2817e81530bd417c874d05de1d3c047847703120df41bb80a907da05f416085bd091612642d4831b0b8d0b0623b80a907da05f417784b1002212bc2b08487075d055614d8af681530be416082f50e9a023c23b800d05de0bec1c1837700ca05542a285010152124c1f5817c81531bdc00680650eaa1c1c3a780130022043439880c101fe02a451f41558e0e004c00681850226055453a8a7b05362a02160c2f905f61c1c0bc82f50e9a0bbc3a7808f05b60df41c1837707a20f94225853307da0fac37b875b04e2174c280854502aa119c3a88287069e0c9c16045018eb61bdc3aa800d030e00440c281890ec23da426e82590e96030c05585011811112e047856a87a3023c2b582fb05de0be404782f50e9a05fc23b817d009e0f4421983a487a30034257839d074905fe23b817d096212bc0bf88c90e0e1d3c23b8013001a06140be817f092e123c3b0810d02021d5c29d80a79a3233bc14d8d2c811f11dc2588013001a062417c82ef05f60df41bb85690b96029c2d5808f0e9e1c1c1f2817d0912125c247810d0e6204043ab853b1a1a34641828751063614a42c6408f8b96023c2b482ef05f60e0c1f28477002600340be8497091e04341e8870f0e0a1c5c083844a87a311dc0be848f092e040422585eb00aa1bf41d283d101b117ae0c381850bda29fa225c187030a17ac22585ed94ea075c53b45eb830e06142d783cf19be077467b43cf83aa17aa053c5cb011e0be417782fb0bda17d423b817d02fe1c6c3d083a5092e1d240c3818907060ddc1e783d104b203643bf8701035a029c02a8a448beb0f942e545ed88ee1d841f2817e8bd7076c15d8dde8b5f16bc0ea81dd1c05173e63f81db1911172e00883aa88c70614231444b830e112a2cfc1d714bd118e2318a9e8aab0c341848ace88cf062418c4453850e114a231c1871562075c56a43df830a062454e883f153d0f6615c82bb18d10ed62498438866712dc57041558e9e040c3ab410182021e5c07f873e820304040818738811f15a428d8477002600340c382f905ea0bbc17d82db009e01941f6817d08f214a41ef83a1081610542aa81130b96173c04787b70e321d7c08184450b0a04840d686190efa18c475d80b9014a1d1c1aa8164811f0034032837d07060ccc2f584630e261c5423383d9011e167c1da868b0dc5023e23b81850312020411881550e12023c38145eb88ee06140c4837d07061ebc3d5846707b2167c371868b076a020411881550ed2023c3944463809e061c16d837d020611142c281210c361b742cf846708c611ac3a987ad0e4e06b4881877301a63aea2e7c70f0f261e7c3cb879502f2119c1ec85cf0666111445685ea8b9700447ac45c78ebe1d643988d6f0ea10f7e23b800d00ca0fb40be82db0e9a1e342e7870d02f21e0423c804f002600340c383a108161e0c2aa846702261e1c0818445024218742c28677035a0f641ef876d0f0a425c3c4458599e633f420e8cf48aaf1c1c0d6870a81371d9404d87228aab124c4d9843e860b0c1424283090616151e0b085f50b69120624084850f7113fe184830b1b2513de0c481851b6613c625b8e5c89ab12dc6284369802600340c38011095e043c08b84cf05da0324168836918ad133e009800d030e043c81481168957075400d888a8953) (ReplayFast.packedGroup 6 0x343411a821503a61cd4399873105ee09ea1c2c73f030e0b5439c853b030a0ae420f8da30d560a6414d808d081e1a6a138c73f030e0b5439c853b002634641318e71083e42dc355426388ee00342579135073a0f0c0be405f8e7e15cc3a481d9030e063416a873906ae05e4379853b0b9a12c4009800d002206140c4858f0e7611fc0808705049a1cdc19382dd050e27d47048e411b8219f4131821503a61ccc39884d1070a017c3a182710de910f623b800d095e44d421e839c88ff004c008800d0e76062468c8d0d06b70c2466d418d8e92173439f847f03b212c4009800d030e00440c484af0ae603f42678117021e1cd415a82ed06b61a642c785930e76060422487450a6a110c0c686ef0de617bc34484250d763824720823b03fa3a1c39986bd89a213ea35dc187030a06241fc86950cc60a3417283270aca271414d867d1b4608d46d946b79fce1a62355c73f002600340c381170e7214ec73d8e1f0572348a34cc1870d311a6e74481871c620b5469682b90e710d7e2d0817e84df03d41a5426b8eda1d2c1af826f04d61de4268876286bf1dc4481874a83b30d7c25781d91ea9151e240835d0a8d0d7e25784b10b1e15841af869b09b1152e0c2854a8d370624417436d86da0d842c7469986be0b42106c3610419173e05681648b3f12dc58943458b3e0d142e7468b82ae106408081070e1d16ce13f850a890b121441b85b28d0312dc74643bb891211541dd817c858f0b2c163813c8b23164480e467f88ba0e9a230c3ab11d2118233bc353053a0a6c5904675889e220c7d6413f909e0c3c09f446187ca0dea179c07f073e0eb44748460849b0bcc126466f80f22172326c3170279192e01b861a8c77219c0ef90de8c5f08e47f1802f1e3918b602584c5039518ae01580170bd1186e4b28ec3038506d615d81b48c330f0c1dd837a810f0ee40188067010e1a02049c5a11186024c26945ff80363f121a2c1d503ba326a17ccdd5053a36e2141c2830a160a0c17c856f211214341a245ed88be0e9a1a2c4bb203e3dcc79542ad868a0ab20ecc05503b1167e534859f14b917ae2e690088ba707540eb8af08a57321c667829b196d0d4e5b386cd17290bd62e6835320ee240a156c2f50a560ab22dac35d0b69124e82083e50925171e0178a468b87143c2f84085810a01f42c5831c82ef00d40bb45bb80fa423a2dcc40902f9027e0358f10813b02748a1809e8b5708bc46140c38982030a060c3e507da03022cbc02114c1162e1df83aa8ad3048c4d9455780823b2a2a2c4c31e5114fe02590848a03000c1858ffe89f3028c1a584d8850b410411782ff079a0a1426b44e185a60dd415744dd80d600dc76b449582ae106408b411f80fa18ea081c2df0206047a191c13d0602430213dc36104f5052619c832281b7039c19880db0c560522249c31d08b60eb2248c37506fe095a103c071040d11e60d4829311f5119e0378159083e3d32231cff507723edc83e446188da05f20e1c23b2079070617482d106ea0ab201cc1c1038600e2229c4c520c5112e25a8d20887311542c5817d07d61f6a219d0ef05920dac487443180fe423a213c37f07060ab204ac023012a3e1a1fdc06b002e17921f1c66f08461a0c361853e87bf00241d643d984ee43a20c6c47f031905e623f817887a318c40b0405d87da017406c43af8742102421c438585ee07ba1a7c0dd1d9d02361ec808d18c10cfe5a3846116ad0c6e269913309ad0bee15d8f9685df12dc6b942c1878a0e7c20483ab02fa00242138504852f10c4799425986be09ea0f9c33f0279077e14190ca83b314a42b8418d8a6a16d20c0c5290ad905fe17d856c82f314ec2da41558a2a10a4203414d8496084425f83db06be087208ec04b098a072c83181a7034a00e61b2803881a7002412740d183020eb2064c2bf0846042205cc06b0db5023e2cb901c80ab0bbc25784b1011e015405c8495091e15842b540b980aa02ae23b80a987ca05f2046c2bd1ead015623b805502fa023402a8154811b03240ec80550152023c23b84b1001a06140c484af05f20bd417782fb06fa0e0c032856b02fa14cc23c808d0a16136c2e184fd0ac23aec05c8429014a034c11880d101561c543d887670e7a1734197826b07c502ae16d80ab023a05e407f814c823b1c6c38487050b9a0d5c2dc832f04d605d47a940ab814a11dc0be829708f2061416d811d0e1202ac0c68ce2823b05e408e814d8e921ccc2e6835703bd047623b835502ca18d430e811d01ca105a068c70d0f0a1e3c39b83570b7203fc41b408d852e061c0c4837d07060ddc18d808d04b2034438687850f121db427081ad19f203fc081873709261e1a068c189030e0c6c12c818501a205340bf81ad11de08f4609829b183505fe23b87790eea13743bf84d30b7a16a20a6c187030a05346ce84b51b41053600881ad03e61de426e877f09160eba068c0d11b3e36f415c8cea81a303440eb8ead053639f2068c0d11c5503260ec80550152023c23b800d030e06140c482f905ea0bbc17d838306ee1c3c3c0879502f203240bf80650ad605f4160879b063609643b784e11c56367c068c29b1c09032617d82ef0e1e05e43ca82f50f02076402a80a9011e11dc0068187030a062417c82db06fa0e0c1bb814d00ca15ac0be82c10f360c6c12c876f01a2075c04684e111b2))) (q (q (ReplayFast.packedGroup 6 0x4140f781530b9a14d43d3877b0eba0c24083415382ea1ea43bf87bb0ec20c242e8810784ca0f444814105813607640068013021e05fc08b8187030a07040e982ed09621a642c9843d020210b40838105083a05460a88299053633120a8c7ef1909041e006842d02ca0822082c1850a560be40c282990a55040604d805f090205d40ec8013001a061c0c285730202041420e8107099e045c08782ed0d320b441bc815102a607040bc81911b7239e40c6842d196e0a7c0e9c78f0a6a1e2a0c6c1871c0206146dc81ef15a606340ea8760832305e4009800d03b2017c04d8101020a041c08b8187030a054c0e0810f05da0b44258869902ea1204267837902a2164c2b9820902ca10b407a81ef0322365c699818d0f5204b43974191830e064425c8e06832305d40c687a90e5e1d8409681d51515063629a87a70ef61d743c5823b046a0bd20bcc18703b2004c006809b020204140838117021e0bb416884b10d320de40a88593083a06140c488ef1c72369c1048165085a07bc56081d50ec214d43ae4165801a004c1d1805082a7076404d8101020a041c0068013021e045c176869909623b820a8c4b106be163a083c41d0846061c16a8d13025e048402a840b0ad90416080809b00be07642588187020a0b54083812f0242015421e85f10ad904be29a85390f4104863dd853b0f39041e0c382d51a22041c34587a10a6a23c43ce41058202026c0ec84b1002600342678117021e0bb434c858f0b2610f4082877f0a6a0d7c3bd4105830e37fc0c48e37095e08ec11c8e6d18620f3427e4101813607642588013001a061c0c484af020a04042678117021e1ddc17686990b1e164c3d1843d1c6e37fc0fe823b0ed21af47364107830e344415f8dfe820b017c3dc835d013612040ec84770962004c0068187030a06242578573216e040407e84cf022e043c3bb82ed0d320b442c785930f460dd41bc844908b605f4082876909a208c427d87b32082137c1df84a71c0904160c4832903fa23bc1888e39006e19b477f86390b9d04063dc818705aa1e5c29b87b501ff01542b7409b80be0764009800d0312026c72080ff022e34640808105020e098c738812100e606146e080110d3a00842308cbe8243076404d8d6c8203026c0ec8d6d03b2017c04d80ff0026003408b8d19020215cc3d087970d16056461d81210e4604bc3cc8589087a1e7c738846b083e106c0a88e7b07ae0822090c477001a00440c4833d02a60c641bb83611faa04a2080c7970d1612c42c787911ada04b4137872281ff07640c4809b1c82061c704805f0962004c006857305aa03f4267810f05da1a64168858f0b260d346b68073024204b4006843d1ce2133c07e81851b82062472081871c12120407f85b50de218e40b2823909561c8456d842d069503fe26781891c82061c704877f0e5e08ec11c8e8706d230ec1e08388817f17a44a6409b80be12040ec84b1002600342b980ff0136163c05f81170f421e5c2da86ef0de21bcc37485ef0c7213dc3c8818902021a2c1268781064e0d742e6817506124434052817905b60bdc75d867d046e09aa0bcc24d0f0206140c0879d08860b9469f829b0ac904061828d0c817f12c404d85930892163c07f805f03b2004c00681870ae60b5407e84cf021e0bb41688181069a02fc08084f7061204863d48771047608e42424101830e06146d184b90b4238c205fc48102ea061c0c2854702c21ee43bf87a90f7618cc31a86310ba2110c33585ef0d1210941fc86950cc60a3419382e50ce20c4c2b282350536368a04dc1d90026003404d86b7022d026e17e80ff00be12040ec81870ae60b543d085b50de218e4080809b221a02fc27b810380e2234205fc1871aa1026e07f81d9030e0b5402f87970d1609343c0818509ee026c6d18299053605e4650409b80be05640ec818705aa1e841ae848102ea15cc03987f31e6e08cc11a818705aa0a4442f865b1d82402c0068011030a062417081910bd630341928331065e02fc3b2809b04f90406240818705aa1e842da86f10c720d740c48cfd1a1a0594052823902061dba07fc05f090205d40ec8013001a061c0c28189056a0d5408b80ff0f72041c67e899d1a1a33bc15b8121031a1dac10a81d3042e029c33883730f1e18c430f8101047205920e9c1891a1a06146778215133a15cc28d85a10f7a0cd4339859a831b0624686818719fa00340088185067620bc1bb837906c208c43bf81ad04721d845f28fd50abd04860c48d0d06b61ea207fc4810962061c0c281890ae616d437785ef01fe33f46868cef02420adc182858f0f4612e469685290f4e110c2b240ff830e061407f810705721c5c6d1824d0f0e0a6414d808d02f310547184121890216d437886390dde18741aa8187030a062467e8d0d19de059415b80a504720404081876d014e0a6420a808c8207061c0c4836109220c62080c18503120ce4126831906ee0d8415587770e1603942b3405f83b2061c0c285730e7e1d240c682d50e720d5c29d81790dde187402f827103a61c14080844505be040c0908cfd19de03940ea82990e621cdc17883390555074e0ec8749031a017c138873f0ae6061c16a873906ae05e4379853b0b9a0614126873703a60ae41c28da31c2a0a6c21e85c30d35074e0c382d50e720b740c28189133233f467782950cfa) (ReplayFast.packedGroup 6 0x9e60098278888b004c779444380263e6221ec0131d95005600980148873086430d442d896e12e46c24425896e35ea210c4b91afd053e00984b281f7075c5a7407780ee048c0a780fb206a082a086c10d21aa044a20dc0131ec50fd615d8f970bd20a4c32483f5034d103e20e862087eb07440da4265857a0992106c1e5007a414410681c683db0a840f643ef80261baa1f6c3b70d510f6e1858f4887af12dc52743d180da086400f9020879b086481d40ab8336067428040138b96004c24480aa879712dc6b343c5897235aa1e0c16f021d0efe01b8f03025d061e25f81871fa50eee11e85b0875f14842bf439380620e4a1d4c5590dda15821cec437022d0e561d382db877a0b6a1c4c30d051d057e26983ad02be135a178c3bf05e10d2613983a485eb0bd4765415f8692057a1c2c49d082d0e0685e814509120ef418e437388120a540be83ad06aa003c2034369857640ea1b1c39f06c60f0c2dc436586ca38dc3d28d5486cb0da41b2830f1ce50da66b1830b1af10d9618683091c990d8e1cf8295074d0d861bb825c86bf0e8c0be40a9881202a433f435da17a0eec0a2435b889204d21abc39f06de0e541d34355890e123c1d3435380fa162a1a6c4d309d212ca1a5c30f089e3e8a160c01d003e005c52e429588ae0a5214bc2c1052e0f141d583a700121414243846d0bd90d0e1858890867f31fc00f8b22852f0f1414b83a7078a116c21c433d80e201cc5f4433b9c762b040978dee867312dc7534335847204ba198c1e103c604f2197c07d075a11b40428416865b0aec41943298cb21772193c51b053a14aa13bc06f161102d6038825480cb002403280b504ee3d12192c03107723ee4103431983f60c6218fc2bb06160fd218ccb831722231c18c8f5d17050c661848b4e862710742ee42d7847e1f0479682d6801b00347af431182ae15a20f9c36103e5079e0f3903e85f301c411c8ed502f50bd60079041099a0bc61e5817c85db002c00780c302fa11b41d442eb889e3eb4369857c85cb006454d42e180322a9a092c2d102490b7e36286c681e301bc0128019227a03c216ec07300da2d2a16dc3c902f90b5e037802d209d0b4617b91068217185408542bf80d200742f2410b88420af408542ab8a4a0c24155865c856f1f2c32f8524855b091c09e42ab8ca2081a14fc1db20950a56228817c807f00fc21b81150312048c24b816e84fb0024007811284f7119419f8b7d061a2e2a138c2cd1f9509be0be826d8a0e134a135c06d0951099601a88fe84c700d435f4259805e221211bc079092504fe039813e846b12741d7421785d2138210ac01d09b9032601980c88413002447e41f580f607d20fcd121035107be0388462829b13d40a641d988b60e020e9c637065907061788342832301c47fa418d85ae0c7a0c4c03b0859059625f8164830b12fc4954181845e04c40ef84d680c30fb4030828082ff43d43164179805619041364175883e3f72060c00b001e030481341658016003c1ed824b2166072c175825904210586007824e82a700ac1c8412f80521caa096c36b06ca0432090c37f1ec9041e18485b0820b12e4529410187de135a008c4b91c910036006801108ee07e41d5400d88ee17d4006817c81eb05447378f891b6d003600684b10312123424c80f50b1a0d8c2a440ff89723ac207ec4b7146503d6258848d0932164a073c67706a6128c5ae409b83ae2eca046c2190c95017e738841f1cf500362fa800c80ab161402a8e15083e387a02ac42108463832006c00d08ee00440be848b0759004e00883ac801b12c40c3818503b2026c08080e70f72003416a87970a6e1ed402a80130f0e0ab40a9858e8027061c16a8797057a061415d8cdf05320a6c046841519f5003607a805f01ce1ee41ae8101090207642588013001a15cc07e84cf022e043c3bb82ed0d32163c3d1830903fa05843b4863909a21bc43d984df0b6d03d602f80e70f720d7404d8101090207642588013001a061c0c4857311de0aec3cb82d501fa043c176869905a2163c2c987a306ea03fc3c38327024204b407a872881ff061c0c2852f0381039e04d805f03b212c4009800d030e03fc07382d5021e0bb434c82d10b1e164c1ba810506be0034009810f087a041c07ac0f508e104860b08feb0625041e0908189020e04b439785350e5904863d485350f4d041e6aa841d1aad04160c381d901ce003400982d5021e0bb425886990b1e16840ec818701ce0b54267809b024214d43bf800d0026043c17686990f521744258858f0302164c10482d106f20d3407f805f02ea06142b981c1020a05940e981ef01ea0c9c3b081070e5d04860ec80130962039c006818705aa043c17686990b1e06042c9820905a20de41a684cf013603fc02f8175030a15cc3d387bb0ef6173420581c1020a05940e981ef01ea0c9c3ae872d020f0994481812d0cd1039e080809b031203fc47782bb00be076423b84b10026003408b812f024201542b681810a5a163c2c68781087a05e4083840f024e3d9c345870f0e46039c6314179883a1084681410783123414478868a81ff026c0ec8107030e0b5409780ff0241054e296854a820f07642588013001a045c08782ed0d32163c2d0818703b2004c0068117021e0bb41688379069a1a6426780fd0202026c02f848102ea06140bf81c103a6)) (q (ReplayFast.packedGroup 6 0x4de5b48cef003a005c6478aab0ad20ed47ba40498afa000c08585cf013604dc127807f16b6162c00b8a9d0622338415c841f02b206c41d981b7009236ba188c00f0bf60ee411f8fb30d820ad418841378afa042c2e7809b026e01fc2078db2826f04dc2c7832d16d233bc00e8017191e0b8c555458f96b6162c670801705c62a722bec3070b9e042c01b809b0bba17a432a857d08b21f2c2c78c0d001a30222c7c5cf0612026c2ee8f148afb026c2ee91370d2a15f42648bfe8afb026c2ee858f0c3601fc2be85fa8c37026c2ee8615a26e070a2fdc00d1b5d163e04d858f226e1a546d984c980fe065a1e7c00d16c90cb603f803709920cb2085c5cf060e026c30a8001079e17d42fd85eb0c3a05642f7810b06590f3e04d83cf04d21fcc30d43cf8002026c2ee861d0c360c2411d87cb071a3cdc3278ec1036618c41d0856d079d18c617a862d882a12862508dc68c3b01fc1ae861c8c3f005c53a461d96be339417a801705c62a8230dcb5b1b52005c1d08a9c8c2b026c2ee86150bea00bc2fd85210bd517ee04d85fa8a4314842f7461581361854014802f14860e846014615813617742f486490caa1f2c308835d0c290f3e1e78aaa8c2b2ffc440856d1b6518461348da88bf70ec42f7c5ef052e15b46f245f598060a5c60445f196be0a5c5b245ef9b9a00346e445eb9b520a5c6d745dd80d601bc58345d396ca007464545d18582289c00c8b2089931a4c342841d0991173e2a383c28b9b005c5b445cb8786026c7da8db687870c1c04d83c31b71171e0068dd287870f0c04d8c0104d2369c2078dc10b8e0ee42d786550d620644443913e8b8f00346de45b980de15f22dbc00d154d16be1dc8037224d163e89b858e8afb0ee404143c3813606ac2be8c0116ba36dc0178297078636f41cf85af0aca00741bd8c828afb026c2be8da718022d742dc80170b6d16e601781ab05f216be2d785b787422a7a2c5cb5b003a32022bec09b1b6d128625a8dca85eb2d7c00e8c8485e301e41d5807909420bc2090c3b708923bfa07ec07920820f9430482f5016e027206ccee90242036204dc30701fa026c25c84b7010a2ec207ec09b09c603f404d807d003e01ac847857d006e12dc2f2860d0a52332c14c86428afb026c07e801f0ac301ac01b807d018904460ab81108abf0c2488a450587e20cba271c07d08c111be1f88546813709a404d4137806e04da215c4b717210c6600f913703ff01fc0e1c695032f3f5c1d64137883e0564308409b81fa00dc04d859f0b72156400f85e90432007c32a84b7038630d42be8c4d08de058c627409b81fa00dc04d818f047215840cb81d720a61914328803705f2008409b8529081a2c9a0cbc037174a2e442db840b004211bc5d8418f896e393c20584f08137156407e803709c608e4255858b031e075c82982f90c8a191c78586511db2163c04d800d06320c240ff8197051d0c662158b9281372e5c04d830908363b6c5dd418f8632003401b855f175e193c0c78ec1032a253a271c0fd09c614122dcc4b7184d16de5d2840d1659026e11c8037071606ac263809b00420c648298f0b0b1e28e459985b58746104c1bd859b88b60e5218cc3191765026e01b909d05f2163c04d44f18972396a271c55909e2007c2ac800d006e12dc2718e588b270d6c1fc458f8d2a451a278c01f226e1a548a384f08b1708e401b826a8857021c12740a9885602a22c2c06b00de2c4a2bfc4b71c9d15f661a845918a1157e11c855f04322ebc3e58b908adf10747b540fd84d203f22b6c4c108c904e603581388acb01bc3f040fd860e03f2296c41b020913b625b8c4e81fb13b47da80fc8a0b12dc5c140fd8aca13b414b85590a0a15b4296801f003603f22b6c029005e0f5a296c5e90c92195425b852d05f22594626450589da0a5c2b28559096e1412296c1d50ba614b451945678052171a282cac7184e141472c4565874213b22b0c01f0a91157e0c881ff061239f22acc06b00e601bc58545578052292a2a5c4b9096e3a52276c30709da007c29d44ed89da152c25c84b71d2a0e04749454b860e093c03e84b71736391c620854984321a5a2a3c07d08c20cba276c4ed097212dc0428e948a7712dc5cd452d8432070a276c30704d214ec29684ed005e141a276c23b0bd209ac32484ed1735063e2f486490caa25940c78eea8a7701ac0378b0e8a7300bc34b818f05f114de25b8e6a8a6b00bc17c452d9c8e308c03787ec87870f0c22d8fda8a5312dc73a45218bd20cb2283c4b7188114160ea85ff114513de25b8c4689eb00ec1f744e988120e52270cd35098a34ba258c4b11b1612fc6a844df9a96130c6c344dd9ae613046c344cf9a9613146b944b380820052258c4c309763532257c4b9081635d2254c4b91b1111f601b802b150d0e7614d847c817b05cc1668047017a04541ce84972065129e021843c849312dc6ac421d896a34e20fac31503cd01ee0fa8047049201ec87790b50439128e816810e8853360c25a8d8882ab10a40aa848b0751126606e8014892712e46ae44918bf61542242c2990519004e009855685eb004c17a434d80260d321a7c013069d1206009910e88ff004c50a435980260d6223bc0131da511c600988da88d7004c7e6446580263d1a0b1c01302c5118e0098f2a88af004c76642e380260b8a228c0131e45) (ReplayFast.packedGroup 6 0x317a35ec3e901391aee35d8019003a28b235dca63002e2c9a2cfc59f14c6006c641459f8042167a35bcb2f002e29aa2e8cb23002e297a160c5d10582006c0108a208d6b08e445b46ab857600043558f008d631a9c355c213122d1aa6583801d17811a863508a43004228f2350c01b00322f0234dc69b0036007c50f469b9486005c583469980320074511469794b2005c58e468b94ee005c59c468995aa005c5c8467f9562005c5b7467d952a12d454846778ce628e400e8a6e8ce7005c00c8b328ce329a425a8a6c8cdb2a1c00b8b448cd72aac00c8c8e8cd337ac25a8de08cbf037c00a464f8576245a325c6490caa2092320cd2d096a34a21d9c3b31a1118e668b84b51a2918de17d900d036918d674284b51cf918ce34b8fe10a69188641d87e681ff18cc25b80fe86230bc46004245848a188418841398c6204e20d8c1b1097212dc69346339bd212d46ef42458c4236ea0f3c13d048a079a318c4b5096e302a317c4b51855188625a84b71b7d187e25a84b71b61187660c84b50816306a30dc4b519f510ee21d81a48acb198432a85648bf712dc70145ef896a12dc6d0456586161a82054c06901510e66017856485ef0bdc1cc42858cde0a122e9c4c3124d173e0c5803e82370f9408d410780e6041a09cc139180d171e2e38d9c8b9713c46d645c7897238922dbc02d0fb116be551801716c113be0008f7907ee03a4277459f80322a7a2c7c45714c912ae25b840b095509b62d0826c895712e474a41fd803607540fe43dd87ba064c3f341fd895617a431f86490caa198477681fd03320a1c10241fd833e07f41474563843217a47cb863f04d606b40cf44918922158a2c4c01f00422caa2bec01f00422c9a2b4ca55001a29422b0c01f0b3d1526573800d15c51486623840d1795145e727840d19551416748840d198d12be56d800d15ad11ee25a8e3e88df12e461c436d8a1e16841b6445d897230aa213caeb001a2bb2202c037080a40521e7cc35078712d461c43bb896a310a1dac4b71cf90ece4408d0c82df10640b741f183e243821cbc37f084e11d21aec4b719810d4e0cd819d05b10d3e729847b1a090c9674684b51d1d0c660068acc832b066c0ca862e862312e473f4259896a3922110c4b71d49040e25c8102842312d45c84179973e12d45cd4159897213b209cc4b9189d040e25b8ea281370034647403f807e012628b867f07ca0dca01fc3070a8e04e4024809b16c2301411c803f02062a8c00b80cd1ba2076c0bc41038136012469b8211007e026c0248c0502722d84184810307620ad415c8dd719ce00ec2e3802f00da0eec0ac801d0dcd084604d8049078634da01fc139013601246028239005e2d840368211007e2a8c00b81071a6d00fe108809b0092371414b8dd3027234dc6028239005e01b43f98107071a339c00e8dd7190e1b9c01f4211813601242e58d368273026c02482691b5503ee00b9038815300bc00b80cd03b6099a04dc2210b760c1c04d80a901f6084458240fb8442026c0548211081a2c7c01080fb02710886024809b084905161b184ae8153026c024842508ba02a40a28bec8153026c0248221084a02a422e8145168d02a601780a9003e01a42188cd9081a102c15c86cb1f2d088604d80491aca11740a282488153145c22e80e10152101a024c30708de08840248b4306220964110804917d20c6400b801d150a31b4230808708260d7c2cd8d3a86330c44024822117d201b412c825510f2192434a8d33118e065c69f8087001a34ea188c0490442237c127425984420124188822100922fa469a8b431a66096400b83a11509096614b8d3b04b20aec2b68d3e86233ed469a4221844201f4230850504410be65aa800d16a10bc625b8c3485df12d45fb422185de012411040fb806e03ec17c42ef85de012410882f1063201a40e14211803e0842178c01f05de00dc0248bed00d2177c3438695228e357c83e800d0d690bbe0248138836f12dc723413985de04e400f801b036d04e609c8221896e2d3a09cc139042315240e1413983860bbc034835d05de0a5c09c41c3896e2fd20dbc3a1144904e66ad87ed1ab104ce03883ba81c701b4582404987e2012417883f1009201f404d8133027211842e880e308fd04e61f8804900fa0d3c1974133827200dc1f8804900fa04cc89c81c282670fc42e781390266012403e809b036e2cdc0358614836f04e41f88049013606dc1108311144e2d8c03e83ad07561c941a983b721060efc26982330b120842188c3f10092158409c422187e204e401b804900fa026c5ad8a9d07f63bbc0cb41b787e20c4209cc3f1009201f404d81391f6a118417a41398092173c04d8139113206dc7da8ce4836f173c09c80730092026c7da81b7154200a42f484590caa1f2c2f741398092173c04d82211f6a2d7c6d4813919c90886024807d0b9e026c7da8b5f1b5201ac1888aa1005217a46e386490a4204bc26d8233042208841d583ad0b1244b42694311809206de03e82e3065d01261838048836333a425a8cec809315f404d8049026f2c1c00e8bc1082a042e60584b5180d01262be810b0716173c04d804906120ec408182b50572093c004800f026e06c40db861f166d06de0ac85b7002e0f3a0d8c09b001a06c46758ebf0b5e19520d8c1590ba63dd420c862082b30ee41928495072d))))) (q (q (q (ReplayFast.packedGroup 6 0xc1c6f08b6b053e1c0432446bf981e2ab4012830704be42f45b58233076e06ea332c30705811776642801915410fa601286b6820f041c5564227844e0b02172c6bf14e90b0e1728c7e81ab3f4416183e901a909c6205871081c3038425941138986011c138811305a20c8205cc5dd01722d0a247c48f092e01421f6c3ad07da0eaa1cdc6e707361992131c2bd04c5153e1838b60811701fc04581b90a9d0f6600e8c90844f089c82483d920cd1c461d588e902be0fac1ea41bb80d206ea387c0690c551c3613480e68e17113c18688ae8dfb01c40368b068daf00c41dc8fa0896701f4259408f8616023a323cdd5096a37422e6c5cd1555187e018803717f9182e018802b14850f861f081ce892b0ad424a41bb802e06ea201c0190b610d2e8308652820f006464840e781ce041c2058646820f039c0838dd302c20d2c0a58de5028e191a1a5c03100561c4a073c10701ce369c1a583ab076e11840b0830716ba01b4473859f20722a7a1a5c07d010e3002073c10701ce102c02485cb08160d2c1d186fd052a12b447c83a703be0ebe84b903e8697102c193807d010e302c5f48a43081a00ac5e0852500ce01e434d9002864f102c1d6815f07d60a52073c10702c2039c6d58327029636cc46981471b6a36c41a58c8108c2237c18683ae8697039c0838dab02c20c9c0a58db3028e36c44698db510a234c2193c0310e19039e1838161020e0d2c07388d3064e1c445b08d3708c20eb44738309190e112438e8aa2864f0c1c0b08403064e289c5b485818056052a201c8e708fe021c30f8c06864f01b41838729064e01f4043869b148630341c6c02b0e110c9e23083ad08920c9c52e8a8508060c24305432788c201b4015862b0242198464785251a7d039e1a58307020e058407387111baa37645b0846111ce0c2c036832715460a3c315866081cf0c1c2c0838d16d60c2c073807d010e2c1a073c461075a039c2248ef08b030584473847f010e302c5f4871706120ebe22783af08990e361c685810056005c35b845f00fa042a2c0c58108c2151c0438a428b032aa452e885115090e360368aad0056005c2f28eef0e2a065a1a5c093060e041c0a3816106961c446ec8dd716c20eb4473830b0b5a01b42248aa30b0218ac36b434b860e041c0a3834b16d62da41858719083a1c7c583434b820e051c0b0838d11ce1c5c1a5870e871b041c0a38415060e0e34556870b15551c7e82d807d03710e36036838d083a1c7a395c0170d391a463488fac871b00ac1c6472996ce37545548de90e4f01b4391c02b002e1c2620e8ff88d530c3438242b7861a08762278ef4820f1c8c083821d1b3e0adc6de438d802e3fe215bc03f1bce0c2c01b840b1ba634ec22f844f00f22d9420a809f1915087610e8d97020e1c8c20a840b02c21c246cd8c7f060e2d6415b80931b490ade00e806d0bbe1adc34a8bfd051701f40cb421d820e1054391803f020e102c38b810708160c1c1c584eb0e4608ec01f80370616117c033807d010e1aa42d841078c8e171c0838723081a0872083c7230c8e041c2e3821d807e117c03e80870215041e1c584eb0b8e00dc01f8107192237ac15b8d40820f08ec18587270516145437e83070582041c10e428b8516323c1c68c6c851708ec15b829d051634fa393c23b191a34f41c681071bd2006428a86fd15511c8e6d38d950e4610542e54723807e36d401b8c810e4236ac1838b5b1a621fd438247218816172a38fcaab00561c0a384c03100561c2238ec02b013d1c6e6478d3f013e2da21c9c3b907251c66018808702411c5e22f871580fa021c6074713954e11fc604470d97fe00ac386470b8ae60c1c22f807d0e221c2c1a58c8b1a762d9418786748697107403e85ad010e0d2c5f4470b99022ffc5ad80310e151c4603e8dd31b56021c602470f8ae637946d9845f00fa021c606470d88fe2a72266c06b0add117e1d688e9099a117a37cc40b00fe057c1f5908289d736dc27586f91b2e00dc12281631b821c94600830716ba1c2c20a8c828e1701a420e87068e132ff423f8a9a842b113c10a4121875a04841d54707803a3fe2381cc8f1bda34fc5b487030e0b113c04f456f889e15ba381cded061e34fa380c01d0ccd1be637c8db88dff112404f46fd87460dca37dcf171d86253a275cd97007e1bec1f88db71b7a34cc6e182691b4e13ac32a8693032e021c2a38c008df736dc37c8dd30a8e3014127807f010e36aa37cc40b0489187e31880870c3d0efe1dc83be8def0ee411f83be8d3b00ac34e46f58d96106c65946f384323ffa378c23d004a09aa377c6611165179e01785e7118d191611d82bb0c891bb618580328d5700bc46386ab0bcd1bae017884d201a3e5a374c30d0ce900ce15c80330d61172625b8e1885ef198c7858843036907d618b824b03e907c61cb81f105ee43821d4c3a90b9215c2371c4d30b6607e2370cb6303b6289a36ecbb109722d8a36dc30b06123372323cde3096a376a322d00f03a2405c32286470ca23b648098eea8bdf12d473245c78bde171a369ce65096a397223dc47b1c75172e30f85ca811f16b404746b5805e1ad22e4c3770b911b360348071168d1b1e034807116d90116037830d00891b1614c806f061a3d22360c3090265011601680448d6f0c2c09946998d6e006400e8a348d2f1a6434b46bf8032) (q (ReplayFast.packedGroup 6 0x12e483d8465112e3e5c69082bd1d55035600581ab01aa06bc03f8031096e048426f41af8716119444b8580827f1a442428213056a083c00780de821b335453780fd877240e206fc1cf021a0b4409540d58cb207fa005c1b70886002c6e381af05ea034407e400b836e110c6018db701aa373c005803d01be36a40a681e7027e002c173c03d0371079e0db84430c5906be25a84151b9504fe601802d19ca34d46e38c8500f612fc0c2851d03ce06bc6e28b5f028636a42278851027e372c10985a709b1037e0db8443001600f41ef81b7088636dc06a8dcf1a6a002c60180e5007a01fc17380df090621146e243df82ca01ea005c1b701aa110c6e78db7001636a46018d350bfe011c67283df0bba1f1c1f043df9b6e373c18587cf08920f7a2ffc1b7088636dc06a8dcf001636a45508ffb1806053400b81b916bd0f862068dc4837303441f7414d861601c435b85b10bca1c5c1198ed9097e0f82005c1b7088617fc6e2807f180603546e78db71a6a0534005804719ca06e420680fc829b06dc22185ff1b8a01fc0a6865f00f506e618681b90f9d17fe0db84431b6e035469a8aa11806373c2ff804719ca2114104801716bd17fe550807f029a01ec0728c031b9e082400a8b5f0906005c42241b7888606dc29b454b824605ce0b982cd021905063128ed902810c9e227830d064d066632a8661051e066410244f980c213e2283c30b091317a48108661125906de18381b6841301e482082090c12103435e8294841301e482080d111ce0fbc3048209091243ea24ac07120d106de0db844301aa12dc74c8b9b0616100c14c854b082a33020dbc44304d206da06fc0df11cd05960b282e682833bbc186844f1f86050414842f3804a0bca0a0c4950281133e06e83ee85e701a41794443852e131406a815105c3134c22188f884970fe420984490729035610d80d50a0e300a06ac21b01aa128420d84bf082a01ea06ac0d50436092c170841b097e0d761d185a10b650bce066826685c301c420d8237097e14ec10c83330bfe195425b81911d25092e10d854a81eb17fc32a40d581ea1c7407a80d4827706ec170835c81a3003c068904081eb058417980f5027636a207ac733180601fc4738d35154201bc7fd846100f603f425f824b083617a482a80f50ddd0d760dd8c8a85e70bcc09d81b685e70bcc39885070e6a01fc473843106ba06ac2a5841b066612dc74680f1099d1cd614c835c83eb12fc12581f520a91cc6398813b0e6212e420a8e488e67012c173473185ce0024230472f805a009c525472d95ca12d457047298042006c537471f86c606da255c36309551c7629b8db68e37061c1224719897212dc75947178e1a37222ddc547020f16ec08385468e2b0c346ae446b897e11aa389c4150489112e2258d1e8de7007c00d8a308dcf393c370c4b51ca51b3e010801b14cd1b263868da88d7f12fc0a746ada002071a348c2991fbe12122d9c4d90b66134a2c0c4b91b1e35d42c08a948ccb06ec6e946578376379a311c06d0aed184600f80211651181600f8021166916de7d686cf109d153e430894c89c301cc7868604865f0c2c19744c99c9212d4723440380da1bca193c3270d923bd21ccc1b71b510d1601580be865f01b47d3432785320e22161c44f061e01cc32b407b80f63722155c9af10d5097e252841683bf0c0426b41bb89b601ea0bfc025026503061e383a1060e030207ec5dd05ea02f601e83ee80f71c340dd807b074201ec38680bd007e366401e80fd02c20b9a07ec70d017a36dc6428da9065e300c69a870d0556024c6e5407b81fa01ec05e803f01aa365a07ec0fd05e601ea0a8c1df02fd03f607e807b017a086c01f815084370d5c08d821a82a336541618bfd15361c5c697413b916a172a07ecfb500f5035645a824480f71c346db8dc500f61c345508ffb1806177469a87e90d821a542648da880f71c3405e825f00f600fc6cc407b9b6e06ac03d84e11f0a0bf464280fd16be01ac0a180d502ae04ec311865d051e02140a8425f8e1a34d46db8dc501fa36a45af8309190a01f41d684491dea188c34783f8817b1c3405e81bb86c6371c1b181af896a102c6e5410780fa0c9a05ec61107421c5405e8db91b862a7c2cf8c011a6600940378690817b1c5405e8c871bb22a8c6028d3700320094037830d0d8217946d586250a9e210477a40bd8c221c540838403037602f418382c1035e2f0463f8345073106be16080bd089e097c38c8a9b148606bc1cc425f858202f43548b59160e1b841cc40bd861a113c03f825f07560c1c11983b70d5a02f452e8bc10e022c8205ec8510cca16dc35f8025155602f453a46bf9816051c606466590a20c3422786a90e36051c5b341bb8c221c540838a8517d200943328d2f047e42f41db81bb060e2d0a332c02500fe097c1d5830704660edc0dd8b42880732446078aad0d7e1b9c6d241078e2a041c20186650e251c66012802917f91c4e54e871314851996332871919021c5c5e04719860e1c6401286e9160d1c662ac86a90bd22d6c58386551111100e6988be9150a31b44f2833d047a00942014107955a041c6a08c0f1b6a1c5e01286c0835f0c3437086a91dea06bc311865d05211c567da86118e1a373c6e28d35065e300c3088713889e0d2c444460782c2181a089c2cd02251c0601281ba8dcf) (ReplayFast.packedGroup 6 0x26e048809b0b5e03c4160800b0716053620a812481e3026c0058031017b002c048870d029600342e6409b8136036c048800b00620e2c13480bd1bb236ac069814c817b0574005409b80160244386838b017a095404d866104d203c46d5816b061234da0b5c4bf05220ad42308009074a073c1f5831a81e300c42f28eef04961c3205ec0910171026e048800b0e1a3e2c12a866104d2026c6d58dd5190e149469b409b801602441348031017a1c340a5809a817b0954330870d1f1600c405e85e51dde1c3469e91470fc60fdc15a8419051234fa05ec0310e1a02f4292800d029637a205eca9d1b620a740784091812205ac1838560812302440b5801f060e10aa048c091017a06661d18198817b02f40b58307003e09a425b819d03362e0c2808bb4817b234c05e419f80f207641d640bd84d205ac00f80010122002c0b088e7017a067c7c584b70db9067e1ae819f010e172a0cfcbb702962e9a0b5c16b033e0bc20ccc1c30331067e0b58091035e1c6c0cf41af8016036c0b5815d0a5105ae0b58091035e0e8c0e1c29509d106be0b58091033f0e8c0ccc049081616cc23985a911f20dfc865416b82d613dc0b581990386024401e8165097212dc6138c4f0a9e3e2c629419982d6070c0488269097212dc6138c4f0a9e0d74629416b8016036c12a84b704d20574727894d1af5057601885df0d2a0572099c3a3026505762c98082827f417c1fc41338b660d74082c5a3082d036e033824e8123024406d859f082a04fa06dc105012205ac00583c515162fbc06d815d0a2204cc35f8d6882bb2fbc54580db00e200c42ef86871aca04cc6b481630bae35b2099c03103f604cc378815c81b708dc5a480db1acd05ae04882f1027e102c09f81050122002c018816b028e067c745830f060e06620cfc4b700e63a0c2b78e7483330f445cb416b9f1616e41da415d860e09ea09fc0910489049685588f8820b02441e58091020a3084092800b0122102c03f8a49005630cc0a38c3b083a0c4c0f488290bbd0496048846e820b002c0488269020a049471c85110d7e16e471e41258062196434381470bae3902082c09104d2231207ec07f0062107419440d1860e2e3a048c0d10122006c00f830714490346048800b01a20c1c20a82c081b303642a08ee881a30344183840d05810346068801b003e04fc14d83070de6113451d40d18092034418386f281a3006c00f8001060e052c4698a38812302440e180fd081603f404880d10016041409280bf80e602fa082cc25148e00ac0a58147185903f600580d101221174039834502090246048840b085a002c07e867b129903f604880d10e41036e0ee82f28123034c00580d102ba03f40b58415084200c41c5849300e24274059817b000e1a540cf85f90bfa0a6c1838b53019a086435c8057012211a42bb80db07ed05ae20a81ae81fb002c068815d01fa05ac212800b0062092403885e90166079c14c8c771f1631f4185819883cf02cc01880710bca3b6425b828f0616360c7c581630296364a059c03100e205ec300909d0d661a1c1dc823d02660e4c7d284e5060a02ca0b5c15d01fa10840ae80fd073a00c41c5816b0926067e03885e51db20a3c18584a9097e12e40a78d910a2616020b5c031077205ac24940fd835e03f433d819f129a15fa0cfc67b129a00c489e8695033e0a6465684bf02c61bd44528cb0833f19ec33084b70712079c0cf8e6302c6399a0f3c031227a06de34385d6835f19ec4a684b709e103f603780fc833f234c72e415d806205740cf81af15122a3c549807102f63b1c25c8a9502c6175c54b41af882a19ec25c894d1595067e01883b90b722a245478071047a3e941358a73099e28920aec03102ba067c5448a5b152601c414c85e51db212e41478a9506163e2c54c419f806201bc89e867b0d2a19840db819f1f1615541478299035e299c2b78a70836f29ac2af8ac8833f10040cf828f0612451c56241af853210040a38a6e833f0a3c184855506322b220aec03107720574544816b80e240aa0aec3b9006201bc3608fa1158a298420e86c5159a234c567413f860e28da068c0d301a104360158a3e81a301fc23080d081ab01fc23040d181a2002c0b280d481bf00c40158a5681ab0e2c03f827108bd034611380d5021a002c06a80d1147a2efc06f84c317a2107434e806b11362c0206fc00b01aa03445df838b01be01ac2798b0081bf002c06a80d1147a00ac06f40d181aa0344086c4b9096e313c2058c4681a303540e180d500160344261810d096e226c2c2410d821a049601583d6821b01fc2ef831309a90346086806b0972035444b812501a22c5a092c835162d043606a800b021a00ac296410d87e20a6406a800b071617940038f9709723b6431e82b5051e073c17e8247027e05ac09288d3112e10fc5f182b10a05037e03f85df062612e4232889718b503560b280d501be10c421240df81aa002c03780df0862333407e8a6681bf002c33d8661021a035414c81e7053219ec330863f00de00c47cb828f056a0bf40e680df03a2003c0ae819e821b035408684b7009235ea086c0d5001600c403785e50c2606bc26181ff021a098c0db41ff8cf6198414c81e7897212dc14782fd0986415412383510baa3a8a0d7c00b01aa01bc01881af053241ec44b852a836f296407e8c66835f))) (q (q (ReplayFast.packedGroup 6 0x4b65cb80a915b501de73a8e810d121c2201dc1ed082a088c10f8241027a0c5c2e0803b05aa01da06eced9116501de1b8816d02e212b4856403b81ba048c171803b025a01dc87085d9041507c65fc80f317e5044618486b481ab30940798c2c814f103406a80a6820700bc0fa40a78356104c0538415044e098c2a381f911f20acc11483eb02220e940be83c9072a07b41aa848b091a0c0412b851905aa09e41b840a7882606ac0ff81030a8e0c1c20a88f901fe0fac0888509074a0dec1e4839503e20d54224848b04d6095c0538e4f069e38e2053c2710bb6103c053410383fe104c20a88f90206044212bc4bb09fa1f2412b83590ab5044605890cb06fe16a2081c5470206092c347871902b2044421641f1882a03742598123007607c211fcb85047e2c2a14acd1b096a3472148cea1096a3aa2144c4b51ae509c636c8d011a1e113466c426b9c9a340c7228c231c6e1f1c6aa4263882a104c0fc88f90452432c1f58395074a05f4085c48d0215092662484b5188d091e25a8c40846f39ac25a8e6e846b0eec6204231806e390c6178b8b159e015e03480170dd6015c7fc4227882a03fa107c0170dd5082656a8d670d1221b473e42079cf212d473a41ff8a8e02ba0fec0170c4507d601b855683d306ac472833a83cf104c1af41d980e2179a078c16b01e1070e00b82f2835f1ca433541ad8c220bd20cfc39f05d905ce01a872e80f71c3403d416b80de1b320b2c3370015057e0668d9a827716ec00541378316002a066c547001502e601581fc80ef037403b40af815e0334602840b0171042e2438188819b002c05780cd1806187c38680b902c6052c60640cd815e0e2c06681bb0be9033620a80b9821602be05c80af019a371409b82970cc904de05c80af0016366c01f8415017202bc06680ff1b8902be00580af019a366409b81bb052e367a09bc4150016171c057c0cd015e04dc0af803f00f60e046e7807b1b5204ec6db415f882a02ba09dc31f02c6373209bc03f052e033409b81bb1916195c6de802f060e17c43548d3a826f035414b80af082a06ec32b8dbd074204ea08ac2bb1dbe4052057c03f015d04463288846815f02bc07fc29711f2432c058837f11e902be0b98111026e19a405785cb063e0d0c07f81b10236045209dc1bb02761fac6d740af819a373c6d48dc90616081c0578d34826f044403f813700fe0e7c841815e826f0334230807a8223033414b84a0819b02e400580cd0222366c01f8d9b1b72376438681631bae0c7c6d5807f0e1a058c6eb82bb006220cc342838f02ee0edc673904116c20e6c33384450b5d044613480cd02220334018830702962da409b841502ba0074647411182c61c32066c00b0b8e00fc05c86470016171c1228269060e03346d88deb16ce0d0c3f5830b002e007467686fb155232342cc81d10076048c1cb90e0819b09a425a85cb1bc234e442380af889e0d2a02bc419056a00c400385f70bc6180c066805900ae06b408c8111015d02e620580b906c6128205cc04902ca1c34018800b060e102c240840d017209a40cc82c104aa19840b5819f1b2a368463f85251a5d05ae0b58d3e833f179c17d8db1053a32020b9c00b09d505ae6f68de9191e0a741c4416580160d8c275413780e22382078c55917d902f620588f907d60dca056ce9b096a3a4a04dc07317a90246000814a80c701c40348b88808b04840338708801705ac022809100c6369c6dc8c010016026c6e180ad008e338c69989e508cd02b605e80450122018c6d3809b1b8636e40058c0100e206e45ae8017003a2a7c6418d3313ca02b42338dc119c618a42a540bd808a02440318da71b72002c6008031213a06dc6e081470489026e048804500161c347c5824480c702440228063007a2a7c04d801716ba03c4104409b812201146dc800b01220114031804719c6107c6008031013608245ae806910823daa04dc70d035e34cc07e8dc080c7002c04881650e1901160318045013602f401e840d0d41026e031800b01221c3402280bd001200f434d809b099641041d68ee9079243ea05ec091008a018c0dc8136813702440228c0500c6000407880bc80c7034c022809100161c340b28bff00c6303c185809b05ce301c5838199180a2fa433a8631082a2f0204dc0450122002c386816517fe018c607860b0016024438684bf067a0c2c2f485b10cc20b7a031c1c30122002c386846b008a30147c58c0b02ca2ffc3058a4301e22c1c37e862b0bca19847778be90a4a092c5e04045808a06640cf40458016024404d803d008a051c0b081d90ba6018c0b941d98c8e1b640d840458016024438681d9013600f40b282e7006212fc1d186bf02c2146420a831d0a4610441aa83c909b2134c1ca85090916123411884fd06ea0df4119804521fe0ad40f481e7092a37620f4cdb51b562d6c69886e91901011601882d3008a079c6eb8ce70d4634da0f3c14b0e0501166da8db31a6233842c5804483bb0f645b541d9833e070e00580910e1a12fc006803d05ce05840e7849d08aa11cc11a81c307820e9c2698063075d073e2cd835e838707d4006803d097e115423983a709b2134c284909704620dd42a141af897e11920cfc09b02d7002c048870d0d7e10241ff8394815b00c420e81b71e323d3478780ad1095026e183809a81e3002c048819f0e19) (ReplayFast.packedGroup 6 0x45614e823680af01b401d8a6515d22b7c18585650c4e087454640518032005c595400780a20a5c01d80070d76015c5be8fb51842199c32481e880af00ec00386bb00a23ed402b807100da2c3202bc297005217a432580c2800f014400380290076045402b8fb501e20a5c2f486490c6e03fc2b68210822b0a5c014803b1f6a03fc2b681db00e201b45808b15022a2c5a0edc0ff0ada0a5c014803b04620a5c01d85e90c92198432586371d6e33542928d8a80a3001c01d80510092067e508841681c701cc0714105820a02c20becb7f170203cc5c440c38c6630da03bc8d7170d01460928007800e030c0be8b7d033e05f4014800700a21a94061803b0d7617a4324807682fb030c3728029000e014435280c300761aec2f486490c963ed461b83351cf9030e0038051018605f47da80f082fb00ec02b86a5005217a41fa86490ada3ed410840c381b61a94014803b0ada08c42f483f50c9620646c54051800e01440618b7d02fa067e0348fb5184105f601d86bb005217a4324829700ef3ed403b40c3800e0144372800700a200ec35d80290bd2192c14b86331f6a30da028c05101b6030a067c3c7033e11c2061c03b00ae00a42f483f50c920e7c14b83630a8e1044067817d0236030c108405186c600a401d829702c2093c2a38357073e033c033831d0236030c1d3848d00a2076c00c80170d321a5c2f08b3483b7188410f412f986230cc3848c3a80af006400b8b24800f00a401d80570d7608fc20580071c6e38e406d87091c82032e0068092800f10442058263000e2e3c2a38b0d015301c40ae40078822102c2d08029007601b42ef8695000e0fe422485c30126016e2df826e800f00a400385f70c56192465b8e7503b603ec3958741015204bc434826700b60edc20c8d13019630ca131c5a1005200ec5c68e69196a01b47c985e90d2a192c1fc8e6d089209bc2df85c2847f102c13a40cb84660ad406540598c66151c618405780b2015a118c6990c8a19ca02cc5a1016209b41d2405780ae08c45bf80db00762c9400c8029000e17a431083f50bee192459d8b890a1a118c5c181db0d3a40e4434812f00b2016c20c83b7056a08cc11f80cb81960464131423181b600a401d823100322ca459a830b11721a640b18b1f013619ca118c5e90cc21954217856516ad015e06d840b04e2005c31080571c9a395c68785470461015e00b8029007609c42f48649000e17dc310805703b621a415a8283015203ec34e805b076e106408c8547075609f45ec42838052391465386a91aa9015e0148d071c8e393c02b8547184d09d61d28411093e0f942f6425784ae3d22138c017005201b42f486490aca18dc40c8d930a1a118c014826b8bd2159432588191b19098e1c389c883b32be40ec8a50822b2c6414e823b0229096e2f4866106160a3c12bc69f204109062408a38847301cc405423794762a642aa806d1e9108ae017802914ad083e01b820e825304a423a422789ae142c25289d921ad05b6180850d0976171427e84fb07ce13441418530816f0a9411581a8814f029c05083ef208202dc17f409b857605b2037c06f00e2026a037cbd900de3362111c22300e201b4581422390ea2f6210fc5e90c92087c3258d2b118e2f8210fc3b317b1084672e8acd185a0a7c730420f805e30fa105c1d10a69029e14280a684130c040d240a7a0820bfc873860880771034053803f014e037401d41f795b212d456a412d84222e5203bc1e9184100ee01d841500ee08da01dc03b014e037630c839f06f6116c1d3403b8a8e082405381ab01ba19bc096803b0c7504b606e8209014e06ac2da84c704b604b206ec209035601dc07281030112082c100822510ce0a4c150891703ee0aec13a8ae7174235dc1e980dd07f502261178131219a135c04481f68417040c10782dd043e0e9410583e50d2a04fa10fc505187e0ec46b8420f9c96308c5618b7f01e20aec107420b85ee177c57380171741082603b80a7082a14cc2b684650a8e063426482350222137425a8d7483eb0a246ba40778a8e01da0b8ceab096a3a920b6c309006e1ac20b5c9290349035607c8061014501de18380a70b9e02bc0c680a70b9e02bc1c581ab00ee10540f681e70b6a096c2b880d5098e04b6111814e81ab116c28985bd02e101de06a80a70b9e02bc01b841502d6003423d86e500ee0f0c01b86e500ee04b456980a9171d04b63728037025a0244384416b82d60f0c0b5816d1c7a1bdc560416d896a093c0438e8482d7082471d40d5814e173c057818d014e173c057816d082a00dc07280d5082a03940b581f50416087c2f780f31aad088e0f3845b03da02c41d383550b4a161c2c1849703120b541b881df011204f210fc415022217bc07986e083eb07d472e80f30a2d035606a81f1043e206425a868518b6175c624421f8b9e02bc29080f318a1082e3558111096a363a0fac6ab0222361a0b6c0a70b9e02bc289841502da07b40c681e708b616f42b88171a26216342d283551e7a156a0b6c0a70b9e02bc20a800d01ca06342e780af02da05c4177862f061212d445c8c5482e32fd462688bb184d05b60b68171022208e421483bf0cf905c60b884b5159505c637b80a9170905b60b8811102da145a0b8c16b006e35646c18a91169e1c3c325416d806e04445638e591706015c1dc82d71a0d)) (q (ReplayFast.packedGroup 6 0x2360b08135036614dc003803b03b201f423f8725011a12dc06880130c2a01b45c840d180fa1854036830707da2cf2046ce7715a6075404680d083b3167c22b857c836707ec0038db701cf1c9407341ab83aa06cc32481978d26065a0b4caa30032321a09ac40b0269055e00381ab09d504d6003824481b318140ee40078142001a019c079073e104406c4007831a001c019405785862fba019c0330076015c09a8ca480b322f402c405782ae015c71b8b7d1c7200740b441578816055a0bec585169d0166180880300b1055e1348157014200ca0abc15708f505a62a380db02ba30820abc0a102ae001e1d0800682af028409ac057014206640034133826208bc27c4089845e3f64044412f826208bc0448fd909f1040600c801d145d028633780a081872dfc0358d54814f04f428481de80a301440618a668143028405382ff026208bc23b81010501045605888f703f1044625a8c5081c701c407140f394ca005c59440eb806e4092061c051003a28c204dc21303f1016609e830103d5015e019805700b22e3c5c68547161a04b41278087172602440b18b9680b300ec00e8cb5196e32e42a38bc7096a093c65e8087197602440b18cbe80af00cc02b86330a8e2c3202bc03300da016401b85e90c9618cc02b8547025d015e2a380c302c60f3a019c0070742001c0cc80330076001c04d817d17020764019803b00ae026c5928b8b00062d1c13d844f1f5a113434780eb10b5026e0198057000e066401d801d0136000c0008ca901e632c408881d91965044601d8ca902c2093c0048fdd18de106420f830d089e11347a78c630526055c25181a68137329c00e8b7e80af001c0cc803b0066001c02b809b006e045204dc03b1c8e04cc0e7841104b1015e06d803b0066015c04d80370bca189489b8695228a0edc1d3844907f232a45c088ab1cad026e6ab854702ba2fb202bcca716fe355472286e91c9900ce00383a10066012404d8003000200ec02b82bb0c9e084c35383090222007463880f318e504465a580f31699015e0038033009200ec02b84db0265015e00380330136012401d8057003a04d4088816903b3003409941698a8e2f4202bc033000e012417c811100ae151c58a4057801a058402b413598ee003463d41158266093c03381cf205611b409a409b81b6001c0198049013600dc31985e9103200ec0998547001a07c204dc03b0c6604cc2a381cf082208d2019c1150006001c01d809b02d2007463e8309022200cc5e980e118d505a60038115013609ec5d186b511722c6c3928bb88137000c000803b06161ad445b823b02d207640cc803b03b6026c2a38bcb179a2f4425a8163179d076e5df872518ed07665e48725198505a6000830b116e08ec35a801d03b2066400e8001061622dc11d86b5000605a44138b050e4a2d420eccb0f0e4a2e720b4cba7169a2e9404d84b51756058c5d4411581b618cc08a803704b617a413583f504ae206427f84810a8e2fea08ac0070c4218cc01d836502d2045463280e1179105a659f8b0f01c303842a34115822a189c12b86330b762fc46228ef5089e0664107411f90322fea08ac565103235e2067c30900e63d22060ceaf09023ad202bc47f1631001e0038057158200ec35d80c10c663ed452440c1800e015c5608a2d00da00ec35d8ad10182033c01b87090bd2192c25740c1800e015c5608a2d15a22b7406080cf95a6102c0fb40c18076298c545830f0429015e003805701820124515803b14c20074067856d1f6a2b3452382bb00d21baa067cac500762b0c0798acd001a024c0cf40c180ae012402b8007018228c40678003022a28bc14b856d146a191451c411581e628e40068a3511720c2451240cf822a28bc7da80cf00e2287a08ac03701e628e40068a3510362892060c03b00da030400e8a67022a299414b856d0d32191433b4115803a00ec0798677001a1a6445c830914b5030603680c1019f0a5c2b68fb503b218cc3228a54818301b40608115006e03cc2f4864b019e0c247a482930a8e069c1058568822b2a342a38103103611642a440cf952e003454940c180da00ec5338adf006e26b42f48ec10c9618dc2134057800e00ec02b8a611456007406080cf06c62b0c01b803b14c22b3c2f4866108162b2c14e838915110306003805714560304067c06b15110306003805714560454562803b14c20074567862114f203042b380ce822b2b1401d8a61159e2b0c01b80cf8d522a2202bc00700ae0d8c0678a2f14760c2c45c8a35022a289404d8240822b01cc51240cf807601b4067801d14e20c2c37686b50d2e038451e40cf80da0d8c01d8621019e2ba45388037135a17a4760863715fe12043258afa819f01b41b185650bd200dc08180e114f9015e003803b00ae033c000811f003a045451d411f800200ec5388115861622dc11d82970d31033e0678a3b0fd6287c14b8a350bc2030451140cf80da0a5c08a8afb0c8a18cc57f80cf14ad0456036803b06161fac2b28627022a3ed451e821d1481030623880c102d2242408f41159f6a293202bc03b00ae076c00e8a2f14760c2c35a88b9022a287a0edc03b14e2299418586b5117228f408ac7250d31015e02b8a2f147628c418580f3117228e451a81630249015e01d806d00ae00dc2f486490c6e15945388aff022a192c57e816315f5) (ReplayFast.packedGroup 6 0x3dec0b2837906da048435640918122024c1244091812204441224091848a12d428d80910db22f7c0b080b10b46002c06a8b130c76309c0368417071a048c52740cb84422fac0658c1f0c3a305c1838b09082a2f0c3748c128197032c60e861d182e093c03c8b0900ce14cc1128a45002e0e3460a82971832095625a82458126022a065c0cb0441089660c861d048a02341124245848a0e8460a424598320e2c26382258836082625a808a831b0c2c0368ffe8267102c04540f18662082206ac133018e04c411780d48117022c62483630092310c62e8199081a0c1c5298bcf162e00ac00c8bf700d640e41db8c39074e0c3437f408b811631741068c1b0016234c62d818d043630ac5fb8c43228e1ff461c408b8ae6022c5f18225000e306c0788114844f03fc388422589da02ba045c225185615cc04580ff1885089661c8225044e02ba11ac06d002e009c12d4227904e2fda112c137183606ec15c83cd060e2c5a110cc1b096a3062086c173021a2f72106c0070b9e02ba0bec90102fa0832108c1a7035208b4198420f861223b2106c90107a6430c15641ff874e0ffc0a941f38692002a0f6c18503ce055c1a040f183ce08b486040c385ba030a071c0e301e1079e02386d1030a04f416284bf030a0cc40e641d780da350a097c02b025d073e02780190ba106d6174890680c7018c61641a3920201fc43282250daa415c86b81f303c6068c1518226831306642a3417d862a193201fc007007d056e297815a824f049c06b416b852e04920b3c32b05920c020abc33106021b7a0a4c2730199048e828822903ca04c40f6832303ca05ac09182c902ce243a090c1490419043e7b78301034a06a4153833081fb03346ca40e5811a106a04fc03b14e102360728055021e023404f818901fa173c01b84bb060e12dc75a8bb30d52361a07ec2990809027e02a84bd02ae12dc25d80e500aa043c0468021060e00dc04f8bb30e4a05f4384409f81ca12ec087808d0042027c392806918a1027e0728055021e023401080370089023602a84bd013e023402a84bd013e055c01d84bb036a015425e809f02ae039401d8307021e12dc6558b2d0e4a007c5e580fd18e9027e1838055000e00fc087803b01ca12ec0c4809f039e0cb424d8120839f12ec02a803b036a062204fc09f036b12dc668409f8242075c669809f165906261228054824300dc0da86490d26451a087c055000e07fc02a84bd000e0c1c25d803f096e3a5c74c8b9b013e09a4723409f84320da40dd4055813e12fc2e3805500b710442d0826f00b6116c2e14055813e12f425f805501f7383c25b8d9880ab027c07284bb097e0c1c39280af01f60154108810f000b019c0028120821f057460f8b0904d230445f582190b6d015607284bf09761c9404f80af01f610740b084bd08261054092835f072a0d5436c8449091a0fcc0c4868d1d8e015207dc30716f23074053c01f00d301a40ae409f814e027c25e812508220e5445483a4814f027c05380fb082217b404f81f90976029c07d84bf082a027c10780e5097a084c0c68161074e0d540698449091a1b641fc868d0d2a3b1c3318055021e045c81682b5034e0a4c1468e0b1bde16dc6a2405580aa087c1c840a7813e12ec25f84ad031a0e8c47c81f904fe09e4273912f045a054c1d381ed03ce0dbc24682b3014e062416a837082a7105c23683a6813f12b40e7809e81f70ef41e4831c813f083c07284bb097e0c1c04f8b79145210740a986831dde12ec25f8307228e2de204fc4bf097603941078221060e136c11a806d04aa027c0a580310056151c522409f80da382455e8ca1061200ac07d835b013d08d625f84bb00da0c1c26d8255046a052c55e83fb1dde092a11ac023006a00c40158235148a01f424c4255896211f433687088443083c07284bb097e0c1c13487251bf62abc60886c70e45083e25e84bf041e09a46f8420f897a12fc1838b71041e2acc00b80e500da151c1d28c15094a0c0c2238394841f12fc25e80e51a8e083c70b8dff031a209c6f8420f897e12f41078e0e839f073c22a85a3069a0e9a107c4b51c2610440e7412f804a3052072c4bf0442083c12a80e5004200740af812f16e5095611084bf04c63262107c4bf0442083c6f98255031a057a107c221097e386412c820e84c712fc1108e1904b3105412c420f897e088412a815f097a083a12cc4b51c39083e706812f1c02352440c8547041d095625f85c9044300ec18382450b120882122c0070e4a02ba110c4b71cea12ec1838245044200ec25b8ccb174a0a6417d80690e4a311a122c037097a1a02120c0071b8e173c74c423f8062427211bc0071bba173c7594235846a0a5c67b80b10b42186a11ac049060e2ce40368cf502c233cc10f82350bbe057434a828b17ad08d659c801d18c233dc20a861a843f33cc10f802b17ae11fc53b42319572291418180710fa9087e018802d19e508762608450842b012437c42118316008419f420f96e6305c0348254841712dc70741f1804a2ae20f5c853183d07a60f48beb00d22d120f4c06b04ed077e00d859683bb00ec36741bb860e07740dd803b0afa14e417841dd9f6a02320edcc5908722c6a0ecc02f1e3d06ee003808d007606ec14b8dbc836700ec0dd41358b1e2f22046c007011a02bc068808d000e0c42068c1950a71)))) (q (q (q (ReplayFast.packedGroup 6 0x174110807100922a0c36d840d02ca095a02ec0190616055c09d8363033206c4086826900de096c2b290230d0a07842068697037201e404a805d013900661b18199036204341348a790092343c0378cd9061a089c00c8224844f09a42058d0b113e08962068c628363181c0078007081606c2110c04917cd087e134871e834709a401d81a2842b06ec6cb408b811638da0dac01d082a326205ec0bd1a91045e224811682c305840da409182c20242106c161043d04d60b0813482530584094415582c20552089c161022508260b084a6840b0584222420182c213d2009c161002507b60b0853e83d30584219418382c2239a0b7c1611e71050e0b08456823305840c1411782c2101a085c161022d03b60b0843c802b058400a407f897201cc2058055860e2dca004c24f02c207b45bd810b19460074082800900fe01f46a98dfd0196050c11f80310d2a0afc306800f010e388471781b70db201540768e3519fe046428683f70aa60e140b7410b82161034710410b88c210540f480cb020a1b6467f83f1071601fc6fe8087082638bc16d8395024a042c2f641e982c2041436c84b319fd041670b810507422afa082c29703da2dec02780171f6a032c0f481051b4a354c33c8e0b103218ec6fe41ed820a02846d2409383da04ea02dc05b012507ae46a81ba83d307a40f541698d9e05a20ffc899037507ee3f581ba823f0ddc08f40eb871603aa097c029025d07a6106822a83cf0d0c0dd41d78bc206ea0e7c1e7027507361d4856a839700ac15540b9817206ea0e4c2691be903be20a80ee8383022433f41a3881632ba0d0c4c30a2a407a0cfc4b508163a720c6ce47096a102c724418786a602fa0c0c1a1039a00e40e5417d956a1abc00c80bc82e712d46a5416d815e01ee392807a82cb0064635415786c6102c14a414799e206ec680410d828e04320a8c0cd19bd053e0138f090aa1053604684c6828f02940188173004a29f2044c08901a9015602a814e8283102c041413383ae2d12098c25d038d0446021800a820317440e7811081cb129420b80e5012503ce08080f2824306dc33b411f86ea0d9c1904111803a28a2075c0eb006a3fca082c4b71c5103be25a8072817b09a411c8df2811706ec6ff407381de384c0458da100e638ac1348df9017a003471881051c3a381c6a787fd228d041602480bd817a09a46fc808b1b4244ac5bb806d1c6603bc70980731c560fc470385650d26151c12580cb1a9e327c01886a881df01cc14b8e2a811712dc71240738b8e136c04580731c260d8c06e810480e7022c03980491c3901ce1f885471c0e09a46fc84db03022ddc0398abb019600c4059801d193e03bc0ba8cfa81df032c04382e280e7353c70382691bf201cc40c862b060e2dda05ec00f1c39022e26d81148107062c2e3400f809203bc1838199081610341b182150222041c0658227017a07a4004800f0a2a23e41fe81ff07d60edc1ea848f092e0b540418e2d1c0a33e470886a31a99020e0418ab3157e2af455883e314ed020e00b87010106022a088c363042a0c1c0cc840b081a2ddc5148b71168a2db40e7802b00e62dec18790210972084c0fc8b5881df0664205816a812317943068f97212203ba045c2611c21016670e84b51c31015e08f812100b230c408f812100b204440488c45011607ec02b408b8116048609081328117047c090808b001601646118f6f02fa068a08fc1210116044406fc151098a22d417040578ae6016402b800b1846047c109822f161e0534036804701bd047e2b981f881bf0c2c61f82050ca605840a08bf080b30484045814700b1026e04d820480b3002c1c581110122068c00580d50716044404880570262016401580df14a2293452a870b1481016600581110242022c02b838b012201640988157023e10540a58676823f17a40b2825b023d05963848c2c82af002c08880570716024402c813118962c446128a4d0616005c12b4131871604440488057187a29246198b0d187600ac00b84cd17dd016600580d501c5015e090808b0222002c01e81e5074209cc7bd9051200e04c4154886709860a4c109812700b2059c0e382330816055c02b80e302c9015e61e8c371866308402b8c3a82cb05946148c2f184a30b43858bec82cb0b647ff830b17f5055e6188b0f1846063462241218242044400580490a360452090c00b02420e2c28d811101220452090c21b048d04460908111001612fc139816a8243002c0ab8111097e09cc09081c103f104860c381650016055c0e88121052e044425f8273018e05b408781a904020614109810d03920824110819f029a30c2110cc4b162230cc11a8c248413295c52a8a49148e3bec50f41c984461a5c5ed8be704b62f620cfc491160207f45e2416d83c605b40d441658016055c0f18253060206a4005815704a60cc408884bf04e60a9c0b5415782ae002c08884bf04e6043c0b541578016048425f818504a6072416581a7203e149c10b414d949631145ee8b0f046a308a091cf3b0602055c0d2412180160a5c25f8273029a044602481110242311a088c297009202440058f8b0246023413981111e76067a088cf8b0116002c2a2817d0222002c06a84b5149e2c4c3938c268247024462081219f160822048c09104aa3102048c8d301210166005850f0b4216ac02c803d03ca) (ReplayFast.packedGroup 6 0x1c0e4807b00fe397403a8c27009a13140a5806e809b006c6d680070392061472c82c9009243bc0f48ac7046604ac040806f008601345c1408187721c041838b8280ff006c6d6800703920dd403a8c270986044c0248419086e2b1c03780251fb901ee00d8dad000e0724023801500ce01d4613807b098a130c0378e5d006210740358b8302461c1c655407b803636b400381c900ea309c0248ac7004a01ac00d8dad000e0724023801500ce2e0c00b807b19563fe420c82110526024471d407b803636b40038123039101d600d8dad000e181c0e440698036001c05787250d9100d6005801b036603f2010c3a1158d006e25b800b0316033400885cf1cbe002c0c580cd00220c1c0c7803b170632ac71d83271ab1004600585c904d2006c2fd80211a860c1c0088133168a3ed41d0832f019603d45434021897201cc2a78269082a324c14c844c8037002402d80828033177c34385d71c590046037807b0032006c010830716de01a425c8011010a01ca00dc019192a062c389401980de01ec1838019006a061c00d8011014e2d1200dc07d03122a1c00d84e3164601b4062403580de008c018802b006a0044106807d0312126452f4019860e0a6400c8031005600440c48a29200a100a00cc2990042061c25c807300b6002418591150032100c3308075032d01ee03d808100fd01ee0058e0100f62dcc00f821909c2352203dc00b0d5e00c40c4801080df002c03d806f019a03ea04bc57b012e4142045c0cb025e4272037c06f0132022c737808b096a39aa045c08b00de09a42648099882a0252045c06f0116025600583a5093e0f940728909074d022e005808b0ffa10541d2832507ca04fa045c41503e901ee03780070116025404c803b00f502660dd84b701320c2c1204099866600a41e883070a75025600380af012a03445254095800e02bc081803f0376075404a8c4506160f441838b0e812b09a41b281d8811709a4003839880df09a403780070732001c0458dc70482003c0c48c408117001c25b8189015d01be005806f019a00f40c481e505ce09cc0d381a5011a432403cc0d702b602c2037c20b1b3209a46a3808b001609a46f88e0d1c1e206431384b500e61054183805b192e2dc415b810480b3002c02c40618016033408e81d1029d013622981d1038501260058148808702dc025811d073e0cc41bd811f008610d4164810a8087082408e806103da012c79d82730086060407c80a2808706a404c816e804f0c2c1878d44802304dc065400f832a07ea005c09d001e009c0088079081600dc02181bb0016081403384b9009a0c2c0558488808701e4205818b04d2172a013c4ab00f1004604e80790816041c0138083081600440688158802309a41b18010804f01bc083809d00f2062c205804904d20504021803b006e034401386cb060e038c25b8f4909721c5404a406f813a01e4205826900de020a03cc079013b04ec20580490332023e0b5811480f310341b1800f000e05b202ec1e500b901be0dd88c480bb01040d28341034e059c0e3802d01760582021c40b0271009e01d81de803301c41ed400b80ba04ec035805d02760684021806f00320af40058423004e00d40bb826508161a0c30986c3021214f4074851f081a2cc2037c01900ba002c0328027003a005c205840d0ce1019609d8f7b05260992021c05d004e04ec032840d0ced009e02480270086002c00c854d00f2136c037840b00ba04ec13486d30aca3ae425a80c080f3102c02e8115027501be01a817b1d8e05da021c05d001604ec2058019006a14542618f29090205540fc822d04520b1c3ef81cd0ab9009e02e826900ce005402180e28017009c005806e80cb102c13984c3081a0192037c363081605e2005c05d001601ae10480d48017009c035805d06c6002c08880ed16bd00b612182510279009e02e813b00ba01bc036808100320d8c205840d005a01e403280f303ea0c2412b84b5004d01960f2803d03063dec2208217049a4384032890480f3102c1b18e9519823a5c14e82bd0fc6198430786431ae500b6016854500b901be1348363031900b61b1826900de017400c8079005a181c611407986c609a4037808108163924061836503322b0c2068017113e329a037c06f00f2017409d840b00ba00641b18273046a1cb2037c36300dd01e61b1807900df3a641b184b500dd01e602e84c3097e12b400c8363011e01e420580ac80f30c2c03c408f86c63a5c1b1819e80f3023c2d68419022e1642013c02715c901ae02e818b0275017600c800f00d6027410f8019001e01ac04e805d03fe051202ec07900b9027601f800704d20d8c6d480af1b9e075c392871680d7003c00c8307000e09a404e806b097212dc134840b0af101ae03580d909720f74010819d033614040d140d9800e09a404e406b807e001c134840b0076036403583dd013b039c057406b84d2027425c8bbd04d201b40358d60813b36d40368b6a812b09a472f40798b9e0d8c00d8021007604d40f38cc880df102c74f405d800e0d8c01d81ac809b12dc11b401980ba06c40cc8363009a00640868269081606e4111806f0bd201e4185856520423d24057821905362d0203cc19903620d8c02681b900de00641108079000e14e40574079809233fa037c68b00761a5a02ec01906c606640d8810d0276)) (q (ReplayFast.packedGroup 6 0xaec20e81b705ca13bc30b8f0b0be603240298a5c8073002c05780010006057c6d18a9b036e005c3318b59002634bc0a882bd00c50086005801b0002000c0038021156a2af40db8f0f0cc610bc54340218036001c0008003002e00840508b79036e3c3c331842f168900860058007000600e2002c00b00061c34003800500422ad400b803981122dca010c001000e000c010814b1579008600080070006005c0a5808916f10056003800303810016005801b04d2001c1c58003000a38045588e0900560e340db80670116005402086d9028d0016003838b00060014010802380460c0c00a807d0195008600d8239000e000c0108d510e12019c23040218016001c00180198d5e02f2002c00b000e000c0108019052606a41098007000600e401e8005008e1c2201ec01b0426001c0018abd005613846a8403980360e2c00180cb046201c4059838d1c59006600d8007000600e401e80cb00e200c40598018807b000c01e804781c203aa01ec01b019e001c001814b1aa100e600580070006008664c817d1a91000e00580cd00a2000c828805e8007000c0378297000601bc06f80388007002c023808d009a033402480a500ca006c00580490062000c036804f008e0234026821300a201740308aeb0d321c22001c00b009e013406680391ede000c03480210c0e287a010c03d0042015a034c00b009a0334023804f011a084c052805d146a019601e81e5219201e47bd404f809e0e2c02880948093181c02b404780a201240234061801602342618af880a3105401cc01b0016000c066860700720e840c18273007a07948288051087601bc033808d0986015c0e38213006208cc02e820305221954787869300c900e601c805f808e086c03740478716025201cc0d30016104c0668123002a00e402f808f05b63cfa01cc00b019a01ac0238639003607dc096821b00de07f401c40478016006c0668f3b0c0e011c86c80570126018431a821b010e01ba030c00b019a3cec049804721b2017e005801b019a181c02b821b074a01bc1f28087074e10a414884490ffa0fe2010c00b019a0794864802080a3002c1348003019a09cc7bd80612176023422083608007181c00140398016081a001c21b00160334001905102ce002c00180cd1ef60ba482881e5007a00e402680f701ad00e600580cd20a2079401e8039024d000e0288003056a01a402f80570036002c037859d00e218e42ba820680bf006c005806f0b3a033420a807f00e201ec2f286550c1a184c0408ad3196e344c23c886b0426108c02f819100e90206054801a80ff002c6198a4917b62f1c20f81ca80eb058c73b40698016033416482c5060203c485f821080a3002c0668051000601ac0fb8017025901460058003019a105403586ba809b002c03580cc8073002c0668183007a079404b400380160334035800b0036013420a80cd1ede01bc15a8075034a069c109829305b20a34330865d0ca20144001807b00ad000e00580cd034e0a4c15a828d0cc21a4c87681a500720004001807f098607140348167024d01fe024905d0d2d014600d800b019a06941098057032201ec02881d31af901ee05a801a80eb002c06681e5009a1054037807b00b6006c00580cd037a005403381e503a201d412d807f175a312c0e18aee80ff002c00d80cd0aee096c12b814b0612364c00d82cd0db501ee005800100a2052c36c8677059a1a5a034c00b051a3e5c331812100a1013600580cd009a01ec17482af00d20d0203dc00b009a03340d38069837e002c12f81f2809b01bc0348293001603340d48167001603340d48f7b1e7605bc1a3804c80d3002c15a80cd051a196c33086631d8e1a4c02b803102460b241658065089605dc005817080cb06dc876864080c73b4400d4061a1920abc7bd405d83de006a026c0c70251012e00d823d004e05fc55e82c3150d010e005801b1c022ad41f48e1a806b02bc3928fb50e1a01ba00dc269003500b6003803b0581008601681c68037002c0108035158a006c6d580071be6010c02e806f00960054026841500ce34140308ca880bb0e2c0218415006a0252021c00b00421b9a01ac00b0042006c6d580071be609cc2618e55011a39440c18067074201bc7bd81e5007a1b9c20a810f00d638e46548b8100ca0074682805d059230940e386d706d6106408c4021804216ec01a806f0086001c03180cb006237bc25a80730112093c20a805b16da23746498009041e1c12031c03500ae12d4031804300d201ec035806f00fe02541d1841d1ef6074c371852f1cc901fe0188fdc80f7018c02184c3009201de228808e80c700d4037806911a6018c0a580758062015a031ccb1185a0c1c0318b89003a0572034c415008601ac021803500de12d402b8077170e057400b8acb007a07947bd90c920a2074c03c4043801600d400d806901f900d600d838b008600d42f5404d823a131420a902d03d2043a021c043000e350c14b8df7096a01cc058805b043a165400482eb1bf5010e262811d03c20a5c86582ce8043006c6d68007039201d4613804d1a0e01ec03784c500960474010801503a2019c0a781c31956010c5c1407b809a341c03a8c2700f605d2026c075003636b400381c9008e01341bb838306fa078c16281cf0261013603a8c27009a01ee0188025004201ba026c01b1b5a) (ReplayFast.packedGroup 4 0x6c0378015006a001c00180130312032c127808700e2005c0028b751c46057400e80ef1939001600d8017006a001c0018001001a058c0028008802f002c00d806f006a001c00180130312032c12780870002386c0b18058802b00d4337801380020264009800d0249004e00d800b006a001c00183070b76032c038806f012a11840438e1b16ea2ae400b815c8003000403780131f6a02ba009c00b000201bc00980ff01ba046c0a94013800e01bc1d08003082a3ed40198101052e032c009801500b6002200ac01b00e2001c12d8043009607c2009c01b000e000c20a810100e22ac401285e90caa016c00c400580e607e410985b702e500060018005000e00040098189019600c40a580148033006c00180070012009c04d40158036000c00980070312032c0388e27096a01cc20a808902ba328400e8b788027001c00180130312032a009c01b0016000c0038e0100260e2c0388031029a106c004825b036a0152009c00700060162002c0af0312000600080af0e4a0012000c00b000a00040098003000e0064003838b0006008c0038003008a2af4183801b000e000c5bc806d0c5620646a840138016006c1c58003037638045588e09005606dc392808a8003006c0018001002a0852000c00b000200840578039007600b40b481af0026))) (q (q (ReplayFast.packedGroup 3 0x1b400940098036000400184b701a20024009c18916250036183800d000a006c0008003005a0c2c24483d10036000c0008067096e03445898725175e28cc11d81aa801b000c000801b01a2004c037801503aa005a004c00d0011005e003801b0002000c14b8fb503b500560038fb514ad004e00084b7002a006c0008003000e027c00980b8802b0014001801b0002001c25b8299002a02e40048a3a802b006c003801380da2ed2008c3d70001003600d80050002000c00f8489050e064c8454009803600140018001003e158a003c03f0005001600181bb0035000e0018011000300d400080050ada0e842608076800b) (ReplayFast.packedGroup 2 0x4a008c00100360344001400f803600040018007001600240088195001e07ac1008d24801f000400d800f00050046000800b028613da004c009001b000c01b806f0742000c01b806f005e00a47da80108013000c00d8001001a00241d0806f01a212dc0ba820102862f7a004c0030002006c06884b70012)) (q (ReplayFast.packedGroup 1 0xc00d800b001a002400781dd01b6141c00080070016002419c400f801a000c0058007000a000400d800f001200ec2c480bf002212dc6c0830b07a2) (ReplayFast.packedGroup 0 0x1000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26024 : (runProg 6 (evenMask 217) (s26024,get4 s26024 0) p26024).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h66 h77 h89 h98 h101 h116 h118
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u37 := (R u101 Z1871 101)
  have u102 := (R u118 (R u101 (R u98 Z1956 98) 101) 118)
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
  have u117 := (R u118 (R u113 (R u101 Z2713 101) 113) 118)
  have u54 := (R u118 Z2734 118)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u100 := (R (R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102) u114 114)
  have u106 := (R (R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102) u114 114)
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u108 := (R u112 (R u106 (R u100 Z2279 100) 106) 112)
  have good : Claims4 f s26024 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4923,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1064 u17 17) u53 53),Z6590,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R u106 Z2116 106),(R Z7084 u89 89),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3384,(R Z7581 u89 89),Z3384,Z3384⟩⟩,⟨⟨Z247,Z5230,Z247,Z247⟩,⟨(R u96 Z1244 96),Z6776,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2408 48),Z7203,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3645,(R (R Z7721 u89 89) u116 116),Z3645,Z3645⟩⟩,⟨⟨Z519,Z5746,Z519,Z519⟩,⟨Z1475,Z6884,Z1475,Z1475⟩,⟨(R Z2864 u54 54),(R Z7332 u89 89),(R Z2864 u54 54),(R Z2864 u54 54)⟩,Z4046⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6230,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1650 96),Z6975,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7473 u77 77),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,Z4422⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4999,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u118 Z1125 118),Z6714,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z2205,(R Z7107 u89 89),Z2205,Z2205⟩,⟨Z3441,Z7617,Z3441,Z3441⟩⟩,⟨⟨(R (R Z298 u66 66) u102 102),Z5265,(R (R Z298 u66 66) u102 102),(R (R Z298 u66 66) u102 102)⟩,⟨Z1347,Z6797,Z1347,Z1347⟩,⟨(R u112 Z2475 112),Z7225,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3761,(R Z7819 u116 116),Z3761,Z3761⟩⟩,⟨⟨Z590,Z5994,Z590,Z590⟩,⟨(R (R Z1517 u77 77) u89 89),Z6903,(R (R Z1517 u77 77) u89 89),(R (R Z1517 u77 77) u89 89)⟩,⟨(R u50 Z2964 50),Z7380,(R u50 Z2964 50),(R u50 Z2964 50)⟩,Z4134⟩,⟨⟨Z920,(R Z6294 u77 77),Z920,Z920⟩,⟨(R u100 (R u98 Z1848 98) 100),Z7007,(R u100 (R u98 Z1848 98) 100),(R u100 (R u98 Z1848 98) 100)⟩,⟨(R u118 Z3189 118),Z7498,(R u118 Z3189 118),(R u118 Z3189 118)⟩,Z4510⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5070,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1178,(R Z6733 u77 77),Z1178,Z1178⟩,⟨(R Z2240 u108 108),(R Z7139 u116 116),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3498,(R Z7641 u89 89),Z3498,Z3498⟩⟩,⟨⟨Z348,Z5357,Z348,Z348⟩,⟨Z1383,(R Z6818 u89 89),Z1383,Z1383⟩,⟨(R u113 Z2615 113),(R Z7259 u116 116),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3854⟩,⟨⟨(R Z644 u9 9),Z6074,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1556 96),Z6929,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z3026,(R Z7410 u77 77),Z3026,Z3026⟩,Z4234⟩,⟨⟨Z979,(R Z6378 u116 116),Z979,Z979⟩,⟨Z2013,Z7039,Z2013,Z2013⟩,⟨Z3252,(R Z7520 u89 89),Z3252,Z3252⟩,Z4740⟩⟩,⟨⟨⟨(R u100 Z186 100),Z5145,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1200,Z6752,Z1200,Z1200⟩,⟨(R u48 Z2350 48),Z7175,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3560,Z7683,Z3560,Z3560⟩⟩,⟨⟨(R u65 Z447 65),Z5607,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1424 32),(R Z6850 u116 116),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2797,Z7308,Z2797,Z2797⟩,Z3876⟩,⟨⟨Z747,(R Z6146 u116 116),Z747,Z747⟩,⟨(R u96 Z1600 96),Z6952,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z3051,(R Z7433 u77 77),Z3051,Z3051⟩,Z4310⟩,⟨⟨Z1016,(R Z6470 u116 116),Z1016,Z1016⟩,⟨(R u48 Z2045 48),Z7064,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3320,(R Z7556 u116 116),Z3320,Z3320⟩,Z4827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4931,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1070,Z6638,Z1070,Z1070⟩,⟨(R u106 (R u98 Z2167 98) 106),Z7091,(R u106 (R u98 Z2167 98) 106),(R u106 (R u98 Z2167 98) 106)⟩,⟨Z3397,(R Z7586 u89 89),Z3397,Z3397⟩⟩,⟨⟨Z262,Z5247,Z262,Z262⟩,⟨(R (R Z1275 u9 9) u17 17),(R Z6781 u77 77),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u112 Z2429 112),(R Z7209 u116 116),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3672,(R Z7730 u89 89),Z3672,Z3672⟩⟩,⟨⟨(R Z536 u9 9),Z5751,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1483,Z6888,Z1483,Z1483⟩,⟨(R u118 Z2870 118),Z7339,(R u118 Z2870 118),(R u118 Z2870 118)⟩,Z4062⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6246,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u96 Z1658 96),Z6980,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z3141,(R Z7483 u77 77),Z3141,Z3141⟩,Z4454⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5011,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u118 Z1134 118),Z6718,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2227,Z7114,Z2227,Z2227⟩,⟨Z3451,(R Z7622 u116 116),Z3451,Z3451⟩⟩,⟨⟨Z309,(R Z5280 u102 102),Z309,Z309⟩,⟨Z1353,Z6803,Z1353,Z1353⟩,⟨(R u112 Z2485 112),Z7231,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3820,Z7827,Z3820,Z3820⟩⟩,⟨⟨(R Z616 u108 108),Z6018,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u32 Z1521 32),Z6908,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u106 Z2984 106),(R Z7386 u116 116),(R u106 Z2984 106),(R u106 Z2984 106)⟩,Z4166⟩,⟨⟨(R (R Z934 u66 66) u114 114),(R Z6314 u77 77),(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨(R (R u101 (R Z1919 u97 97) 101) u102 102),Z7019,(R (R u101 (R Z1919 u97 97) 101) u102 102),(R (R u101 (R Z1919 u97 97) 101) u102 102)⟩,⟨Z3207,Z7503,Z3207,Z3207⟩,Z4550⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5089,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1186,(R Z6737 u89 89),Z1186,Z1186⟩,⟨Z2295,Z7155,Z2295,Z2295⟩,⟨Z3505,Z7657,Z3505,Z3505⟩⟩,⟨⟨Z352,Z5459,Z352,Z352⟩,⟨Z1403,Z6825,Z1403,Z1403⟩,⟨(R u50 Z2639 50),Z7264,(R u50 Z2639 50),(R u50 Z2639 50)⟩,Z3861⟩,⟨⟨Z694,Z6090,Z694,Z694⟩,⟨(R u96 Z1560 96),(R (R Z6935 u77 77) u89 89),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z3033,(R Z7416 u77 77),Z3033,Z3033⟩,Z4250⟩,⟨⟨Z984,Z6400,Z984,Z984⟩,⟨(R u101 Z2017 101),Z7044,(R u101 Z2017 101),(R u101 Z2017 101)⟩,⟨Z3261,Z7535,Z3261,Z3261⟩,Z4763⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5183,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1210 32),(R Z6758 u116 116),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2363 48),Z7186,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3589,(R Z7698 u89 89),Z3589,Z3589⟩⟩,⟨⟨Z473,Z5694,Z473,Z473⟩,⟨(R u96 Z1440 96),Z6855,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2819,(R Z7314 u116 116),Z2819,Z2819⟩,Z3880⟩,⟨⟨Z768,Z6170,Z768,Z768⟩,⟨(R u96 Z1605 96),Z6957,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z3082,(R (R Z7440 u77 77) u89 89),Z3082,Z3082⟩,Z4346⟩,⟨⟨Z1023,Z6490,Z1023,Z1023⟩,⟨(R u112 Z2065 112),(R Z7068 u77 77),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3326,Z7564,Z3326,Z3326⟩,Z4853⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4940,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1094 u117 117),(R Z6662 u116 116),(R Z1094 u117 117),(R Z1094 u117 117)⟩,⟨(R u106 (R u98 Z2179 98) 106),Z7095,(R u106 (R u98 Z2179 98) 106),(R u106 (R u98 Z2179 98) 106)⟩,⟨Z3424,Z7601,Z3424,Z3424⟩⟩,⟨⟨Z268,Z5254,Z268,Z268⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z6787 u77 77) u116 116),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2433 112),Z7214,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3703,Z7780,Z3703,Z3703⟩⟩,⟨⟨Z561,Z5954,Z561,Z561⟩,⟨Z1488,Z6894,Z1488,Z1488⟩,⟨(R u113 Z2927 113),(R Z7344 u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4078⟩,⟨⟨Z897,(R Z6270 u116 116),Z897,Z897⟩,⟨(R (R (R Z1789 u33 33) u36 36) u51 51),(R (R Z6986 u89 89) u116 116),(R (R (R Z1789 u33 33) u36 36) u51 51),(R (R (R Z1789 u33 33) u36 36) u51 51)⟩,⟨(R Z3156 u117 117),(R Z7487 u77 77),(R Z3156 u117 117),(R Z3156 u117 117)⟩,Z4470⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5058,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1142,Z6724,Z1142,Z1142⟩,⟨Z2231,(R Z7119 u89 89),Z2231,Z2231⟩,⟨Z3460,Z7630,Z3460,Z3460⟩⟩,⟨⟨Z323,Z5299,Z323,Z323⟩,⟨(R Z1357 u89 89),(R Z6807 u89 89),(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u113 Z2519 113),Z7236,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3824,(R Z7840 u116 116),Z3824,Z3824⟩⟩,⟨⟨Z628,Z6034,Z628,Z628⟩,⟨(R u32 Z1531 32),Z6914,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2994 u114 114),(R Z7399 u77 77),(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z4190⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R Z6334 u77 77),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R (R Z1945 u34 34) u37 37) u54 54),(R Z7024 u116 116),(R (R (R Z1945 u34 34) u37 37) u54 54),(R (R (R Z1945 u34 34) u37 37) u54 54)⟩,⟨Z3226,Z7509,Z3226,Z3226⟩,Z4646⟩⟩,⟨⟨⟨Z152,Z5104,Z152,Z152⟩,⟨Z1191,Z6744,Z1191,Z1191⟩,⟨(R u101 Z2326 101),(R Z7161 u116 116),(R u101 Z2326 101),(R u101 Z2326 101)⟩,⟨Z3521,Z7669,Z3521,Z3521⟩⟩,⟨⟨Z378,Z5534,Z378,Z378⟩,⟨(R Z1408 u89 89),(R Z6830 u89 89),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u118 Z2775 118),(R Z7281 u116 116),(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3868⟩,⟨⟨(R Z720 u77 77),Z6106,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R u32 Z1575 32),(R Z6942 u77 77),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z3038,(R Z7421 u77 77),Z3038,Z3038⟩,Z4270⟩,⟨⟨Z989,Z6414,Z989,Z989⟩,⟨Z2021,Z7051,Z2021,Z2021⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7546 u116 116),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,(R Z4775 u102 102)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5196,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u32 Z1221 32),Z6763,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2378 112),(R Z7193 u77 77),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3614,(R Z7703 u89 89),Z3614,Z3614⟩⟩,⟨⟨(R (R Z484 u9 9) u42 42),(R Z5723 u102 102),(R (R Z484 u9 9) u42 42),(R (R Z484 u9 9) u42 42)⟩,⟨(R u96 Z1450 96),(R Z6870 u116 116),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2823,(R Z7321 u89 89),Z2823,Z2823⟩,Z3885⟩,⟨⟨Z775,Z6184,Z775,Z775⟩,⟨Z1624,Z6962,Z1624,Z1624⟩,⟨(R (R Z3104 u108 108) u116 116),(R Z7454 u77 77),(R (R Z3104 u108 108) u116 116),(R (R Z3104 u108 108) u116 116)⟩,Z4378⟩,⟨⟨(R Z1037 u116 116),(R Z6518 u89 89),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z2083,(R Z7073 u77 77),Z2083,Z2083⟩,⟨Z3335,Z7569,Z3335,Z3335⟩,Z4858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4985,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1101,Z6702,Z1101,Z1101⟩,⟨Z2189,(R Z7101 u116 116),Z2189,Z2189⟩,⟨Z3432,(R Z7612 u116 116),Z3432,Z3432⟩⟩,⟨⟨Z281,Z5260,Z281,Z281⟩,⟨Z1315,(R Z6792 u77 77),Z1315,Z1315⟩,⟨(R u112 Z2437 112),Z7220,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3756,(R Z7786 u116 116),Z3756,Z3756⟩⟩,⟨⟨Z565,Z5973,Z565,Z565⟩,⟨(R (R Z1513 u77 77) u89 89),Z6899,(R (R Z1513 u77 77) u89 89),(R (R Z1513 u77 77) u89 89)⟩,⟨(R Z2942 u89 89),(R Z7351 u89 89),(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z4114⟩,⟨⟨(R u50 Z901 50),Z6285,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R u100 Z1798 100),(R Z6991 u89 89),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R Z3179 u54 54),Z7492,(R Z3179 u54 54),(R Z3179 u54 54)⟩,Z4494⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5064 u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1160,Z6729,Z1160,Z1160⟩,⟨(R Z2236 u108 108),(R Z7125 u89 89),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3465,(R Z7636 u89 89),Z3465,Z3465⟩⟩,⟨⟨Z334,Z5305,Z334,Z334⟩,⟨Z1374,Z6814,Z1374,Z1374⟩,⟨(R u50 (R u49 Z2531 49) 50),(R (R Z7242 u89 89) u116 116),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3830,Z7852,Z3830,Z3830⟩⟩,⟨⟨Z638,Z6050,Z638,Z638⟩,⟨(R u96 Z1546 96),Z6919,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z3009,(R (R Z7405 u77 77) u116 116),Z3009,Z3009⟩,Z4206⟩,⟨⟨Z967,Z6350,Z967,Z967⟩,⟨Z1996,Z7033,Z1996,Z1996⟩,⟨Z3236,(R Z7515 u89 89),Z3236,Z3236⟩,Z4690⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5132,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1196,Z6748,Z1196,Z1196⟩,⟨Z2333,Z7169,Z2333,Z2333⟩,⟨Z3531,(R Z7674 u116 116),Z3531,Z3531⟩⟩,⟨⟨Z404,Z5540,Z404,Z404⟩,⟨(R Z1412 u89 89),(R Z6836 u89 89),(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u118 (R (R (R Z2785 u102 102) u114 114) u117 117) 118),(R Z7295 u77 77),(R u118 (R (R (R Z2785 u102 102) u114 114) u117 117) 118),(R u118 (R (R (R Z2785 u102 102) u114 114) u117 117) 118)⟩,Z3872⟩,⟨⟨Z735,Z6122,Z735,Z735⟩,⟨(R u32 Z1580 32),Z6946,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z3046,(R (R Z7428 u77 77) u116 116),Z3046,Z3046⟩,Z4294⟩,⟨⟨Z996,Z6438,Z996,Z996⟩,⟨(R u48 Z2032 48),Z7056,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7551,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩,Z4802⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z5217,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u96 Z1236 96),Z6767,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2401,(R Z7199 u77 77),Z2401,Z2401⟩,⟨Z3618,(R Z7715 u89 89),Z3618,Z3618⟩⟩,⟨⟨(R u106 Z504 106),Z5738,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u96 Z1457 96),Z6879,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2834 u117 117),Z7328,(R Z2834 u117 117),(R Z2834 u117 117)⟩,Z3994⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6206,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1645 96),Z6969,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z3115,(R Z7460 u77 77),Z3115,Z3115⟩,Z4406⟩,⟨⟨(R Z1041 u116 116),(R Z6530 u89 89),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u42 42) u57 57),(R Z7080 u77 77),(R (R (R (R Z2108 u9 9) u33 33) u42 42) u57 57),(R (R (R (R Z2108 u9 9) u33 33) u42 42) u57 57)⟩,⟨Z3352,Z7575,Z3352,Z3352⟩,Z4910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4924,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1065 u17 17) u53 53),Z6594,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨Z2121,Z7086,Z2121,Z2121⟩,⟨Z3385,(R (R Z7582 u89 89) u116 116),Z3385,Z3385⟩⟩,⟨⟨Z258,Z5236,Z258,Z258⟩,⟨(R u96 Z1245 96),Z6778,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2409 48),(R Z7204 u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3647,(R (R Z7722 u89 89) u116 116),Z3647,Z3647⟩⟩,⟨⟨Z522,Z5748,Z522,Z522⟩,⟨Z1476,Z6885,Z1476,Z1476⟩,⟨Z2865,Z7334,Z2865,Z2865⟩,Z4050⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6234 u77 77),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1652 96),(R Z6976 u116 116),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z3132,(R (R Z7475 u77 77) u116 116),Z3132,Z3132⟩,(R Z4434 u102 102)⟩⟩,⟨⟨⟨Z88,Z5001,Z88,Z88⟩,⟨Z1126,Z6715,Z1126,Z1126⟩,⟨Z2209,Z7109,Z2209,Z2209⟩,⟨Z3445,(R Z7619 u116 116),Z3445,Z3445⟩⟩,⟨⟨(R (R Z299 u66 66) u102 102),Z5266,(R (R Z299 u66 66) u102 102),(R (R Z299 u66 66) u102 102)⟩,⟨Z1348,Z6799,Z1348,Z1348⟩,⟨(R u112 Z2476 112),Z7226,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3762,(R Z7820 u116 116),Z3762,Z3762⟩⟩,⟨⟨Z593,Z6002,Z593,Z593⟩,⟨(R (R Z1518 u77 77) u89 89),Z6904,(R (R Z1518 u77 77) u89 89),(R (R Z1518 u77 77) u89 89)⟩,⟨(R u106 Z2978 106),Z7381,(R u106 Z2978 106),(R u106 Z2978 106)⟩,Z4142⟩,⟨⟨(R Z931 u114 114),(R Z6298 u77 77),(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R u100 (R u98 Z1857 98) 100),Z7008,(R u100 (R u98 Z1857 98) 100),(R u100 (R u98 Z1857 98) 100)⟩,⟨(R u118 Z3192 118),Z7499,(R u118 Z3192 118),(R u118 Z3192 118)⟩,Z4530⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5071,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1180,Z6734,Z1180,Z1180⟩,⟨(R u48 Z2248 48),Z7142,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3500,(R Z7642 u89 89),Z3500,Z3500⟩⟩,⟨⟨Z349,Z5368,Z349,Z349⟩,⟨Z1385,Z6820,Z1385,Z1385⟩,⟨(R u113 Z2616 113),Z7261,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3855⟩,⟨⟨Z676,Z6076,Z676,Z676⟩,⟨(R u96 Z1557 96),(R Z6932 u77 77),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z3030,(R Z7411 u77 77),Z3030,Z3030⟩,Z4238⟩,⟨⟨Z980,Z6390,Z980,Z980⟩,⟨(R u101 Z2014 101),Z7040,(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨Z3254,(R Z7521 u89 89),Z3254,Z3254⟩,Z4745⟩⟩,⟨⟨⟨(R u100 Z187 100),Z5146,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1201,(R Z6753 u89 89),Z1201,Z1201⟩,⟨(R u48 Z2351 48),Z7176,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3561,Z7684,Z3561,Z3561⟩⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z5658,(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨(R u32 Z1425 32),Z6852,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7309 u89 89),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3877⟩,⟨⟨Z748,Z6154,Z748,Z748⟩,⟨(R u96 Z1601 96),(R Z6953 u116 116),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z3054,(R (R Z7435 u77 77) u89 89),Z3054,Z3054⟩,Z4314⟩,⟨⟨Z1017,Z6478,Z1017,Z1017⟩,⟨(R u48 Z2050 48),Z7065,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3321,Z7561,Z3321,Z3321⟩,Z4838⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4932,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1090 u117 117),Z6642,(R Z1090 u117 117),(R Z1090 u117 117)⟩,⟨(R u106 (R u98 Z2170 98) 106),Z7092,(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,⟨Z3412,(R Z7587 u89 89),Z3412,Z3412⟩⟩,⟨⟨Z263,Z5250,Z263,Z263⟩,⟨(R (R Z1276 u17 17) u57 57),(R (R Z6782 u77 77) u89 89),(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨(R u112 Z2430 112),Z7211,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3675,(R Z7732 u89 89),Z3675,Z3675⟩⟩,⟨⟨(R Z538 u9 9),Z5752,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1484,Z6889,Z1484,Z1484⟩,⟨(R Z2891 u116 116),Z7340,(R Z2891 u116 116),(R Z2891 u116 116)⟩,Z4066⟩,⟨⟨Z883,(R Z6250 u89 89),Z883,Z883⟩,⟨Z1765,Z6981,Z1765,Z1765⟩,⟨Z3143,(R Z7484 u77 77),Z3143,Z3143⟩,Z4458⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5043,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1138,Z6719,Z1138,Z1138⟩,⟨Z2228,Z7115,Z2228,Z2228⟩,⟨Z3452,Z7627,Z3452,Z3452⟩⟩,⟨⟨Z310,Z5286,Z310,Z310⟩,⟨(R Z1354 u89 89),Z6804,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R u112 (R Z2487 u108 108) 112),(R Z7232 u116 116),(R u112 (R Z2487 u108 108) 112),(R u112 (R Z2487 u108 108) 112)⟩,⟨Z3821,Z7830,Z3821,Z3821⟩⟩,⟨⟨(R Z617 u108 108),Z6022,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u32 Z1522 32),Z6910,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2985,Z7393,Z2985,Z2985⟩,Z4170⟩,⟨⟨Z936,(R Z6322 u77 77),Z936,Z936⟩,⟨(R (R (R u101 (R Z1920 u97 97) 101) u102 102) u117 117),Z7020,(R (R (R u101 (R Z1920 u97 97) 101) u102 102) u117 117),(R (R (R u101 (R Z1920 u97 97) 101) u102 102) u117 117)⟩,⟨Z3211,Z7505,Z3211,Z3211⟩,(R Z4598 u102 102)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5091,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1187,Z6739,Z1187,Z1187⟩,⟨Z2305,Z7157,Z2305,Z2305⟩,⟨Z3506,Z7658,Z3506,Z3506⟩⟩,⟨⟨Z353,Z5524,Z353,Z353⟩,⟨Z1404,Z6826,Z1404,Z1404⟩,⟨(R u50 Z2641 50),(R Z7272 u116 116),(R u50 Z2641 50),(R u50 Z2641 50)⟩,Z3862⟩,⟨⟨Z695,Z6094,Z695,Z695⟩,⟨(R u96 Z1561 96),(R Z6937 u77 77),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z3034,(R (R Z7417 u77 77) u116 116),Z3034,Z3034⟩,Z4258⟩,⟨⟨Z985,Z6402,Z985,Z985⟩,⟨(R u101 Z2018 101),(R Z7047 u116 116),(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨Z3262,Z7536,Z3262,Z3262⟩,Z4767⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5184,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1212 32),Z6760,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2364 48),Z7187,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3591,(R (R Z7699 u89 89) u116 116),Z3591,Z3591⟩⟩,⟨⟨Z476,Z5695,Z476,Z476⟩,⟨(R u96 Z1444 96),Z6865,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2820,Z7316,Z2820,Z2820⟩,Z3881⟩,⟨⟨(R Z771 u77 77),(R Z6174 u77 77),(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u96 Z1606 96),Z6958,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R (R Z3099 u108 108) u116 116),(R (R Z7441 u77 77) u89 89),(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩,Z4366⟩,⟨⟨Z1027,(R Z6498 u89 89),Z1027,Z1027⟩,⟨(R u112 (R u100 Z2073 100) 112),(R Z7069 u77 77),(R u112 (R u100 Z2073 100) 112),(R u112 (R u100 Z2073 100) 112)⟩,⟨Z3327,Z7565,Z3327,Z3327⟩,Z4854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4946,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1095,(R Z6666 u116 116),Z1095,Z1095⟩,⟨(R u106 (R u98 Z2180 98) 106),(R Z7096 u89 89),(R u106 (R u98 Z2180 98) 106),(R u106 (R u98 Z2180 98) 106)⟩,⟨Z3427,Z7602,Z3427,Z3427⟩⟩,⟨⟨Z270,Z5255,Z270,Z270⟩,⟨Z1307,(R Z6789 u77 77),Z1307,Z1307⟩,⟨(R u112 Z2434 112),Z7215,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3704,(R Z7783 u116 116),Z3704,Z3704⟩⟩,⟨⟨Z562,Z5962,Z562,Z562⟩,⟨Z1490,(R Z6895 u116 116),Z1490,Z1490⟩,⟨(R u113 Z2930 113),(R Z7346 u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩,(R Z4086 u102 102)⟩,⟨⟨(R u50 Z898 50),(R Z6272 u116 116),(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R (R Z1791 u33 33) u51 51),(R Z6988 u89 89),(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R Z3157 u117 117),(R Z7488 u77 77),(R Z3157 u117 117),(R Z3157 u117 117)⟩,(R Z4478 u102 102)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5060,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1148,(R Z6725 u116 116),Z1148,Z1148⟩,⟨Z2232,(R Z7121 u89 89),Z2232,Z2232⟩,⟨Z3462,Z7631,Z3462,Z3462⟩⟩,⟨⟨Z326,Z5302,Z326,Z326⟩,⟨(R Z1358 u89 89),Z6809,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u117 117),Z7237,(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u117 117),(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u117 117)⟩,⟨Z3825,(R Z7841 u116 116),Z3825,Z3825⟩⟩,⟨⟨Z632,Z6038,Z632,Z632⟩,⟨(R u32 Z1532 32),Z6915,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2999,(R (R Z7400 u77 77) u89 89),Z2999,Z2999⟩,Z4194⟩,⟨⟨(R (R Z959 u17 17) u51 51),(R Z6338 u77 77),(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R (R Z1946 u34 34) u37 37),(R Z7025 u116 116),(R (R Z1946 u34 34) u37 37),(R (R Z1946 u34 34) u37 37)⟩,⟨Z3233,Z7510,Z3233,Z3233⟩,Z4678⟩⟩,⟨⟨⟨Z155,Z5116,Z155,Z155⟩,⟨Z1192,Z6745,Z1192,Z1192⟩,⟨Z2327,(R Z7162 u116 116),Z2327,Z2327⟩,⟨Z3522,Z7670,Z3522,Z3522⟩⟩,⟨⟨Z380,Z5537,Z380,Z380⟩,⟨(R Z1409 u89 89),(R Z6832 u89 89),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u118 (R (R (R Z2781 u102 102) u114 114) u117 117) 118),(R Z7282 u116 116),(R u118 (R (R (R Z2781 u102 102) u114 114) u117 117) 118),(R u118 (R (R (R Z2781 u102 102) u114 114) u117 117) 118)⟩,Z3869⟩,⟨⟨(R Z721 u77 77),(R Z6110 u77 77),(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u32 Z1576 32),(R Z6943 u77 77),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z3041,(R Z7422 u77 77),Z3041,Z3041⟩,(R Z4278 u102 102)⟩,⟨⟨Z990,Z6422,Z990,Z990⟩,⟨Z2022,Z7052,Z2022,Z2022⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7548,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z4778⟩⟩,⟨⟨⟨(R u1 Z211 1),Z5202,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u96 Z1229 96),(R Z6764 u77 77),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 (R u106 Z2386 106) 112),(R Z7195 u77 77),(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,⟨Z3615,(R Z7704 u89 89),Z3615,Z3615⟩⟩,⟨⟨Z491,Z5726,Z491,Z491⟩,⟨(R u96 Z1451 96),(R Z6871 u116 116),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2831,Z7323,Z2831,Z2831⟩,Z3886⟩,⟨⟨Z777,Z6186,Z777,Z777⟩,⟨(R u32 Z1642 32),Z6964,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z3105,(R (R Z7455 u77 77) u116 116),Z3105,Z3105⟩,(R Z4386 u102 102)⟩,⟨⟨(R Z1038 u116 116),(R Z6522 u89 89),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R (R (R Z2104 u33 33) u42 42) u57 57),(R Z7075 u77 77),(R (R (R Z2104 u33 33) u42 42) u57 57),(R (R (R Z2104 u33 33) u42 42) u57 57)⟩,⟨Z3337,Z7571,Z3337,Z3337⟩,(R Z4875 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4991,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1119 u54 54),Z6706,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z2198,Z7104,Z2198,Z2198⟩,⟨Z3433,Z7614,Z3433,Z3433⟩⟩,⟨⟨Z287,Z5262,Z287,Z287⟩,⟨Z1316,Z6793,Z1316,Z1316⟩,⟨(R u48 Z2471 48),(R Z7221 u116 116),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3758,Z7791,Z3758,Z3758⟩⟩,⟨⟨Z567,Z5974,Z567,Z567⟩,⟨(R Z1514 u89 89),Z6900,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨Z2946,(R Z7364 u116 116),Z2946,Z2946⟩,Z4118⟩,⟨⟨(R u50 Z902 50),Z6286,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R u100 Z1799 100),(R Z7003 u116 116),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z3180 u54 54),Z7494,(R Z3180 u54 54),(R Z3180 u54 54)⟩,Z4498⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5067,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1161,Z6730,Z1161,Z1161⟩,⟨(R Z2237 u108 108),(R Z7126 u89 89),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3467,(R (R Z7637 u89 89) u116 116),Z3467,Z3467⟩⟩,⟨⟨Z340,Z5306,Z340,Z340⟩,⟨Z1375,Z6815,Z1375,Z1375⟩,⟨(R u113 Z2612 113),(R Z7244 u89 89),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3831⟩,⟨⟨(R Z639 u9 9),Z6054,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1547 96),Z6920,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z3018,(R Z7407 u77 77),Z3018,Z3018⟩,Z4210⟩,⟨⟨Z969,(R Z6358 u89 89),Z969,Z969⟩,⟨(R u101 Z2004 101),Z7034,(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨Z3248,(R (R Z7516 u89 89) u116 116),Z3248,Z3248⟩,Z4726⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z5139 u102 102),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1197,(R Z6749 u77 77),Z1197,Z1197⟩,⟨(R u101 Z2335 101),Z7170,(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨Z3555,(R Z7675 u116 116),Z3555,Z3555⟩⟩,⟨⟨Z405,Z5541,Z405,Z405⟩,⟨Z1413,(R Z6837 u89 89),Z1413,Z1413⟩,⟨Z2787,(R Z7305 u77 77),Z2787,Z2787⟩,Z3873⟩,⟨⟨Z737,(R Z6126 u89 89),Z737,Z737⟩,⟨(R u32 Z1581 32),Z6947,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z3048,(R Z7430 u77 77),Z3048,Z3048⟩,Z4298⟩,⟨⟨Z999,Z6446,Z999,Z999⟩,⟨(R u48 Z2038 48),(R Z7057 u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7553 u116 116),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩,Z4812⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5223,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u96 Z1238 96),(R Z6768 u89 89),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2404 48),(R Z7200 u77 77),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3619,(R Z7716 u89 89),Z3619,Z3619⟩⟩,⟨⟨(R Z506 u66 66),Z5743,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u96 Z1458 96),Z6880,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2835 u117 117),Z7329,(R Z2835 u117 117),(R Z2835 u117 117)⟩,Z3998⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6210 u116 116),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1646 96),Z6970,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z3121,(R (R Z7468 u77 77) u116 116),Z3121,Z3121⟩,Z4410⟩,⟨⟨Z1042,Z6574,Z1042,Z1042⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7081 u77 77),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3359,Z7576,Z3359,Z3359⟩,Z4915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4926,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1067 u17 17) u53 53),Z6598,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨Z2128,Z7088,Z2128,Z2128⟩,⟨Z3388,(R Z7584 u89 89),Z3388,Z3388⟩⟩,⟨⟨Z260,Z5241,Z260,Z260⟩,⟨(R u96 Z1247 96),(R Z6779 u77 77),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2411 48),Z7206,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3649,(R Z7727 u89 89),Z3649,Z3649⟩⟩,⟨⟨Z529,Z5749,Z529,Z529⟩,⟨Z1477,(R Z6886 u77 77),Z1477,Z1477⟩,⟨(R Z2866 u54 54),Z7336,(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z4054⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6238,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 Z1653 96),Z6978,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z3137,(R (R Z7476 u77 77) u116 116),Z3137,Z3137⟩,Z4438⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5007,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u118 Z1128 118),(R Z6716 u77 77),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z2212,Z7111,Z2212,Z2212⟩,⟨Z3446,(R Z7620 u116 116),Z3446,Z3446⟩⟩,⟨⟨Z300,Z5267,Z300,Z300⟩,⟨Z1350,(R Z6800 u116 116),Z1350,Z1350⟩,⟨(R u112 Z2478 112),(R Z7227 u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3763,(R Z7821 u116 116),Z3763,Z3763⟩⟩,⟨⟨Z612,(R Z6006 u116 116),Z612,Z612⟩,⟨Z1519,Z6905,Z1519,Z1519⟩,⟨Z2979,Z7382,Z2979,Z2979⟩,Z4146⟩,⟨⟨(R (R Z932 u66 66) u114 114),(R Z6302 u77 77),(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),(R Z7016 u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩,⟨(R u118 Z3193 118),Z7500,(R u118 Z3193 118),(R u118 Z3193 118)⟩,Z4534⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5072,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1181,Z6735,Z1181,Z1181⟩,⟨(R u48 Z2249 48),Z7144,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3501,Z7653,Z3501,Z3501⟩⟩,⟨⟨Z350,Z5372,Z350,Z350⟩,⟨Z1394,Z6822,Z1394,Z1394⟩,⟨(R u113 Z2617 113),Z7262,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3859⟩,⟨⟨Z678,(R Z6078 u116 116),Z678,Z678⟩,⟨(R u96 Z1558 96),(R Z6933 u77 77),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z3031,(R (R Z7412 u77 77) u89 89),Z3031,Z3031⟩,Z4242⟩,⟨⟨Z982,Z6393,Z982,Z982⟩,⟨(R u101 Z2015 101),Z7041,(R u101 Z2015 101),(R u101 Z2015 101)⟩,⟨Z3255,Z7532,Z3255,Z3255⟩,Z4751⟩⟩,⟨⟨⟨(R Z188 u66 66),Z5147,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u32 Z1206 32),Z6755,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2352 48),Z7179,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3572,Z7685,Z3572,Z3572⟩⟩,⟨⟨Z459,Z5661,Z459,Z459⟩,⟨(R u32 Z1426 32),Z6853,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R (R Z2813 u51 51) u53 53),Z7311,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3878⟩,⟨⟨Z749,Z6158,Z749,Z749⟩,⟨(R u96 Z1603 96),Z6955,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z3075,(R (R Z7437 u77 77) u89 89),Z3075,Z3075⟩,Z4322⟩,⟨⟨Z1018,Z6482,Z1018,Z1018⟩,⟨(R u112 (R u100 Z2061 100) 112),Z7066,(R u112 (R u100 Z2061 100) 112),(R u112 (R u100 Z2061 100) 112)⟩,⟨Z3323,Z7562,Z3323,Z3323⟩,Z4843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4933,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1091 u117 117),Z6646,(R Z1091 u117 117),(R Z1091 u117 117)⟩,⟨(R u106 (R u98 Z2171 98) 106),Z7093,(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,⟨Z3417,Z7598,Z3417,Z3417⟩⟩,⟨⟨Z265,Z5252,Z265,Z265⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z6784 u77 77),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2431 112),Z7212,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3699,(R Z7776 u116 116),Z3699,Z3699⟩⟩,⟨⟨Z559,Z5872,Z559,Z559⟩,⟨Z1485,(R Z6890 u89 89),Z1485,Z1485⟩,⟨(R u113 Z2921 113),Z7341,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4070⟩,⟨⟨Z894,Z6258,Z894,Z894⟩,⟨(R (R (R Z1786 u33 33) u36 36) u51 51),(R Z6983 u89 89),(R (R (R Z1786 u33 33) u36 36) u51 51),(R (R (R Z1786 u33 33) u36 36) u51 51)⟩,⟨(R Z3152 u117 117),(R Z7485 u77 77),(R Z3152 u117 117),(R Z3152 u117 117)⟩,Z4462⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5046,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u118 Z1139 118),(R Z6720 u89 89),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2229,Z7116,Z2229,Z2229⟩,⟨Z3455,Z7628,Z3455,Z3455⟩⟩,⟨⟨Z320,Z5287,Z320,Z320⟩,⟨(R Z1355 u89 89),Z6805,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u113 Z2512 113),Z7234,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3822,(R Z7837 u116 116),Z3822,Z3822⟩⟩,⟨⟨Z621,Z6026,Z621,Z621⟩,⟨(R u32 Z1523 32),(R Z6911 u116 116),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u106 Z2988 106),Z7395,(R u106 Z2988 106),(R u106 Z2988 106)⟩,Z4178⟩,⟨⟨Z941,(R Z6324 u77 77),Z941,Z941⟩,⟨(R (R (R u101 (R Z1922 u97 97) 101) u102 102) u117 117),Z7021,(R (R (R u101 (R Z1922 u97 97) 101) u102 102) u117 117),(R (R (R u101 (R Z1922 u97 97) 101) u102 102) u117 117)⟩,⟨Z3222,(R Z7506 u116 116),Z3222,Z3222⟩,(R Z4602 u102 102)⟩⟩,⟨⟨⟨Z139,Z5097,Z139,Z139⟩,⟨Z1189,Z6741,Z1189,Z1189⟩,⟨Z2311,(R Z7159 u116 116),Z2311,Z2311⟩,⟨Z3515,Z7659,Z3515,Z3515⟩⟩,⟨⟨Z354,Z5526,Z354,Z354⟩,⟨Z1406,Z6827,Z1406,Z1406⟩,⟨(R u50 Z2643 50),Z7274,(R u50 Z2643 50),(R u50 Z2643 50)⟩,Z3863⟩,⟨⟨Z697,Z6098,Z697,Z697⟩,⟨Z1572,(R Z6939 u77 77),Z1572,Z1572⟩,⟨Z3035,(R Z7419 u77 77),Z3035,Z3035⟩,Z4262⟩,⟨⟨Z986,Z6404,Z986,Z986⟩,⟨(R u101 Z2019 101),Z7049,(R u101 Z2019 101),(R u101 Z2019 101)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7537,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z4769⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5185,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u32 Z1215 32),Z6761,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 (R u106 Z2375 106) 112),(R Z7188 u77 77),(R u112 (R u106 Z2375 106) 112),(R u112 (R u106 Z2375 106) 112)⟩,⟨Z3595,(R Z7701 u89 89),Z3595,Z3595⟩⟩,⟨⟨(R (R Z481 u9 9) u42 42),Z5697,(R (R Z481 u9 9) u42 42),(R (R Z481 u9 9) u42 42)⟩,⟨(R u96 Z1445 96),Z6867,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2821,Z7317,Z2821,Z2821⟩,Z3882⟩,⟨⟨(R Z772 u77 77),Z6178,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u96 Z1607 96),Z6959,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R Z3100 u116 116),(R (R Z7442 u77 77) u89 89),(R Z3100 u116 116),(R Z3100 u116 116)⟩,Z4370⟩,⟨⟨Z1029,(R Z6506 u89 89),Z1029,Z1029⟩,⟨(R u112 (R u100 Z2074 100) 112),(R Z7070 u77 77),(R u112 (R u100 Z2074 100) 112),(R u112 (R u100 Z2074 100) 112)⟩,⟨Z3328,Z7566,Z3328,Z3328⟩,Z4855⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4968,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z1096,(R Z6670 u116 116),Z1096,Z1096⟩,⟨(R u106 (R u98 Z2182 98) 106),Z7098,(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,⟨Z3428,Z7603,Z3428,Z3428⟩⟩,⟨⟨Z272,Z5257,Z272,Z272⟩,⟨Z1312,(R Z6790 u77 77),Z1312,Z1312⟩,⟨(R u112 Z2435 112),(R Z7216 u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3706,(R Z7784 u116 116),Z3706,Z3706⟩⟩,⟨⟨Z563,Z5966,Z563,Z563⟩,⟨Z1501,Z6897,Z1501,Z1501⟩,⟨(R u113 Z2933 113),(R (R Z7347 u89 89) u116 116),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4090⟩,⟨⟨(R u50 Z899 50),Z6278,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R u100 Z1796 100),(R Z6989 u89 89),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z3158,Z7489,Z3158,Z3158⟩,Z4482⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5061,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1149,Z6727,Z1149,Z1149⟩,⟨Z2233,(R (R Z7122 u89 89) u116 116),Z2233,Z2233⟩,⟨Z3463,Z7632,Z3463,Z3463⟩⟩,⟨⟨Z329,Z5303,Z329,Z329⟩,⟨Z1360,Z6811,Z1360,Z1360⟩,⟨(R u50 (R u49 Z2524 49) 50),(R Z7239 u89 89),(R u50 (R u49 Z2524 49) 50),(R u50 (R u49 Z2524 49) 50)⟩,⟨Z3826,(R Z7842 u116 116),Z3826,Z3826⟩⟩,⟨⟨Z633,(R Z6042 u77 77),Z633,Z633⟩,⟨(R u32 Z1534 32),Z6916,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z3005,(R Z7402 u77 77),Z3005,Z3005⟩,Z4198⟩,⟨⟨(R (R Z960 u17 17) u51 51),(R Z6342 u77 77),(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R (R Z1950 u34 34) u54 54),(R Z7026 u116 116),(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨Z3234,Z7511,Z3234,Z3234⟩,Z4682⟩⟩,⟨⟨⟨Z158,Z5122,Z158,Z158⟩,⟨Z1193,Z6746,Z1193,Z1193⟩,⟨(R u101 Z2329 101),Z7167,(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨Z3524,Z7671,Z3524,Z3524⟩⟩,⟨⟨Z401,Z5538,Z401,Z401⟩,⟨(R Z1410 u89 89),(R (R Z6833 u89 89) u116 116),(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),Z7288,(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩,Z3870⟩,⟨⟨Z723,Z6114,Z723,Z723⟩,⟨(R u32 Z1578 32),(R Z6944 u77 77),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z3043,(R Z7425 u77 77),Z3043,Z3043⟩,Z4282⟩,⟨⟨Z992,(R Z6426 u116 116),Z992,Z992⟩,⟨Z2028,(R Z7053 u77 77),Z2028,Z2028⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7549,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩,Z4779⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5211,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1232 96),Z6765,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 (R u106 Z2387 106) 112),(R (R Z7196 u77 77) u116 116),(R u112 (R u106 Z2387 106) 112),(R u112 (R u106 Z2387 106) 112)⟩,⟨Z3616,(R (R Z7712 u89 89) u116 116),Z3616,Z3616⟩⟩,⟨⟨(R u106 Z498 106),Z5727,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u96 Z1452 96),(R Z6872 u116 116),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2832,Z7325,Z2832,Z2832⟩,Z3982⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6190 u89 89),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1643 96),Z6967,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z3108,(R Z7458 u77 77),Z3108,Z3108⟩,Z4390⟩,⟨⟨(R Z1039 u116 116),(R Z6525 u89 89),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u42 42),(R (R Z7076 u77 77) u116 116),(R (R (R Z2105 u9 9) u33 33) u42 42),(R (R (R Z2105 u9 9) u33 33) u42 42)⟩,⟨Z3339,(R Z7572 u116 116),Z3339,Z3339⟩,Z4903⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4996,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1121 u54 54),Z6710,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z2203,Z7105,Z2203,Z2203⟩,⟨Z3434,Z7615,Z3434,Z3434⟩⟩,⟨⟨(R (R Z295 u66 66) u102 102),Z5263,(R (R Z295 u66 66) u102 102),(R (R Z295 u66 66) u102 102)⟩,⟨Z1317,Z6794,Z1317,Z1317⟩,⟨(R u112 Z2472 112),Z7223,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3759,Z7794,Z3759,Z3759⟩⟩,⟨⟨Z586,Z5978,Z586,Z586⟩,⟨(R (R Z1515 u77 77) u89 89),Z6901,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u50 Z2957 50),Z7367,(R u50 Z2957 50),(R u50 Z2957 50)⟩,Z4122⟩,⟨⟨(R u50 Z903 50),Z6287,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R Z1817 u97 97),Z7005,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z3181,(R Z7495 u116 116),Z3181,Z3181⟩,Z4502⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5068,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1164,Z6731,Z1164,Z1164⟩,⟨(R Z2238 u108 108),(R Z7127 u89 89),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3488,(R Z7639 u89 89),Z3488,Z3488⟩⟩,⟨⟨Z346,Z5312,Z346,Z346⟩,⟨Z1376,Z6816,Z1376,Z1376⟩,⟨(R u113 Z2613 113),(R Z7245 u89 89),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3832⟩,⟨⟨(R Z640 u9 9),(R Z6058 u89 89),(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1548 96),(R Z6921 u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7408 u77 77),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4222⟩,⟨⟨Z970,Z6366,Z970,Z970⟩,⟨(R u101 Z2006 101),Z7035,(R u101 Z2006 101),(R u101 Z2006 101)⟩,⟨Z3249,(R Z7518 u89 89),Z3249,Z3249⟩,Z4730⟩⟩,⟨⟨⟨(R u100 Z174 100),Z5143,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1198,Z6750,Z1198,Z1198⟩,⟨(R u101 Z2338 101),Z7171,(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨Z3557,(R Z7676 u116 116),Z3557,Z3557⟩⟩,⟨⟨(R u65 Z434 65),Z5586,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u32 Z1414 32),(R Z6838 u89 89),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2795,(R Z7306 u77 77),Z2795,Z2795⟩,Z3874⟩,⟨⟨Z739,Z6134,Z739,Z739⟩,⟨(R u32 Z1582 32),(R Z6948 u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z3049,(R Z7431 u77 77),Z3049,Z3049⟩,Z4302⟩,⟨⟨Z1005,(R Z6450 u89 89),Z1005,Z1005⟩,⟨(R u48 Z2039 48),Z7059,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3317,(R Z7554 u116 116),Z3317,Z3317⟩,Z4814⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z5224,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u96 Z1241 96),Z6770,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2405 48),(R Z7201 u77 77),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3620,(R (R Z7719 u89 89) u116 116),Z3620,Z3620⟩⟩,⟨⟨Z512,Z5744,Z512,Z512⟩,⟨Z1466,Z6882,Z1466,Z1466⟩,⟨(R Z2839 u117 117),Z7330,(R Z2839 u117 117),(R Z2839 u117 117)⟩,Z4002⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6222,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1648 96),(R Z6971 u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z7470 u77 77),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩,Z4414⟩,⟨⟨Z1044,(R Z6578 u116 116),Z1044,Z1044⟩,⟨(R u106 Z2112 106),Z7082,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3372,Z7577,Z3372,Z3372⟩,Z4916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z4929,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R (R Z1068 u17 17) u53 53),(R Z6630 u116 116),(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨(R Z2135 u97 97),(R Z7089 u116 116),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3395,(R Z7585 u89 89),Z3395,Z3395⟩⟩,⟨⟨Z261,Z5242,Z261,Z261⟩,⟨Z1255,(R Z6780 u77 77),Z1255,Z1255⟩,⟨(R u112 Z2428 112),Z7208,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3651,(R Z7728 u89 89),Z3651,Z3651⟩⟩,⟨⟨Z531,Z5750,Z531,Z531⟩,⟨Z1481,Z6887,Z1481,Z1481⟩,⟨(R u118 Z2869 118),(R Z7337 u116 116),(R u118 Z2869 118),(R u118 Z2869 118)⟩,Z4058⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6242,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u96 Z1655 96),Z6979,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z3138,(R (R Z7477 u77 77) u116 116),Z3138,Z3138⟩,Z4446⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5010,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u118 Z1131 118),Z6717,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z2226,(R Z7112 u116 116),Z2226,Z2226⟩,⟨Z3447,(R Z7621 u116 116),Z3447,Z3447⟩⟩,⟨⟨Z308,(R Z5279 u102 102),Z308,Z308⟩,⟨Z1351,Z6802,Z1351,Z1351⟩,⟨(R u112 Z2480 112),Z7229,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3764,(R Z7822 u116 116),Z3764,Z3764⟩⟩,⟨⟨(R Z614 u108 108),Z6014,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u32 Z1520 32),(R Z6906 u89 89),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u106 Z2982 106),(R Z7385 u116 116),(R u106 Z2982 106),(R u106 Z2982 106)⟩,(R Z4154 u102 102)⟩,⟨⟨(R (R Z933 u66 66) u114 114),(R (R Z6306 u77 77) u89 89),(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨(R (R (R u101 (R Z1918 u97 97) 101) u102 102) u117 117),Z7018,(R (R (R u101 (R Z1918 u97 97) 101) u102 102) u117 117),(R (R (R u101 (R Z1918 u97 97) 101) u102 102) u117 117)⟩,⟨(R u118 Z3202 118),(R Z7501 u89 89),(R u118 Z3202 118),(R u118 Z3202 118)⟩,Z4542⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5083,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1185,Z6736,Z1185,Z1185⟩,⟨(R u48 Z2261 48),(R Z7152 u116 116),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3503,(R Z7654 u116 116),Z3503,Z3503⟩⟩,⟨⟨Z351,(R Z5455 u102 102),Z351,Z351⟩,⟨Z1395,(R Z6823 u116 116),Z1395,Z1395⟩,⟨(R Z2626 u116 116),Z7263,(R Z2626 u116 116),(R Z2626 u116 116)⟩,Z3860⟩,⟨⟨Z680,Z6086,Z680,Z680⟩,⟨(R u96 Z1559 96),(R Z6934 u77 77),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z3032,(R Z7414 u77 77),Z3032,Z3032⟩,Z4246⟩,⟨⟨Z983,Z6398,Z983,Z983⟩,⟨(R u101 Z2016 101),(R Z7042 u89 89),(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨Z3260,(R Z7533 u116 116),Z3260,Z3260⟩,Z4757⟩⟩,⟨⟨⟨Z194,(R Z5160 u102 102),Z194,Z194⟩,⟨(R u32 Z1209 32),Z6757,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2362 48),Z7184,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3575,Z7687,Z3575,Z3575⟩⟩,⟨⟨Z471,Z5662,Z471,Z471⟩,⟨(R u32 Z1432 32),Z6854,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2818,Z7313,Z2818,Z2818⟩,Z3879⟩,⟨⟨Z767,Z6162,Z767,Z767⟩,⟨(R u96 Z1604 96),Z6956,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z3078,(R (R (R Z7438 u77 77) u89 89) u116 116),Z3078,Z3078⟩,Z4338⟩,⟨⟨Z1021,Z6486,Z1021,Z1021⟩,⟨(R u112 Z2064 112),Z7067,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3325,Z7563,Z3325,Z3325⟩,(R Z4850 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4936,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1093 u117 117),(R Z6658 u116 116),(R Z1093 u117 117),(R Z1093 u117 117)⟩,⟨(R u106 Z2172 106),Z7094,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3418,(R Z7599 u116 116),Z3418,Z3418⟩⟩,⟨⟨Z267,Z5253,Z267,Z267⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z6786 u77 77),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2432 112),Z7213,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3701,Z7779,Z3701,Z3701⟩⟩,⟨⟨Z560,(R Z5895 u77 77),Z560,Z560⟩,⟨Z1486,Z6892,Z1486,Z1486⟩,⟨(R u113 Z2924 113),Z7342,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4074⟩,⟨⟨(R u50 Z896 50),Z6266,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R (R (R Z1788 u33 33) u36 36) u51 51),(R Z6985 u89 89),(R (R (R Z1788 u33 33) u36 36) u51 51),(R (R (R Z1788 u33 33) u36 36) u51 51)⟩,⟨(R Z3153 u117 117),(R Z7486 u77 77),(R Z3153 u117 117),(R Z3153 u117 117)⟩,Z4466⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5056,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u118 Z1140 118),Z6722,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2230,Z7117,Z2230,Z2230⟩,⟨Z3456,Z7629,Z3456,Z3456⟩⟩,⟨⟨Z321,Z5298,Z321,Z321⟩,⟨(R Z1356 u89 89),Z6806,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u113 Z2514 113),Z7235,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3823,(R Z7839 u116 116),Z3823,Z3823⟩⟩,⟨⟨Z622,Z6030,Z622,Z622⟩,⟨(R u32 Z1530 32),Z6913,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u106 Z2991 106),(R Z7398 u77 77),(R u106 Z2991 106),(R u106 Z2991 106)⟩,Z4186⟩,⟨⟨Z944,(R (R Z6326 u77 77) u116 116),Z944,Z944⟩,⟨(R (R u101 (R Z1923 u97 97) 101) u117 117),(R Z7023 u116 116),(R (R u101 (R Z1923 u97 97) 101) u117 117),(R (R u101 (R Z1923 u97 97) 101) u117 117)⟩,⟨Z3223,Z7508,Z3223,Z3223⟩,Z4626⟩⟩,⟨⟨⟨Z141,Z5101,Z141,Z141⟩,⟨Z1190,(R Z6742 u116 116),Z1190,Z1190⟩,⟨Z2314,(R Z7160 u116 116),Z2314,Z2314⟩,⟨Z3519,(R Z7667 u116 116),Z3519,Z3519⟩⟩,⟨⟨Z377,Z5531,Z377,Z377⟩,⟨(R Z1407 u89 89),Z6828,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2646,Z7275,Z2646,Z2646⟩,Z3866⟩,⟨⟨(R Z718 u77 77),Z6102,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨(R u32 Z1573 32),(R (R Z6940 u77 77) u116 116),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z3037,(R Z7420 u77 77),Z3037,Z3037⟩,Z4266⟩,⟨⟨Z988,(R Z6406 u89 89),Z988,Z988⟩,⟨Z2020,Z7050,Z2020,Z2020⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7538,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z4773⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5186,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1219 32),Z6762,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2377 112),(R Z7190 u77 77),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3613,(R Z7702 u89 89),Z3613,Z3613⟩⟩,⟨⟨(R (R Z483 u9 9) u42 42),(R Z5720 u102 102),(R (R Z483 u9 9) u42 42),(R (R Z483 u9 9) u42 42)⟩,⟨(R u96 Z1446 96),Z6868,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2822,Z7318,Z2822,Z2822⟩,Z3883⟩,⟨⟨(R Z774 u77 77),Z6182,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u96 Z1608 96),(R Z6960 u89 89),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R (R Z3103 u108 108) u116 116),(R (R Z7443 u77 77) u89 89),(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩,Z4374⟩,⟨⟨Z1036,(R (R Z6510 u89 89) u116 116),Z1036,Z1036⟩,⟨(R u112 Z2076 112),(R (R Z7071 u77 77) u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3333,(R Z7567 u89 89),Z3333,Z3333⟩,Z4857⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4973,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1100,Z6694,Z1100,Z1100⟩,⟨(R (R u106 Z2185 106) u108 108),Z7100,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨Z3430,Z7604,Z3430,Z3430⟩⟩,⟨⟨Z276,(R Z5259 u102 102),Z276,Z276⟩,⟨Z1314,(R Z6791 u77 77),Z1314,Z1314⟩,⟨(R u112 Z2436 112),Z7218,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3719,(R Z7785 u116 116),Z3719,Z3719⟩⟩,⟨⟨Z564,(R Z5970 u77 77),Z564,Z564⟩,⟨Z1507,Z6898,Z1507,Z1507⟩,⟨(R u113 Z2936 113),(R Z7350 u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4098⟩,⟨⟨Z900,Z6282,Z900,Z900⟩,⟨(R u100 Z1797 100),(R Z6990 u89 89),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z3165,(R Z7490 u89 89),Z3165,Z3165⟩,Z4490⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5062,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1151,Z6728,Z1151,Z1151⟩,⟨Z2235,(R Z7124 u89 89),Z2235,Z2235⟩,⟨Z3464,(R Z7634 u89 89),Z3464,Z3464⟩⟩,⟨⟨Z333,Z5304,Z333,Z333⟩,⟨Z1362,(R Z6812 u116 116),Z1362,Z1362⟩,⟨(R u50 (R u49 Z2526 49) 50),(R Z7241 u89 89),(R u50 (R u49 Z2526 49) 50),(R u50 (R u49 Z2526 49) 50)⟩,⟨Z3829,Z7849,Z3829,Z3829⟩⟩,⟨⟨Z634,Z6046,Z634,Z634⟩,⟨(R u32 Z1535 32),Z6918,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z3006,(R Z7404 u77 77),Z3006,Z3006⟩,Z4202⟩,⟨⟨(R (R Z962 u17 17) u51 51),(R Z6346 u77 77),(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨Z1977,Z7032,Z1977,Z1977⟩,⟨Z3235,(R Z7513 u89 89),Z3235,Z3235⟩,Z4686⟩⟩,⟨⟨⟨(R Z163 u36 36),Z5127,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1195,Z6747,Z1195,Z1195⟩,⟨(R u101 Z2332 101),Z7168,(R u101 Z2332 101),(R u101 Z2332 101)⟩,⟨Z3525,Z7672,Z3525,Z3525⟩⟩,⟨⟨Z403,Z5539,Z403,Z403⟩,⟨Z1411,(R Z6835 u89 89),Z1411,Z1411⟩,⟨(R u118 (R (R (R Z2783 u102 102) u114 114) u117 117) 118),(R Z7293 u77 77),(R u118 (R (R (R Z2783 u102 102) u114 114) u117 117) 118),(R u118 (R (R (R Z2783 u102 102) u114 114) u117 117) 118)⟩,Z3871⟩,⟨⟨Z724,Z6118,Z724,Z724⟩,⟨(R u32 Z1579 32),(R Z6945 u77 77),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z3045,(R Z7427 u77 77),Z3045,Z3045⟩,Z4290⟩,⟨⟨Z993,Z6434,Z993,Z993⟩,⟨Z2030,Z7055,Z2030,Z2030⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7550,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩,Z4799⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5213 u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u96 Z1235 96),Z6766,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2390 112),(R Z7198 u77 77),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3617,(R Z7714 u89 89),Z3617,Z3617⟩⟩,⟨⟨(R u106 Z501 106),Z5730,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u96 Z1456 96),Z6878,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2833,(R Z7326 u116 116),Z2833,Z2833⟩,Z3986⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6198,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1644 96),Z6968,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z3109,(R Z7459 u77 77),Z3109,Z3109⟩,Z4398⟩,⟨⟨(R Z1040 u116 116),(R Z6526 u89 89),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u42 42) u57 57),(R Z7079 u77 77),(R (R (R (R Z2107 u9 9) u33 33) u42 42) u57 57),(R (R (R (R Z2107 u9 9) u33 33) u42 42) u57 57)⟩,⟨Z3351,Z7574,Z3351,Z3351⟩,Z4909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4998,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1122,Z6713,Z1122,Z1122⟩,⟨Z2204,Z7106,Z2204,Z2204⟩,⟨Z3437,Z7616,Z3437,Z3437⟩⟩,⟨⟨(R (R Z296 u66 66) u102 102),Z5264,(R (R Z296 u66 66) u102 102),(R (R Z296 u66 66) u102 102)⟩,⟨Z1327,(R Z6795 u89 89),Z1327,Z1327⟩,⟨(R u112 Z2474 112),Z7224,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3760,Z7795,Z3760,Z3760⟩⟩,⟨⟨Z588,(R Z5986 u89 89),Z588,Z588⟩,⟨(R Z1516 u77 77),(R Z6902 u77 77),(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨(R u50 Z2961 50),(R Z7377 u116 116),(R u50 Z2961 50),(R u50 Z2961 50)⟩,Z4130⟩,⟨⟨(R Z904 u17 17),Z6290,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u100 (R u98 Z1845 98) 100),Z7006,(R u100 (R u98 Z1845 98) 100),(R u100 (R u98 Z1845 98) 100)⟩,⟨(R Z3184 u54 54),Z7497,(R Z3184 u54 54),(R Z3184 u54 54)⟩,Z4506⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5069,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1167,Z6732,Z1167,Z1167⟩,⟨(R Z2239 u108 108),Z7138,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3495,(R Z7640 u89 89),Z3495,Z3495⟩⟩,⟨⟨Z347,Z5341,Z347,Z347⟩,⟨Z1380,Z6817,Z1380,Z1380⟩,⟨(R u113 Z2614 113),(R Z7246 u89 89),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3852⟩,⟨⟨(R Z643 u9 9),Z6066,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1549 96),Z6923,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7409 u77 77),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4230⟩,⟨⟨Z971,Z6374,Z971,Z971⟩,⟨(R u101 Z2007 101),(R Z7038 u77 77),(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨Z3251,(R Z7519 u89 89),Z3251,Z3251⟩,Z4739⟩⟩,⟨⟨⟨Z184,Z5144,Z184,Z184⟩,⟨Z1199,Z6751,Z1199,Z1199⟩,⟨(R Z2344 u77 77),Z7174,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3559,(R Z7677 u116 116),Z3559,Z3559⟩⟩,⟨⟨(R u65 Z441 65),Z5603,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 Z1419 32),Z6849,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2796,Z7307,Z2796,Z2796⟩,Z3875⟩,⟨⟨Z740,Z6142,Z740,Z740⟩,⟨(R u96 Z1599 96),Z6950,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z3050,(R Z7432 u77 77),Z3050,Z3050⟩,Z4306⟩,⟨⟨Z1015,Z6458,Z1015,Z1015⟩,⟨(R u48 Z2044 48),(R Z7062 u116 116),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3319,(R Z7555 u116 116),Z3319,Z3319⟩,(R Z4817 u102 102)⟩⟩,⟨⟨⟨(R u101 (R u65 Z239 65) 101),Z5229,(R u101 (R u65 Z239 65) 101),(R u101 (R u65 Z239 65) 101)⟩,⟨(R u96 Z1242 96),(R Z6773 u116 116),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2407 48),Z7202,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3644,(R (R Z7720 u89 89) u116 116),Z3644,Z3644⟩⟩,⟨⟨Z518,Z5745,Z518,Z518⟩,⟨Z1474,Z6883,Z1474,Z1474⟩,⟨Z2840,Z7331,Z2840,Z2840⟩,Z4006⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6226,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1649 96),Z6973,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7471 u77 77),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,Z4418⟩,⟨⟨(R Z1063 u17 17),Z6586,(R Z1063 u17 17),(R Z1063 u17 17)⟩,⟨(R u106 Z2115 106),Z7083,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3375,(R Z7579 u89 89),Z3375,Z3375⟩,Z4921⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26024 ok26024)
