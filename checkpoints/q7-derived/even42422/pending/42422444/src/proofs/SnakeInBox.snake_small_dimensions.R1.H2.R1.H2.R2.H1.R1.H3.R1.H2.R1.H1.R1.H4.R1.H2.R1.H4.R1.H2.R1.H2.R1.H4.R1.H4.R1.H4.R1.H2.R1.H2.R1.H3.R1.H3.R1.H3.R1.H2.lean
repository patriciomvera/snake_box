import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s24045 : Store4 := (node (node (node (node (node (node (lf 22541666230281) (lf 9297996769550045495326) (lf 22541666230281) (lf 22541666230281)) (node (lf 855787295844155546) (lf 1157552657113350158) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1827033) (lf 891790797048430606) (lf 1827033) (lf 1827033)) (lf 3391773)) (node (node (lf 120409073885339) (lf 9372062974519473537064) (lf 120409073885339) (lf 120409073885339)) (node (lf 179226167279687) (lf 141298653560874) (lf 179226167279687) (lf 179226167279687)) (node (lf 7181262891) (lf 5503336484) (lf 7181262891) (lf 7181262891)) (lf 3244363)) (node (node (lf 32438747504683) (lf 9371783754641110941742) (lf 32438747504683) (lf 32438747504683)) (node (lf 8191291231262545068174) (lf 1157562558757945448) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104933028083) (lf 1125991174495682598) (lf 139104933028083) (lf 139104933028083)) (lf 3359103)) (node (node (lf 63225610018867) (lf 9298140910026889052236) (lf 63225610018867) (lf 63225610018867)) (node (lf 16711885015) (lf 4563697676) (lf 16711885015) (lf 16711885015)) (node (lf 9372076526007534436538) (lf 127550597431346) (lf 9372076526007534436538) (lf 9372076526007534436538)) (lf 7527046284777389129752))) (node (node (node (lf 1215997190170869775) (lf 8043555127638289121320) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 16980091061) (lf 141297579819034) (lf 16980091061) (lf 16980091061)) (node (lf 1892581) (lf 1107970178647621658) (lf 1892581) (lf 1892581)) (lf 3211559)) (node (node (lf 52231030431771) (lf 9371765739143089799212) (lf 52231030431771) (lf 52231030431771)) (node (lf 1044953874766045382) (lf 127552006717490) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 13429734148749316948012) (lf 1126008766681628708) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3391835)) (node (node (lf 59926403964965) (lf 8043699249423435006004) (lf 59926403964965) (lf 59926403964965)) (node (lf 14027432081) (lf 84669643309064) (lf 14027432081) (lf 14027432081)) (node (lf 65428660084791) (lf 1125993373518823466) (lf 65428660084791) (lf 65428660084791)) (lf 6641530507245635469328)) (node (node (lf 1499191) (lf 17247862817) (lf 1499191) (lf 1499191)) (node (lf 67626072629275) (lf 93463052107788) (lf 67626072629275) (lf 67626072629275)) (node (lf 69827243728959) (lf 7248429124) (lf 69827243728959) (lf 69827243728959)) (lf 8043492070646436053020))) (node (node (node (lf 936845490254913678) (lf 9371765736944066543656) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 17114325179) (lf 127550328438817) (lf 17114325179) (lf 17114325179)) (node (lf 16577781959) (lf 1098962979258777626) (lf 16577781959) (lf 16577781959)) (lf 3506485)) (node (node (lf 160531650773029) (lf 8855355984270085161004) (lf 160531650773029) (lf 160531650773029)) (node (lf 1679437) (lf 141303619682372) (lf 1679437) (lf 1679437)) (node (lf 1144046262184165550) (lf 135247849947172) (lf 1144046262184165550) (lf 1144046262184165550)) (lf 3211625)) (node (node (lf 34637770743823) (lf 9372080996614564446262) (lf 34637770743823) (lf 34637770743823)) (node (lf 51132995625029) (lf 111055640870920) (lf 51132995625029) (lf 51132995625029)) (node (lf 2039929) (lf 1098971775352274986) (lf 2039929) (lf 2039929)) (lf 6862963493724590800912)) (node (node (lf 8120639543) (lf 127554154201096) (lf 8120639543) (lf 8120639543)) (node (lf 6241820749) (lf 1126010965704917004) (lf 6241820749) (lf 6241820749)) (node (lf 3187075) (lf 1098987168515063878) (lf 3187075) (lf 3187075)) (lf 7527082315773431414812))) (node (node (node (lf 10330573028833030774792) (lf 7896125290236420390952) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1515697) (lf 141298384912422) (lf 1515697) (lf 1515697)) (node (lf 136905372803273) (lf 91264028819492) (lf 136905372803273) (lf 136905372803273)) (lf 3522881)) (node (node (lf 31338833174565) (lf 9371927868729675431980) (lf 31338833174565) (lf 31338833174565)) (node (lf 14765654221) (lf 1157559258209747018) (lf 14765654221) (lf 14765654221)) (node (lf 7986896947) (lf 91266713272358) (lf 7986896947) (lf 7986896947)) (lf 3211639)) (node (node (lf 3288702993) (lf 9372062984415078187066) (lf 3288702993) (lf 3288702993)) (node (lf 14564384967) (lf 135247849734152) (lf 14564384967) (lf 14564384967)) (node (lf 69827377979451) (lf 1044943972181000242) (lf 69827377979451) (lf 69827377979451)) (lf 8043699229632225706000)) (node (node (lf 67624059232299) (lf 141302814277644) (lf 67624059232299) (lf 67624059232299)) (node (lf 6376054863) (lf 747675608972312590) (lf 6376054863) (lf 6376054863)) (node (lf 3293453) (lf 134148204101714) (lf 3293453) (lf 3293453)) (lf 9371873816738053865500)))) (node (node (node (node (lf 1188989886728896521) (lf 8043708244528061857822) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 4094124085) (lf 1157516374034399258) (lf 4094124085) (lf 4094124085)) (node (lf 1810649) (lf 1044913185855520782) (lf 1810649) (lf 1810649)) (lf 3522845)) (node (node (lf 981886983952629915) (lf 7600842279266732589100) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 126458200129735) (lf 10805084210) (lf 126458200129735) (lf 126458200129735)) (node (lf 16846250187) (lf 135247849472036) (lf 16846250187) (lf 16846250187)) (lf 3457359)) (node (node (lf 1342130966965354539) (lf 9371909855430677545006) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 5436448841) (lf 141304022384748) (lf 5436448841) (lf 5436448841)) (node (lf 139104933028021) (lf 93463052173354) (lf 139104933028021) (lf 139104933028021)) (lf 3473791)) (node (node (lf 3959873587) (lf 9298276018015710412876) (lf 3959873587) (lf 3959873587)) (node (lf 16711885001) (lf 7248052236) (lf 16711885001) (lf 16711885001)) (node (lf 68727732084797) (lf 134148204101682) (lf 68727732084797) (lf 68727732084797)) (lf 7379481339386699038744))) (node (node (node (lf 113811198713999) (lf 6715398561528040243240) (lf 113811198713999) (lf 113811198713999)) (node (lf 4228341807) (lf 141298653020196) (lf 4228341807) (lf 4228341807)) (node (lf 1990887) (lf 747682206042079258) (lf 1990887) (lf 1990887)) (lf 3522857)) (node (node (lf 14966579343) (lf 7896044227642150830124) (lf 14966579343) (lf 14966579343)) (node (lf 50033081294923) (lf 141303619682354) (lf 50033081294923) (lf 50033081294923)) (node (lf 17114734823) (lf 1098989367538040868) (lf 17114734823) (lf 17114734823)) (lf 3408225)) (node (node (lf 33538124849165) (lf 9371927873127721943092) (lf 33538124849165) (lf 33538124849165)) (node (lf 63227757764691) (lf 108856349065224) (lf 63227757764691) (lf 63227757764691)) (node (lf 13798705064518622036022) (lf 9224263843047671382058) (lf 13798705064518622036022) (lf 13798705064518622036022)) (lf 9371648630159615164432)) (node (node (lf 65424633258023) (lf 8657338376) (lf 65424633258023) (lf 65424633258023)) (node (lf 122610245001371) (lf 108856349179916) (lf 122610245001371) (lf 122610245001371)) (node (lf 14093889002893308837950) (lf 137447141638212) (lf 14093889002893308837950) (lf 14093889002893308837950)) (lf 7527028272577902870556))) (node (node (node (lf 679963) (lf 8043618178033072422952) (lf 679963) (lf 679963)) (node (lf 17114325167) (lf 134151224066084) (lf 17114325167) (lf 17114325167)) (node (lf 66528037642313) (lf 84667898822682) (lf 66528037642313) (lf 66528037642313)) (lf 3522871)) (node (node (lf 30239724216359) (lf 7822347323339725979692) (lf 30239724216359) (lf 30239724216359)) (node (lf 42336231399437) (lf 108862456348742) (lf 42336231399437) (lf 42336231399437)) (node (lf 13577380161132188794928) (lf 1126035154961088548) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3195245)) (node (node (lf 96218744414351) (lf 7600977394952135344186) (lf 96218744414351) (lf 96218744414351)) (node (lf 12544200349672429731908) (lf 134148203626504) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 113643749955258445950812216) (lf 9224471008630530801706) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 9371720687753653223440)) (node (node (lf 8120639529) (lf 2416189452) (lf 8120639529) (lf 8120639529)) (node (lf 8389369885) (lf 135247849734156) (lf 8389369885) (lf 8389369885)) (node (lf 3350935) (lf 1044946171204354122) (lf 3350935) (lf 3350935)) (lf 7600896313666168111132))) (node (node (node (lf 2080612379) (lf 9371864816135868874792) (lf 2080612379) (lf 2080612379)) (node (lf 2105521) (lf 93461844148257) (lf 2105521) (lf 2105521)) (node (lf 9150666052579048063176) (lf 93463052107812) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3227973)) (node (node (lf 26940786647049) (lf 9372080991117006307372) (lf 26940786647049) (lf 26940786647049)) (node (lf 43435743043599) (lf 141302814277714) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577896691) (lf 891803990382641190) (lf 16577896691) (lf 16577896691)) (lf 3449251)) (node (node (lf 11879702701) (lf 8855401035659521736776) (lf 11879702701) (lf 11879702701)) (node (lf 1777753) (lf 765690004797243404) (lf 1777753) (lf 1777753)) (node (lf 68727731871803) (lf 1126008766681628722) (lf 68727731871803) (lf 68727731871803)) (lf 9372080975723843518480)) (node (node (lf 32439015923739) (lf 141303753916428) (lf 32439015923739) (lf 32439015923739)) (node (lf 6375989279) (lf 765690009226657806) (lf 6375989279) (lf 6375989279)) (node (lf 3293455) (lf 1126034055449444434) (lf 3293455) (lf 3293455)) (lf 9150566931048665137180)))) (node (node (node (node (lf 42334217707533) (lf 9371927861033094037534) (lf 42334217707533) (lf 42334217707533)) (node (lf 4094074925) (lf 84671052791834) (lf 4094074925) (lf 4094074925)) (node (lf 1777873) (lf 1125977980356149262) (lf 1777873) (lf 1777873)) (lf 3522847)) (node (node (lf 33537051025421) (lf 7527082324569524437036) (lf 33537051025421) (lf 33537051025421)) (node (lf 48933166964805) (lf 141300532297778) (lf 48933166964805) (lf 48933166964805)) (node (lf 68726792478765) (lf 5503483940) (lf 68726792478765) (lf 68726792478765)) (lf 3391829)) (node (node (lf 128654538801323) (lf 7600896326860307644468) (lf 128654538801323) (lf 128654538801323)) (node (lf 5436416017) (lf 3355541512) (lf 5436416017) (lf 5436416017)) (node (lf 9298276040563618513108) (lf 1044928579018047530) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 6346364587667236257808)) (node (node (lf 1482805) (lf 9150666044325327929434) (lf 1482805) (lf 1482805)) (node (lf 67626206978131) (lf 91262820859916) (lf 67626206978131) (lf 67626206978131)) (node (lf 68727329366077) (lf 1126034055449444402) (lf 68727329366077) (lf 68727329366077)) (lf 7822230218754297856024))) (node (node (node (lf 113261375783055) (lf 7379508369780556333096) (lf 113261375783055) (lf 113261375783055)) (node (lf 4228309023) (lf 17247387684) (lf 4228309023) (lf 4228309023)) (node (lf 16376463589) (lf 765696604551594010) (lf 16376463589) (lf 16376463589)) (lf 3309867)) (node (node (lf 270365) (lf 8855337969871575646252) (lf 270365) (lf 270365)) (node (lf 1486246156383649867) (lf 108862456250436) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 16174932143) (lf 7248429092) (lf 16174932143) (lf 16174932143)) (lf 3539297)) (node (node (lf 11812577450) (lf 9371783759039157452854) (lf 11812577450) (lf 11812577450)) (node (lf 7718215763) (lf 135247849357320) (lf 7718215763) (lf 7718215763)) (node (lf 136905775308983) (lf 1044928579018309674) (lf 136905775308983) (lf 136905775308983)) (lf 6641584550441164013584)) (node (node (lf 12416639143) (lf 17247387656) (lf 12416639143) (lf 12416639143)) (node (lf 1126021967399051418) (lf 7248166924) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 1056895) (lf 909835983628353606) (lf 1056895) (lf 1056895)) (lf 6862963500321660567580))) (node (node (node (lf 116560313417880) (lf 7527172394363048755240) (lf 116560313417880) (lf 116560313417880)) (node (lf 96718788214909369626001440) (lf 141304022384676) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1621361844068098120) (lf 84669643767834) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3506491)) (node (node (lf 161631833538599) (lf 9371900847131911159852) (lf 161631833538599) (lf 161631833538599)) (node (lf 59928820162573) (lf 1157552660871446598) (lf 59928820162573) (lf 59928820162573)) (node (lf 1153054011328954544) (lf 765703203366191142) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3285391)) (node (node (lf 11745419407) (lf 9150512904345811009594) (lf 11745419407) (lf 11745419407)) (node (lf 1761367) (lf 135247849619464) (lf 1761367) (lf 1761367)) (node (lf 9445854497302812360920) (lf 5503483954) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 7896017190651223769104)) (node (node (lf 12416622761) (lf 10804936716) (lf 12416622761) (lf 12416622761)) (node (lf 16980353237) (lf 693632413443768334) (lf 16980353237) (lf 16980353237)) (node (lf 3547567) (lf 1126010965704982602) (lf 3547567) (lf 3547567)) (lf 9297996768450533867548))) (node (node (node (lf 6107144219) (lf 8855401018067335692328) (lf 6107144219) (lf 6107144219)) (node (lf 1459212463857270853) (lf 1157533967294447658) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 9150666052579047833768) (lf 1044928579017981988) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3162439)) (node (node (lf 89464347826477860678582280) (lf 6863008546213539004462) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 114912858300559) (lf 134149076582482) (lf 114912858300559) (lf 114912858300559)) (node (lf 2007157) (lf 909818389697478694) (lf 2007157) (lf 2007157)) (lf 3187075)) (node (node (lf 11879686313) (lf 9372026963314640552008) (lf 11879686313) (lf 11879686313)) (node (lf 5973401625) (lf 78072573444108) (lf 5973401625) (lf 5973401625)) (node (lf 69827243499579) (lf 1098989367538040882) (lf 69827243499579) (lf 69827243499579)) (lf 8043492068447412797464)) (node (node (lf 94905178124558541550665754) (lf 78068681285646) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17114587355) (lf 78070828908558) (lf 17114587355) (lf 17114587355)) (node (lf 3490065) (lf 9224480056511715786868) (lf 3490065) (lf 3490065)) (lf 7379454321087469649950)))) (node (node (node (node (lf 1207006484530167821) (lf 7379472340983537303592) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 8389107757) (lf 88521021472794) (lf 8389107757) (lf 8389107757)) (node (lf 1712289) (lf 84666959036442) (lf 1712289) (lf 1712289)) (lf 3260709)) (node (node (lf 12684861595) (lf 8043591158634331406380) (lf 12684861595) (lf 12684861595)) (node (lf 57729259986953) (lf 141300800766002) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129722466349) (lf 909835981346619428) (lf 62129722466349) (lf 62129722466349)) (lf 3424599)) (node (node (lf 26941055131685) (lf 7822320306140008218676) (lf 26941055131685) (lf 26941055131685)) (node (lf 16174948559) (lf 78070828613640) (lf 16174948559) (lf 16174948559)) (node (lf 69827109511283) (lf 1125993373518676010) (lf 69827109511283) (lf 69827109511283)) (lf 7895891089861657165840)) (node (node (lf 11363716799950966136882) (lf 9298276037806919712880) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 67626341195803) (lf 1044926379994693644) (lf 67626341195803) (lf 67626341195803)) (node (lf 9445872513900345000124) (lf 111056177938500) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 7822338305145354944536))) (node (node (node (lf 82209907429036952849072140) (lf 6863008542915004121128) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8523341855) (lf 5503221793) (lf 8523341855) (lf 8523341855)) (node (lf 15638257831) (lf 909811792090644506) (lf 15638257831) (lf 15638257831)) (lf 3326259)) (node (node (lf 1319069) (lf 7600977387255553949740) (lf 1319069) (lf 1319069)) (node (lf 1053962173398221003) (lf 17247649860) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1144046262452797646) (lf 1099005860212703268) (lf 1144046262452797646) (lf 1144046262452797646)) (lf 3260771)) (node (node (lf 1433647) (lf 9371873831031705026614) (lf 1433647) (lf 1433647)) (node (lf 7718264915) (lf 93461844148232) (lf 7718264915) (lf 7718264915)) (node (lf 9372063017957968232630) (lf 1125993373518938154) (lf 9372063017957968232630) (lf 9372063017957968232630)) (lf 8855193839290336739344)) (node (node (lf 1107989974287311014) (lf 141300800765960) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 6241869909) (lf 5503483916) (lf 6241869909) (lf 6241869909)) (node (lf 2105599) (lf 1098987168514850886) (lf 2105599) (lf 2105599)) (lf 9371720694350722990108))) (node (node (node (lf 14362787992) (lf 8043681228427855724584) (lf 14362787992) (lf 14362787992)) (node (lf 1548473) (lf 91270270042150) (lf 1548473) (lf 1548473)) (node (lf 136905372803301) (lf 1125984577426128922) (lf 136905372803301) (lf 136905372803301)) (lf 3408193)) (node (node (lf 126456052383911) (lf 9298122878036193493036) (lf 126456052383911) (lf 126456052383911)) (node (lf 120960239378634) (lf 1157562556476244038) (lf 120960239378634) (lf 120960239378634)) (node (lf 7852679251) (lf 891803990382493734) (lf 7852679251) (lf 7852679251)) (lf 3506545)) (node (node (lf 3288719401) (lf 9298140900131284402234) (lf 3288719401) (lf 3288719401)) (node (lf 52232641470535) (lf 111056177938440) (lf 52232641470535) (lf 52232641470535)) (node (lf 9445854496202495295672) (lf 135247849619506) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 7600896307069098344464)) (node (node (lf 16711622809) (lf 141300532297740) (lf 16711622809) (lf 16711622809)) (node (lf 6376087639) (lf 891790796242845710) (lf 6376087639) (lf 6376087639)) (node (lf 3293449) (lf 127550597431378) (lf 3293449) (lf 3293449)) (lf 7896125283639350624284))) (node (node (node (lf 50031738740763) (lf 9371927866530652176424) (lf 50031738740763) (lf 50031738740763)) (node (lf 1630279) (lf 93467146076202) (lf 1630279) (lf 1630279)) (node (lf 7315742795) (lf 1125993373518610468) (lf 7315742795) (lf 7315742795)) (lf 3293511)) (node (node (lf 1044936280432255142) (lf 7527109347266800336942) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 122609439694991) (lf 141304022384722) (lf 122609439694991) (lf 122609439694991)) (node (lf 66528305913909) (lf 1044926379995054118) (lf 66528305913909) (lf 66528305913909)) (lf 3391869)) (node (node (lf 16174686377) (lf 8043744298613848326220) (lf 16174686377) (lf 16174686377)) (node (lf 8120901705) (lf 84667898478604) (lf 8120901705) (lf 8120901705)) (node (lf 9372081034555501134042) (lf 7248429106) (lf 9372081034555501134042) (lf 9372081034555501134042)) (lf 7822176175558769311768)) (node (node (lf 105015911211163) (lf 78070828769294) (lf 105015911211163) (lf 105015911211163)) (node (lf 14966972575) (lf 1107963581577969678) (lf 14966972575) (lf 14966972575)) (lf 3424537) (lf 7600896314765679738910))))) (node (node (node (node (node (lf 40133852274697) (lf 9371783745845017919518) (lf 40133852274697) (lf 40133852274697)) (node (lf 1126004373065261226) (lf 141296774512654) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 1827025) (lf 909805195557945358) (lf 1827025) (lf 1827025)) (lf 3440925)) (node (node (lf 120409073901723) (lf 6862972516317008347180) (lf 120409073901723) (lf 120409073901723)) (node (lf 179226167328839) (lf 1157560355573907498) (lf 179226167328839) (lf 179226167328839)) (node (lf 2056427) (lf 127550328553508) (lf 2056427) (lf 2056427)) (lf 3293515)) (node (node (lf 58827026571307) (lf 7896125293534955274286) (lf 58827026571307) (lf 58827026571307)) (node (lf 5436465229) (lf 134151224066156) (lf 5436465229) (lf 5436465229)) (node (lf 139104664576213) (lf 9076843010646034153510) (lf 139104664576213) (lf 139104664576213)) (lf 3383707)) (node (node (lf 3959857203) (lf 9371927886321861476428) (lf 3959857203) (lf 3959857203)) (node (lf 14564384921) (lf 108856349065228) (lf 14564384921) (lf 14564384921)) (node (lf 2072701) (lf 1099005860212703282) (lf 2072701) (lf 2072701)) (lf 7822194189957278826520))) (node (node (node (lf 1216014782356914191) (lf 8855211866882985787432) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 16980091053) (lf 1157562553523453978) (lf 16980091053) (lf 16980091053)) (node (lf 1925349) (lf 6272640667264605274138) (lf 1925349) (lf 1925349)) (lf 3227943)) (node (node (lf 10551960982613844549658) (lf 7527109346167288709164) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 118761216090310) (lf 141302814277682) (lf 118761216090310) (lf 118761216090310)) (node (lf 13429788191944845393964) (lf 111056177938468) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3539291)) (node (node (lf 33538124898317) (lf 9371864822732938641460) (lf 33538124898317) (lf 33538124898317)) (node (lf 16174948553) (lf 93461307228168) (lf 16174948553) (lf 16174948553)) (node (lf 69826975031351) (lf 891806190211219498) (lf 69826975031351) (lf 69826975031351)) (lf 6862891436130552741904)) (node (node (lf 31339772796967) (lf 141303753916449) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357961242) (lf 909820588183601164) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14093889002893577470046) (lf 134148203888708) (lf 14093889002893577470046) (lf 14093889002893577470046)) (lf 9297870667660967264284))) (node (node (node (lf 936845490254913678) (lf 7379535391378320605224) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 12819292335) (lf 141302814277668) (lf 12819292335) (lf 12819292335)) (node (lf 16577781927) (lf 1107970178647736346) (lf 16577781927) (lf 16577781927)) (lf 3522869)) (node (node (lf 160532187643941) (lf 9150503889449974857772) (lf 160532187643941) (lf 160532187643941)) (node (lf 44535388921925) (lf 141303753916484) (lf 44535388921925) (lf 44535388921925)) (node (lf 1144042963649282222) (lf 137447141638180) (lf 1144042963649282222) (lf 1144042963649282222)) (lf 3309929)) (node (node (lf 11142112670088899641358) (lf 8043681238323460374586) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 64327135158341) (lf 5503336456) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528440393833) (lf 1107978974741233706) (lf 66528440393833) (lf 66528440393833)) (lf 7379472327789397770256)) (node (node (lf 3825639465) (lf 17247862792) (lf 3825639465) (lf 3825639465)) (node (lf 8389369941) (lf 127550328815628) (lf 8389369941) (lf 8389369941)) (node (lf 3219847) (lf 1126008766681940038) (lf 3219847) (lf 3219847)) (lf 7600869292068403839004))) (node (node (node (lf 10330573028833030774792) (lf 8043699242826365239336) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1515681) (lf 1157552658723962918) (lf 1515681) (lf 1515681)) (node (lf 136905372803241) (lf 91264968343588) (lf 136905372803241) (lf 136905372803241)) (lf 3547567)) (node (node (lf 22542605918217) (lf 9372026947921477763116) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695823) (lf 1157560357721391178) (lf 1695823) (lf 1695823)) (node (lf 8255332435) (lf 1098969576328544294) (lf 8255332435) (lf 8255332435)) (lf 3252619)) (node (node (lf 3288670225) (lf 8855355999663247949896) (lf 3288670225) (lf 3288670225)) (node (lf 16577667287) (lf 137447141425160) (lf 16577667287) (lf 16577667287)) (node (lf 68727732068443) (lf 108858899480626) (lf 68727732068443) (lf 68727732068443)) (lf 9371864802941729341456)) (node (node (lf 67624059232283) (lf 7248027660) (lf 67624059232283) (lf 67624059232283)) (node (lf 8523604055) (lf 9076545759876487626766) (lf 8523604055) (lf 8523604055)) (node (lf 3326221) (lf 135247849947218) (lf 3326221) (lf 3326221)) (lf 8043735265026314502172)))) (node (node (node (node (lf 1188989886728962057) (lf 8855419026968287068190) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 4094124077) (lf 1157518573057687578) (lf 4094124077) (lf 4094124077)) (node (lf 1810641) (lf 78072574001166) (lf 1810641) (lf 1810641)) (lf 3359007)) (node (node (lf 119859250954395) (lf 7822203208151649861676) (lf 119859250954395) (lf 119859250954395)) (node (lf 126458200178887) (lf 108856349179937) (lf 126458200178887) (lf 126458200178887)) (node (lf 16846250155) (lf 137447141163044) (lf 16846250155) (lf 16846250155)) (lf 3162451)) (node (node (lf 1342130966965370923) (lf 9372062977818008420398) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 7583965261) (lf 1157562559563251828) (lf 7583965261) (lf 7583965261)) (node (lf 136905641074869) (lf 891806189405749290) (lf 136905641074869) (lf 136905641074869)) (lf 3506559)) (node (node (lf 7717969971) (lf 9372081008709192351820) (lf 7717969971) (lf 7717969971)) (node (lf 16711884953) (lf 134148203511820) (lf 16711884953) (lf 16711884953)) (node (lf 68727732019293) (lf 135247849947186) (lf 68727732019293) (lf 68727732019293)) (lf 7527055291976643887128))) (node (node (node (lf 113811198828687) (lf 7379481348182792060968) (lf 113811198828687) (lf 113811198828687)) (node (lf 4228341791) (lf 3355738145) (lf 4228341791) (lf 4228341791)) (node (lf 1990891) (lf 747682207786909722) (lf 1990891) (lf 1990891)) (lf 3162411)) (node (node (lf 8191210140627843104910) (lf 8043618180232095678508) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 58829174317131) (lf 141303753916466) (lf 58829174317131) (lf 58829174317131)) (node (lf 16175128783) (lf 1107996566926999588) (lf 16175128783) (lf 16175128783)) (lf 3440993)) (node (node (lf 59926403915789) (lf 8043618185729653817398) (lf 59926403915789) (lf 59926403915789)) (node (lf 5839167571) (lf 5503221768) (lf 5839167571) (lf 5839167571)) (node (lf 13798732086116386258998) (lf 909820588720734250) (lf 13798732086116386258998) (lf 13798732086116386258998)) (lf 6862900443329807499280)) (node (node (lf 65425170161703) (lf 3355713544) (lf 65425170161703) (lf 65425170161703)) (node (lf 138003407790235) (lf 111055640870924) (lf 138003407790235) (lf 138003407790235)) (node (lf 17114816759) (lf 1108019656671526980) (lf 17114816759) (lf 17114816759)) (lf 7600815248872875294748))) (node (node (node (lf 679987) (lf 8855274917277769089064) (lf 679987) (lf 679987)) (node (lf 516153) (lf 141303619682340) (lf 516153) (lf 516153)) (node (lf 66528037642281) (lf 891797394118197274) (lf 66528037642281) (lf 66528037642281)) (lf 3359035)) (node (node (lf 1324087980348211239) (lf 7896134299634698403884) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 59929625469003) (lf 108860308865094) (lf 59929625469003) (lf 59929625469003)) (node (lf 13577380161131920359472) (lf 765703199473877030) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3244397)) (node (node (lf 11745452199) (lf 7896125300132025040954) (lf 11745452199) (lf 11745452199)) (node (lf 12544308438262711230546) (lf 135247849472008) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 113643749955258445145505848) (lf 9224480015829785559082) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 6641611572038928285712)) (node (node (lf 8120639513) (lf 17247272972) (lf 8120639513) (lf 8120639513)) (node (lf 14832853197) (lf 137447141425164) (lf 14832853197) (lf 14832853197)) (node (lf 3449251) (lf 111057922834506) (lf 3449251) (lf 3449251)) (lf 8043618171436002656284))) (node (node (node (lf 32437673631771) (lf 8043708250025619996712) (lf 32437673631771) (lf 32437673631771)) (node (lf 2105505) (lf 93469293297706) (lf 2105505) (lf 2105505)) (node (lf 9150666052579048063144) (lf 891806189405683748) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3260741)) (node (node (lf 57727649128485) (lf 7527082325669036064814) (lf 57727649128485) (lf 57727649128485)) (node (lf 52232104534031) (lf 10805411922) (lf 52232104534031) (lf 52232104534031)) (node (lf 16846332147) (lf 91264968589350) (lf 16846332147) (lf 16846332147)) (lf 3473785)) (node (node (lf 11879702697) (lf 9150548940839411433544) (lf 11879702697) (lf 11879702697)) (node (lf 5973401685) (lf 78068681129996) (lf 5973401685) (lf 5973401685)) (node (lf 69827243696219) (lf 111056177938482) (lf 69827243696219) (lf 69827243696219)) (lf 6862891440528599253016)) (node (node (lf 67623924949035) (lf 141304022384652) (lf 67623924949035) (lf 67623924949035)) (node (lf 8523603999) (lf 78069889384462) (lf 8523603999) (lf 8523603999)) (node (lf 3326223) (lf 1126035154961088594) (lf 3326223) (lf 3326223)) (lf 9298140883638609985564)))) (node (node (node (node (lf 42334217805837) (lf 9298239963929923944478) (lf 42334217805837) (lf 42334217805837)) (node (lf 4094074909) (lf 141297579343898) (lf 4094074909) (lf 4094074909)) (node (lf 2105561) (lf 1125977980356362254) (lf 2105561) (lf 2105561)) (lf 3178789)) (node (node (lf 10478164998020239958042) (lf 7600869300864496861228) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 57729259987013) (lf 111055640870945) (lf 57729259987013) (lf 57729259987013)) (node (lf 59930564993069) (lf 7248314404) (lf 59930564993069) (lf 59930564993069)) (lf 3424597)) (node (node (lf 128655344107691) (lf 8043618184630142189620) (lf 128655344107691) (lf 128655344107691)) (node (lf 7583965201) (lf 4563501064) (lf 7583965201) (lf 7583965201)) (node (lf 9298276040563618513076) (lf 93465736527914) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 6420151563962208682000)) (node (node (lf 33538661834789) (lf 9298239996915272777818) (lf 33538661834789) (lf 33538661834789)) (node (lf 51133398212635) (lf 91264028819468) (lf 51133398212635) (lf 51133398212635)) (node (lf 114852675792889672658288700) (lf 1126035154961088562) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 8043618169236979400728))) (node (node (node (lf 113261375897743) (lf 7600869298665473605672) (lf 113261375897743) (lf 113261375897743)) (node (lf 8523341879) (lf 4563697697) (lf 8523341879) (lf 8523341879)) (node (lf 1908967) (lf 765696606296424474) (lf 1908967) (lf 1908967)) (lf 3326251)) (node (node (lf 270361) (lf 9150485875051465343020) (lf 270361) (lf 270361)) (node (lf 1486246157188956235) (lf 141300800766020) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 17114685647) (lf 134148203888676) (lf 17114685647) (lf 17114685647)) (lf 3162467)) (node (node (lf 103365905588394) (lf 8855337975369133785142) (lf 103365905588394) (lf 103365905588394)) (node (lf 63228026216531) (lf 91262820859912) (lf 63228026216531) (lf 63228026216531)) (node (lf 140204310192311) (lf 93465736790058) (lf 140204310192311) (lf 140204310192311)) (lf 7379454313390888255504)) (node (node (lf 16577405111) (lf 10805084168) (lf 16577405111) (lf 16577405111)) (node (lf 9224371956933029609626) (lf 134148203626508) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056893) (lf 9224281872839343685702) (lf 1056893) (lf 1056893)) (lf 7379472334386467536924))) (node (node (node (lf 12215107736) (lf 7600959370658021179432) (lf 12215107736) (lf 12215107736)) (node (lf 1564849) (lf 765703206922960934) (lf 1564849) (lf 1564849)) (node (lf 1621361844068098088) (lf 1098962979259039770) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3522875)) (node (node (lf 100617059377319) (lf 8043744281021662281772) (lf 100617059377319) (lf 100617059377319)) (node (lf 51132458639373) (lf 141300532609094) (lf 51132458639373) (lf 51132458639373)) (node (lf 1990771) (lf 9076563787469136674854) (lf 1990771) (lf 1990771)) (lf 3408241)) (node (node (lf 7010555477762724118670) (lf 8043735281518988918842) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 48934106587207) (lf 108857154650120) (lf 48934106587207) (lf 48934106587207)) (node (lf 9445854497302812360888) (lf 127550328700978) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 8043591143241168617488)) (node (node (lf 16711622837) (lf 8657453068) (lf 16711622837) (lf 16711622837)) (node (lf 16980353229) (lf 765690004797423630) (lf 16980353229) (lf 16980353229)) (node (lf 3383707) (lf 9076843030437243453514) (lf 3383707) (lf 3383707)) (lf 9371783744745506291740))) (node (node (node (lf 50031738724379) (lf 9150548923247225389096) (lf 50031738724379) (lf 50031738724379)) (node (lf 178125984563269) (lf 1157536166317735978) (lf 178125984563269) (lf 178125984563269)) (node (lf 9150666052578913616040) (lf 93465736462372) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3211591)) (node (node (lf 128104984289447) (lf 7896026214343152943150) (lf 128104984289447) (lf 128104984289447)) (node (lf 14027448519) (lf 141303619682386) (lf 14027448519) (lf 14027448519)) (node (lf 68727329415253) (lf 909818391442309158) (lf 68727329415253) (lf 68727329415253)) (lf 3219847)) (node (node (lf 11879686289) (lf 9372062992111659581512) (lf 11879686289) (lf 11879686289)) (node (lf 5973385289) (lf 84664811470860) (lf 5973385289) (lf 5973385289)) (node (lf 114248065300118170422165562) (lf 1107996566926999602) (lf 114248065300118170422165562) (lf 114248065300118170422165562)) (lf 6420223625954293252120)) (node (node (lf 94905178124558541550600218) (lf 78073983025166) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14967070879) (lf 1044913185855258638) (lf 14967070879) (lf 14967070879)) (lf 3522833) (lf 7527046288075924013086)))) (node (node (node (node (lf 1171471) (lf 7527046293573482151976) (lf 1171471) (lf 1171471)) (node (lf 8389107741) (lf 84671053053978) (lf 8389107741) (lf 8389107741)) (node (lf 9445732885817342951584) (lf 891797393312612378) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3309861)) (node (node (lf 14832345243) (lf 6863008545114027376684) (lf 14832345243) (lf 14832345243)) (node (lf 57729796874309) (lf 10805198898) (lf 57729796874309) (lf 57729796874309)) (node (lf 68726792233005) (lf 108857154650148) (lf 68726792233005) (lf 68726792233005)) (lf 3490135)) (node (node (lf 59926672416811) (lf 7896107282434980642868) (lf 59926672416811) (lf 59926672416811)) (node (lf 14027448465) (lf 747682203089190920) (lf 14027448465) (lf 14027448465)) (node (lf 69827109511255) (lf 93463991844906) (lf 69827109511255) (lf 69827109511255)) (lf 9371630615761105649680)) (node (node (lf 11363716797751741530148) (lf 9372081028500401651824) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 67626072694859) (lf 91266713174028) (lf 67626072694859) (lf 67626072694859)) (node (lf 1153060609606779068) (lf 111057922768964) (lf 1153060609606779068) (lf 1153060609606779068)) (lf 7896125281440327368728))) (node (node (node (lf 82209907429036952849072136) (lf 7379517376979811090472) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12819325111) (lf 10805198884) (lf 12819325111) (lf 12819325111)) (node (lf 2023655) (lf 84667898675226) (lf 2023655) (lf 2023655)) (lf 3391797)) (node (node (lf 1319065) (lf 7822338316140471222316) (lf 1319065) (lf 1319065)) (node (lf 128656686547147) (lf 127554154201156) (lf 128656686547147) (lf 128656686547147)) (node (lf 1144046262452797614) (lf 1108013059601661988) (lf 1144046262452797614) (lf 1144046262452797614)) (lf 3309923)) (node (node (lf 26941189349415) (lf 9371927874227233570870) (lf 26941189349415) (lf 26941189349415)) (node (lf 12470512453668972429395) (lf 93463991631880) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 9150697582724241866934) (lf 1044928579286925354) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 9371702673355143708688)) (node (node (lf 3825655861) (lf 5503197192) (lf 3825655861) (lf 3825655861)) (node (lf 6241869901) (lf 108857154650124) (lf 6241869901) (lf 6241869901)) (node (lf 2105597) (lf 1107994367903809606) (lf 2105597) (lf 2105597)) (lf 6715398554930970476572))) (node (node (node (lf 14362787998) (lf 9298059825442386935848) (lf 14362787998) (lf 14362787998)) (node (lf 1548465) (lf 141298384650278) (lf 1548465) (lf 1548465)) (node (lf 132506789388457) (lf 9224480007033692536858) (lf 132506789388457) (lf 132506789388457)) (lf 3440961)) (node (node (lf 126456052433063) (lf 9371909854331165917228) (lf 126456052433063) (lf 126456052433063)) (node (lf 13960323274) (lf 111059332120650) (lf 13960323274) (lf 13960323274)) (node (lf 7852679219) (lf 909818389160411174) (lf 7852679219) (lf 7852679219)) (lf 3539313)) (node (node (lf 3288719377) (lf 9371927876426256826426) (lf 3288719377) (lf 3288719377)) (node (lf 65427317907539) (lf 127550328815624) (lf 65427317907539) (lf 65427317907539)) (node (lf 2056315) (lf 137447141310514) (lf 2056315) (lf 2056315)) (lf 8043618164838932889616)) (node (node (lf 1531963) (lf 141300800765964) (lf 1531963) (lf 1531963)) (node (lf 6376087631) (lf 78070828793870) (lf 6376087631) (lf 6376087631)) (node (lf 3326217) (lf 1099005860212703314) (lf 3326217) (lf 3326217)) (lf 8043699236229295472668))) (node (node (node (lf 6107389979) (lf 9298239969427482083368) (lf 6107389979) (lf 6107389979)) (node (lf 47834058006599) (lf 141298653347882) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315742763) (lf 4563812388) (lf 7315742763) (lf 7315742763)) (lf 3342663)) (node (node (lf 1044936280432255142) (lf 8043618181331607306286) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 13893197967) (lf 141302814310504) (lf 13893197967) (lf 13893197967)) (node (lf 68727329169461) (lf 91266713534502) (lf 68727329169461) (lf 68727329169461)) (lf 3416479)) (node (node (lf 16174686353) (lf 9371909871923351961676) (lf 16174686353) (lf 16174686353)) (node (lf 5973286937) (lf 84669643309068) (lf 5973286937) (lf 5973286937)) (node (lf 9372081034555501134010) (lf 134148203888690) (lf 9372081034555501134010) (lf 9372081034555501134010)) (lf 7895963151853741735960)) (node (node (lf 138001528610987) (lf 88520216166414) (lf 138001528610987) (lf 138001528610987)) (node (lf 778273) (lf 1125977980355887118) (lf 778273) (lf 778273)) (lf 3473689) (lf 8043618172535514284062))))) (node (node (node (node (node (lf 40134926016521) (lf 7896125284738862252062) (lf 40134926016521) (lf 40134926016521)) (node (lf 1126004373065261210) (lf 1157560353694859278) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 2105567) (lf 909805197302775822) (lf 2105567) (lf 2105567)) (lf 3473693)) (node (node (lf 102265185861787) (lf 7379481350381815316524) (lf 102265185861787) (lf 102265185861787)) (node (lf 117661570236615) (lf 1157562554597195818) (lf 117661570236615) (lf 117661570236615)) (node (lf 1925323) (lf 7248166948) (lf 1925323) (lf 1925323)) (lf 3342667)) (node (node (lf 1342104577880981547) (lf 9371864819434403758126) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 5436465225) (lf 141303619682412) (lf 5436465225) (lf 5436465225)) (node (lf 139104933028069) (lf 1125991174495895590) (lf 139104933028069) (lf 139104933028069)) (lf 3408255)) (node (node (lf 63225878454323) (lf 9298239989218691383372) (lf 63225878454323) (lf 63225878454323)) (node (lf 14564368585) (lf 111055640756236) (lf 14564368585) (lf 14564368585)) (node (lf 68727732084845) (lf 1108013059601662002) (lf 68727732084845) (lf 68727732084845)) (lf 7895981166252251250712))) (node (node (node (lf 1216014783430656015) (lf 9371720700947792756776) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 16980091037) (lf 91262015537185) (lf 16980091037) (lf 16980091037)) (node (lf 1990885) (lf 747682203894595610) (lf 1990885) (lf 1990885)) (lf 3309863)) (node (node (lf 10671579279) (lf 7600896322462261133356) (lf 10671579279) (lf 10671579279)) (node (lf 127557846040777) (lf 10805411890) (lf 127557846040777) (lf 127557846040777)) (node (lf 17114734827) (lf 1044946171204288548) (lf 17114734827) (lf 17114734827)) (lf 3318163)) (node (node (lf 59927477723179) (lf 8043708256622689763380) (lf 59927477723179) (lf 59927477723179)) (node (lf 14027399313) (lf 3355738120) (lf 14027399313) (lf 14027399313)) (node (lf 13798732086666477846614) (lf 891806191956049962) (lf 13798732086666477846614) (lf 13798732086666477846614)) (lf 7379400270195359711248)) (node (node (lf 65424767508519) (lf 137449759055994) (lf 65424767508519) (lf 65424767508519)) (node (lf 104576584825608357357895706) (lf 93463991631884) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 115457138711704186634616894) (lf 135247849734212) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 9371657643955939688476))) (node (node (node (lf 114361021759633) (lf 7527109343968265453608) (lf 114361021759633) (lf 114361021759633)) (node (lf 17114325175) (lf 7248052257) (lf 17114325175) (lf 17114325175)) (node (lf 15503777959) (lf 1125984577425653786) (lf 15503777959) (lf 15503777959)) (lf 3359031)) (node (node (lf 160532187676709) (lf 9298077842039919706156) (lf 160532187676709) (lf 160532187676709)) (node (lf 59928820162635) (lf 141304022384708) (lf 59928820162635) (lf 59928820162635)) (node (lf 1974385) (lf 1108019656671526948) (lf 1974385) (lf 1974385)) (lf 3342697)) (node (node (lf 97318524510375) (lf 8855337977568157040698) (lf 97318524510375) (lf 97318524510375)) (node (lf 64327403610181) (lf 127550328553480) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528440295513) (lf 1125993373519151146) (lf 66528440295513) (lf 66528440295513)) (lf 7527046280379342618640)) (node (node (lf 3825639449) (lf 141303753916424) (lf 3825639449) (lf 3825639449)) (node (lf 6241820701) (lf 7248429068) (lf 6241820701) (lf 6241820701)) (node (lf 3252619) (lf 9076897071433748742214) (lf 3252619) (lf 3252619)) (lf 8043591149838238384156))) (node (node (node (lf 1777817) (lf 8855355982071061905448) (lf 1777817) (lf 1777817)) (node (lf 2105529) (lf 141298385125414) (lf 2105529) (lf 2105529)) (node (lf 132506789159081) (lf 1107976775717404708) (lf 132506789159081) (lf 132506789159081)) (lf 3178821)) (node (node (lf 57727112241189) (lf 9298276000423524368428) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535523139655) (lf 1157562556744679498) (lf 44535523139655) (lf 44535523139655)) (node (lf 8255332403) (lf 1107976775717503014) (lf 8255332403) (lf 8255332403)) (lf 3375481)) (node (node (lf 7583703081) (lf 9150503904843137646664) (lf 7583703081) (lf 7583703081)) (node (lf 16577650887) (lf 1108013059601661960) (lf 16577650887) (lf 16577650887)) (node (lf 68727732068411) (lf 1098987168514752562) (lf 68727732068411) (lf 68727732068411)) (lf 8043708236831480463376)) (node (node (lf 67624193450027) (lf 17247862796) (lf 67624193450027) (lf 67624193450027)) (node (lf 6376054815) (lf 765690005334343694) (lf 6376054815) (lf 6376054815)) (node (lf 3211535) (lf 137447141638226) (lf 3211535) (lf 3211535)) (lf 8043744272225569259548)))) (node (node (node (node (lf 24740957921293) (lf 9150566932148176764958) (lf 24740957921293) (lf 24740957921293)) (node (lf 4094124061) (lf 84665751052314) (lf 4094124061) (lf 4094124061)) (node (lf 2105565) (lf 1098956382189273102) (lf 2105565) (lf 2105565)) (lf 3408159)) (node (node (lf 119859250970779) (lf 9371729710346070769708) (lf 119859250970779) (lf 119859250970779)) (node (lf 1646665) (lf 108862456250418) (lf 1646665) (lf 1646665)) (node (lf 15772246187) (lf 108856349327396) (lf 15772246187) (lf 15772246187)) (lf 3277139)) (node (node (lf 129205167038635) (lf 9371765743541136310324) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436448785) (lf 1157562559697469558) (lf 5436448785) (lf 5436448785)) (node (lf 139104664461525) (lf 909820588183666730) (lf 139104664461525) (lf 139104664461525)) (lf 3539327)) (node (node (lf 7718002739) (lf 9372026969911710318676) (lf 7718002739) (lf 7718002739)) (node (lf 1794139) (lf 135247849357324) (lf 1794139) (lf 1794139)) (node (lf 68727732019261) (lf 137447141638194) (lf 68727732019261) (lf 68727732019261)) (lf 7379508360984463310872))) (node (node (node (lf 95668115996815) (lf 8043564134837543878696) (lf 95668115996815) (lf 95668115996815)) (node (lf 8523341883) (lf 10804936740) (lf 8523341883) (lf 8523341883)) (node (lf 133056612319460) (lf 9076545766473557393434) (lf 133056612319460) (lf 133056612319460)) (lf 3195179)) (node (node (lf 1318945) (lf 7527172396562072010796) (lf 1318945) (lf 1318945)) (node (lf 58829979623499) (lf 141304022384690) (lf 58829979623499) (lf 58829979623499)) (node (lf 17114734799) (lf 1126010965704917028) (lf 17114734799) (lf 17114734799)) (lf 3490145)) (node (node (lf 103365905588394) (lf 8855274924974350483510) (lf 103365905588394) (lf 103365905588394)) (node (lf 63228026200147) (lf 127550328438792) (lf 63228026200147) (lf 63228026200147)) (node (lf 140204444672215) (lf 909820590465564714) (lf 140204444672215) (lf 140204444672215)) (lf 8043492064049366286352)) (node (node (lf 93696104730989123407855654) (lf 10804936712) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1126021967399051466) (lf 5503336460) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 9445881521099733975230) (lf 1126035154961088580) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 8043537106642709839900))) (node (node (node (lf 1286297) (lf 9150422822457658785832) (lf 1286297) (lf 1286297)) (node (lf 516145) (lf 141303753916452) (lf 516145) (lf 516145)) (node (lf 62129453998121) (lf 909811792627712026) (lf 62129453998121) (lf 62129453998121)) (lf 3391803)) (node (node (lf 161631296618535) (lf 8043708252224643252268) (lf 161631296618535) (lf 161631296618535)) (node (lf 51132458688525) (lf 141300532396102) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175145169) (lf 7305676356389798494246) (lf 16175145169) (lf 16175145169)) (lf 3309933)) (node (node (lf 11745452175) (lf 9371864826031473524794) (lf 11745452175) (lf 11745452175)) (node (lf 12544308438262711230532) (lf 137447141163016) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 113643749955257345633878072) (lf 108856349327410) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 7379481334988652527632)) (node (node (lf 12416639145) (lf 141298653020172) (lf 12416639145) (lf 12416639145)) (node (lf 16980353243) (lf 1108013059601661964) (lf 16980353243) (lf 16980353243)) (node (lf 3482023) (lf 1098989367538106442) (lf 3482023) (lf 3482023)) (lf 8855274910680699322396))) (node (node (node (lf 50029859676187) (lf 9298086847040151207976) (lf 50029859676187) (lf 50029859676187)) (node (lf 9445588753034933305504) (lf 141298653085738) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8855486620552901755048) (lf 909820588183601188) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3293509)) (node (node (lf 31338833158153) (lf 8043591159733843034158) (lf 31338833158153) (lf 31338833158153)) (node (lf 12322848423588720590862) (lf 17247862866) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 16846348531) (lf 91266713419814) (lf 16846348531) (lf 16846348531)) (lf 3506553)) (node (node (lf 11879702673) (lf 8855419050058031251528) (lf 11879702673) (lf 11879702673)) (node (lf 5973401673) (lf 78070828613644) (lf 5973401673) (lf 5973401673)) (node (lf 69827243696187) (lf 1044946171204288562) (lf 69827243696187) (lf 69827243696187)) (lf 8043483061248158040088)) (node (node (lf 67623924949019) (lf 1157516373229092878) (lf 67623924949019) (lf 67623924949019)) (node (lf 14967070935) (lf 891790796242960398) (lf 14967070935) (lf 14967070935)) (node (lf 3440913) (lf 9224471042715391262824) (lf 3440913) (lf 3440913)) (lf 9371927859933582409756)))) (node (node (node (node (lf 1206988891270283277) (lf 6420241649148895789096) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 8389107765) (lf 1157536165243994138) (lf 8389107765) (lf 8389107765)) (node (lf 1777825) (lf 765696601867190298) (lf 1777825) (lf 1777825)) (lf 3195173)) (node (node (lf 85837127663781805736280076) (lf 7822230229749414133804) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 40136939708425) (lf 111061479538738) (lf 40136939708425) (lf 40136939708425)) (node (lf 68727060930637) (lf 135247849619492) (lf 68727060930637) (lf 68727060930637)) (lf 3490133)) (node (node (lf 128655344124075) (lf 9371783757939645825076) (lf 128655344124075) (lf 128655344124075)) (node (lf 14027448525) (lf 5503025160) (lf 14027448525) (lf 14027448525)) (node (lf 9150688575524852891828) (lf 1098971775351799850) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 6641512492847125954576)) (node (node (lf 64324987412517) (lf 9298276025712291807322) (lf 64324987412517) (lf 64324987412517)) (node (lf 67626206978075) (lf 909818389160312844) (lf 67626206978075) (lf 67626206978075)) (node (lf 114852675792889672121417788) (lf 108857154650180) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 7527172385566955733016))) (node (node (node (lf 1187857) (lf 7896017203845363302440) (lf 1187857) (lf 1187857)) (node (lf 4228243487) (lf 8657600548) (lf 4228243487) (lf 4228243487)) (node (lf 16577798375) (lf 84666959151130) (lf 16577798375) (lf 16577798375)) (lf 3359023)) (node (node (lf 270353) (lf 9298059827641410191404) (lf 270353) (lf 270353)) (node (lf 1486246157188972619) (lf 10805198916) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 15503843503) (lf 135247849734180) (lf 15503843503) (lf 15503843503)) (lf 3195235)) (node (node (lf 12617883818) (lf 9150485880549023481910) (lf 12617883818) (lf 12617883818)) (node (lf 6107619411) (lf 91264968343560) (lf 6107619411) (lf 6107619411)) (node (lf 9372063017957968363734) (lf 1098971775352061994) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 7895963147455695224848)) (node (node (lf 12819292327) (lf 8657600520) (lf 12819292327) (lf 12819292327)) (node (lf 1126020867820175514) (lf 135247849472012) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 1056889) (lf 1044943972181098566) (lf 1056889) (lf 1056889)) (lf 7527046286976412385308))) (node (node (node (lf 14362591384) (lf 7822320299542938452008) (lf 14362591384) (lf 14362591384)) (node (lf 1564833) (lf 1157518573862993958) (lf 1564833) (lf 1564833)) (node (lf 1621357445551554600) (lf 1107970178647998490) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3350935)) (node (node (lf 1035927981531660455) (lf 8855401020266358947884) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 59928551661581) (lf 1157559257941311558) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986913395) (lf 9224137740059081523238) (lf 7986913395) (lf 7986913395)) (lf 3457393)) (node (node (lf 1450033) (lf 8855419042361449857082) (lf 1450033) (lf 1450033)) (node (lf 65426915254355) (lf 108858899480584) (lf 65426915254355) (lf 65426915254355)) (node (lf 9445854497302812229816) (lf 7248314418) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 9371756716550672252944)) (node (node (lf 12416524441) (lf 10805084172) (lf 12416524441) (lf 12416524441)) (node (lf 14832738461) (lf 78068681310222) (lf 14832738461) (lf 14832738461)) (node (lf 3178761) (lf 1126010965705195594) (lf 3178761) (lf 3178761)) (lf 7600977378459460927516))) (node (node (node (lf 3959676955) (lf 8855419032465845207080) (lf 3959676955) (lf 3959676955)) (node (lf 178126521434181) (lf 93463991631905) (lf 178126521434181) (lf 178126521434181)) (node (lf 1925227) (lf 1098971775351734308) (lf 1925227) (lf 1925227)) (lf 3227975)) (node (node (lf 128105521160359) (lf 9150404811357684154414) (lf 128105521160359) (lf 128105521160359)) (node (lf 13893198023) (lf 135248588226642) (lf 13893198023) (lf 13893198023)) (node (lf 64329148440629) (lf 9076707902657212792870) (lf 64329148440629) (lf 64329148440629)) (lf 3244411)) (node (node (lf 16174686381) (lf 7896134317226884448332) (lf 16174686381) (lf 16174686381)) (node (lf 8120901717) (lf 765696601867108364) (lf 8120901717) (lf 8120901717)) (node (lf 140204713140459) (lf 1126010965704917042) (lf 140204713140459) (lf 140204713140459)) (lf 7379454317788934766616)) (node (node (lf 103916399583387) (lf 141296774037518) (lf 103916399583387) (lf 103916399583387)) (node (lf 14967038159) (lf 78072573739022) (lf 14967038159) (lf 14967038159)) (lf 3375385) (lf 7822194193255813709854)))) (node (node (node (node (lf 25840603766799) (lf 7600833269868454576168) (lf 25840603766799) (lf 25840603766799)) (node (lf 12685107373) (lf 141297579606042) (lf 12685107373) (lf 12685107373)) (node (lf 942187) (lf 84667898560538) (lf 942187) (lf 942187)) (lf 3326245)) (node (node (lf 990895282853224602) (lf 7600878308063751618604) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 57729259970569) (lf 17247649842) (lf 57729259970569) (lf 57729259970569)) (node (lf 13429788193594314408012) (lf 1098987168514752548) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3539287)) (node (node (lf 33538124898341) (lf 9371846808334429126708) (lf 33538124898341) (lf 33538124898341)) (node (lf 14027432137) (lf 84665750994952) (lf 14027432137) (lf 14027432137)) (node (lf 69827109511223) (lf 93465736675370) (lf 69827109511223) (lf 69827109511223)) (lf 6198808649475800924176)) (node (node (lf 11363716799950966136868) (lf 17247535137) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 50033349713947) (lf 1107976775717404684) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153060609204125884) (lf 1126010965704917060) (lf 1153060609204125884) (lf 1153060609204125884)) (lf 9371864807339775852568))) (node (node (node (lf 82209907429036952849055752) (lf 8855256902879259574312) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12819325103) (lf 8657715236) (lf 12819325103) (lf 12819325103)) (node (lf 1892551) (lf 1044919782925025306) (lf 1892551) (lf 1892551)) (lf 3424565)) (node (node (lf 1319057) (lf 7896125292435443646508) (lf 1319057) (lf 1319057)) (node (lf 128657491853515) (lf 141302814277700) (lf 128657491853515) (lf 128657491853515)) (node (lf 1080992568866095278) (lf 1126027458379579428) (lf 1080992568866095278) (lf 1080992568866095278)) (lf 3342691)) (node (node (lf 34637770743847) (lf 9150666024534118629430) (lf 34637770743847) (lf 34637770743847)) (node (lf 1744981) (lf 4563812360) (lf 1744981) (lf 1744981)) (node (lf 9372063017957162926262) (lf 9076843012845057409066) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 6420241635954756255760)) (node (node (lf 3825655849) (lf 10805198856) (lf 3825655849) (lf 3825655849)) (node (lf 8389369947) (lf 111056177938444) (lf 8389369947) (lf 8389369947)) (node (lf 2105593) (lf 1126008766681727046) (lf 2105593) (lf 2105593)) (lf 6862972507520915324956))) (node (node (node (lf 1253401) (lf 9371846801737359360040) (lf 1253401) (lf 1253401)) (node (lf 1548449) (lf 91264028819489) (lf 1548449) (lf 1548449)) (node (lf 136904835899593) (lf 765703198936973348) (lf 136904835899593) (lf 136904835899593)) (lf 3473729)) (node (node (lf 1384489) (lf 8855419034664868462636) (lf 1384489) (lf 1384489)) (node (lf 120960239378634) (lf 141300800831562) (lf 120960239378634) (lf 120960239378634)) (node (lf 8255365235) (lf 91264968441894) (lf 8255365235) (lf 8255365235)) (lf 3277173)) (node (node (lf 7583703087) (lf 9150666026733141884986) (lf 7583703087) (lf 7583703087)) (node (lf 65426781003847) (lf 7248429064) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827377979507) (lf 909835981346619442) (lf 69827377979507) (lf 69827377979507)) (lf 9371846788543219826704)) (node (node (lf 33539064487979) (lf 10805198860) (lf 33539064487979) (lf 33539064487979)) (node (lf 8523604059) (lf 78072573624334) (lf 8523604059) (lf 8523604059)) (node (lf 3178765) (lf 1108013059601662034) (lf 3178765) (lf 3178765)) (lf 9371864809538799108124))) (node (node (node (lf 102815008792731) (lf 9372026945722454507560) (lf 102815008792731) (lf 102815008792731)) (node (lf 1468220762757857351) (lf 1157552658992398378) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 8255266891) (lf 108856349179940) (lf 8255266891) (lf 8255266891)) (lf 3162443)) (node (node (lf 127555698294953) (lf 8855274920576303972398) (lf 127555698294953) (lf 127555698294953)) (node (lf 14966972615) (lf 1157559260223012968) (lf 14966972615) (lf 14966972615)) (node (lf 13724936103172250681396) (lf 1098969576328806438) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3441021)) (node (node (lf 32439284441139) (lf 8855419052257054507084) (lf 32439284441139) (lf 32439284441139)) (node (lf 8120901657) (lf 91262015537164) (lf 8120901657) (lf 8120901657)) (node (lf 9372081034554964132026) (lf 135247849734194) (lf 9372081034554964132026) (lf 9372081034554964132026)) (lf 9371702677753190219800)) (node (node (lf 138001528610971) (lf 78073983287310) (lf 138001528610971) (lf 138001528610971)) (node (lf 106390194915959185433296928) (lf 891790796243107854) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3490073) (lf 8855274911780210950174))))) (node (node (node (node (node (lf 40134926082057) (lf 9371864810638310735902) (lf 40134926082057) (lf 40134926082057)) (node (lf 9224227824150619963546) (lf 1157562552718147598) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1826977) (lf 9224281842053018107918) (lf 1826977) (lf 1826977)) (lf 3490077)) (node (node (lf 119857371906203) (lf 7527055302971760164908) (lf 119857371906203) (lf 119857371906203)) (node (lf 126457663258823) (lf 4563812385) (lf 126457663258823) (lf 126457663258823)) (node (lf 1925291) (lf 134148203626532) (lf 1925291) (lf 1925291)) (lf 3359055)) (node (node (lf 1342130966160048171) (lf 9150548926545760272430) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 5436465169) (lf 141303753916524) (lf 5436465169) (lf 5436465169)) (node (lf 139104933028053) (lf 9224480013630762303526) (lf 139104933028053) (lf 139104933028053)) (lf 3441023)) (node (node (lf 7717953587) (lf 9372026965513663807564) (lf 7717953587) (lf 7717953587)) (node (lf 16711885013) (lf 5503221772) (lf 16711885013) (lf 16711885013)) (node (lf 68727732084829) (lf 1126027458379579442) (lf 68727732084829) (lf 68727732084829)) (lf 9371720692151699734552))) (node (node (node (lf 1216014783430770703) (lf 6641611585233067819048) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 4228341815) (lf 93461307228193) (lf 4228341815) (lf 4228341815)) (node (lf 1925351) (lf 7305658335394219212826) (lf 1925351) (lf 1925351)) (lf 3326247)) (node (node (lf 122606218076303) (lf 7822257251347178405932) (lf 122606218076303) (lf 122606218076303)) (node (lf 1663051) (lf 17247862834) (lf 1663051) (lf 1663051)) (node (lf 16175161551) (lf 111057922768932) (lf 16175161551) (lf 16175161551)) (lf 3375457)) (node (node (lf 59926403964941) (lf 9371873829932193398836) (lf 59926403964941) (lf 59926403964941)) (node (lf 50033618231379) (lf 4563697672) (lf 50033618231379) (lf 50033618231379)) (node (lf 13798732086666477846582) (lf 9002902914162754109482) (lf 13798732086666477846582) (lf 13798732086666477846582)) (lf 8043483056850111528976)) (node (node (lf 34638307680295) (lf 2416189448) (lf 34638307680295) (lf 34638307680295)) (node (lf 121510733373595) (lf 4563812364) (lf 121510733373595) (lf 121510733373595)) (node (lf 14093889002893577273406) (lf 137447141425220) (lf 14093889002893577273406) (lf 14093889002893577273406)) (lf 6346436651858344083484))) (node (node (node (lf 417819) (lf 7600896320263237877800) (lf 417819) (lf 417819)) (node (lf 12819226783) (lf 17247862820) (lf 12819226783) (lf 12819226783)) (node (lf 1908841) (lf 891797393312874522) (lf 1908841) (lf 1908841)) (lf 3424567)) (node (node (lf 1368103) (lf 9371864818334892130348) (lf 1368103) (lf 1368103)) (node (lf 59928551710789) (lf 108857154650145) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722695729) (lf 1126034055449444388) (lf 62129722695729) (lf 62129722695729)) (lf 3178861)) (node (node (lf 11879702695) (lf 9150485882748046737466) (lf 11879702695) (lf 11879702695)) (node (lf 64327672045637) (lf 7248166920) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528440295481) (lf 9076897056040585953322) (lf 66528440295481) (lf 66528440295481)) (lf 7895981161854204739600)) (node (node (lf 3825541145) (lf 141297579147276) (lf 3825541145) (lf 3825541145)) (node (lf 6241755165) (lf 134148203888652) (lf 6241755165) (lf 6241755165)) (node (lf 3318163) (lf 9224471024023693590598) (lf 3318163) (lf 3318163)) (lf 7527109337371195686940))) (node (node (node (lf 1269787) (lf 9298077839840896450600) (lf 1269787) (lf 1269787)) (node (lf 1450145) (lf 1157560355305472038) (lf 1450145) (lf 1450145)) (node (lf 136904835670185) (lf 93461844148260) (lf 136904835670185) (lf 136904835670185)) (lf 3195205)) (node (node (lf 57727112241161) (lf 9372062976718496792620) (lf 57727112241161) (lf 57727112241161)) (node (lf 52232104534087) (lf 127554154201170) (lf 52232104534087) (lf 52232104534087)) (node (lf 7718199347) (lf 1125991174495420454) (lf 7718199347) (lf 7718199347)) (lf 3424633)) (node (node (lf 7583703057) (lf 9298086864632337252424) (lf 7583703057) (lf 7583703057)) (node (lf 1108007568621101254) (lf 78067741605900) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 68727732002875) (lf 1107994367903711282) (lf 68727732002875) (lf 68727732002875)) (lf 9372026932528314974224)) (node (node (lf 67624193450011) (lf 141303619682316) (lf 67624193450011) (lf 67624193450011)) (node (lf 8523604047) (lf 765690007481827342) (lf 8523604047) (lf 8523604047)) (node (lf 3244303) (lf 1108019656671526994) (lf 3244303) (lf 3244303)) (lf 8855419025868775440412)))) (node (node (node (node (lf 42333143965709) (lf 9298140884738121613342) (lf 42333143965709) (lf 42333143965709)) (node (lf 8389107771) (lf 88521021210650) (lf 8389107771) (lf 8389107771)) (node (lf 1810593) (lf 1107963581578231822) (lf 1810593) (lf 1810593)) (lf 3490079)) (node (node (lf 1286173) (lf 6862999537914772619308) (lf 1286173) (lf 1286173)) (node (lf 44535120453701) (lf 108860308766770) (lf 44535120453701) (lf 44535120453701)) (node (lf 68726792478797) (lf 111055641018404) (lf 68726792478797) (lf 68726792478797)) (lf 3293523)) (node (node (lf 102266259734699) (lf 7527109350565335220276) (lf 102266259734699) (lf 102266259734699)) (node (lf 7583965257) (lf 84664140267528) (lf 7583965257) (lf 7583965257)) (node (lf 139104664461493) (lf 93463991697450) (lf 139104664461493) (lf 139104664461493)) (lf 6198790635077291409424)) (node (node (lf 11289920815357227335731) (lf 9150666042126304673878) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 51133398278219) (lf 765703198936973324) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329366109) (lf 1108019656671526962) (lf 68727329366109) (lf 68727329366109)) (lf 7527082313574408159256))) (node (node (node (lf 113260302041231) (lf 9371729708147047514152) (lf 113260302041231) (lf 113260302041231)) (node (lf 4228309039) (lf 8657453092) (lf 4228309039) (lf 4228309039)) (node (lf 16443580645) (lf 765696602404110362) (lf 16443580645) (lf 16443580645)) (lf 3244331)) (node (node (lf 270367) (lf 7896107278036934131756) (lf 270367) (lf 270367)) (node (lf 1486237360290627659) (lf 108856349327393) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 17114734767) (lf 127550328815652) (lf 17114734767) (lf 17114734767)) (lf 3514795)) (node (node (lf 103365905588394) (lf 9150422830154240180278) (lf 103365905588394) (lf 103365905588394)) (node (lf 6107603027) (lf 134148203511816) (lf 6107603027) (lf 6107603027)) (node (lf 140204444672183) (lf 9224281857446180896810) (lf 140204444672183) (lf 140204444672183)) (lf 6346436645261274316816)) (node (node (lf 11437512784544570728498) (lf 8657453064) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 999920078253801626) (lf 127550328553484) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 2105473) (lf 909835981883523142) (lf 2105473) (lf 2105473)) (lf 6641602571436743295004))) (node (node (node (lf 1482909) (lf 9371783751342576058408) (lf 1482909) (lf 1482909)) (node (lf 1056831) (lf 137449758998564) (lf 1056831) (lf 1056831)) (node (lf 66527500509225) (lf 1044919782925287450) (lf 66527500509225) (lf 66527500509225)) (lf 3440955)) (node (node (lf 161631833489447) (lf 9371873825534146887724) (lf 161631833489447) (lf 161631833489447)) (node (lf 59928551710733) (lf 1044943976006484038) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175145137) (lf 765703201621360678) (lf 16175145137) (lf 16175145137)) (lf 3342701)) (node (node (lf 12819226791) (lf 8043708259921224646714) (lf 12819226791) (lf 12819226791)) (node (lf 134155184308437) (lf 5503483912) (lf 134155184308437) (lf 134155184308437)) (node (lf 136905775554793) (lf 111055641018418) (lf 136905775554793) (lf 136905775554793)) (lf 7379508356586416799760)) (node (node (lf 16711622839) (lf 3355713548) (lf 16711622839) (lf 16711622839)) (node (lf 14832853149) (lf 693632411296284686) (lf 14832853149) (lf 14832853149)) (node (lf 3514795) (lf 1107996566927065162) (lf 3514795) (lf 3514795)) (lf 9150422815860589019164))) (node (node (node (lf 3959660571) (lf 9371873823335123632168) (lf 3959660571) (lf 3959660571)) (node (lf 46734412161093) (lf 141298653233194) (lf 46734412161093) (lf 46734412161093)) (node (lf 9150634525732254580904) (lf 93463991631908) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3342661)) (node (node (lf 57727112224777) (lf 9371756733043346669614) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027448523) (lf 134148203888673) (lf 14027448523) (lf 14027448523)) (node (lf 137455464251635) (lf 891803991187963942) (lf 137455464251635) (lf 137455464251635)) (lf 3539321)) (node (node (lf 16174686383) (lf 9298239987019668127816) (lf 16174686383) (lf 16174686383)) (node (lf 8120901719) (lf 1044913185854963724) (lf 8120901719) (lf 8120901719)) (node (lf 69827243630651) (lf 111057922768946) (lf 69827243630651) (lf 69827243630651)) (lf 6862900447727854010392)) (node (node (lf 67623924883483) (lf 1157518572252381198) (lf 67623924883483) (lf 67623924883483)) (node (lf 14967070927) (lf 909805195020877838) (lf 14967070927) (lf 14967070927)) (node (lf 3457297) (lf 9224480049914646020200) (lf 3457297) (lf 3457297)) (lf 9298239962830412316700)))) (node (node (node (node (lf 1207006484530069517) (lf 6862963506918730334248) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 4094009373) (lf 84667898535962) (lf 4094009373) (lf 4094009373)) (node (lf 2105553) (lf 84665751076890) (lf 2105553) (lf 2105553)) (lf 3227941)) (node (node (lf 10478164998020239958028) (lf 7896017206044386557996) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 57729796874311) (lf 111059332055090) (lf 57729796874311) (lf 57729796874311)) (node (lf 68727060930605) (lf 137447141310500) (lf 68727060930605) (lf 68727060930605)) (lf 3539285)) (node (node (lf 1417261) (lf 7527172400960118521908) (lf 1417261) (lf 1417261)) (node (lf 14027448521) (lf 78068681129992) (lf 14027448521) (lf 14027448521)) (node (lf 2023543) (lf 1107978974740758570) (lf 2023543) (lf 2023543)) (lf 7379382255796850196496)) (node (node (lf 64325524299813) (lf 9372063002007264231514) (lf 64325524299813) (lf 64325524299813)) (node (lf 52232909905995) (lf 91264968343564) (lf 52232909905995) (lf 52232909905995)) (node (lf 1153060609606975676) (lf 1126008766681628740) (lf 1153060609606975676) (lf 1153060609606975676)) (lf 9371846792941266337816))) (node (node (node (lf 9346855575561) (lf 9371756729744811786280) (lf 9346855575561) (lf 9346855575561)) (node (lf 8523341871) (lf 108856349065249) (lf 8523341871) (lf 8523341871)) (node (lf 15638257863) (lf 891797393312727066) (lf 15638257863) (lf 15638257863)) (lf 3522863)) (node (node (lf 1319071) (lf 9371846803936382615596) (lf 1319071) (lf 1319071)) (node (lf 120410416455883) (lf 8657715268) (lf 120410416455883) (lf 120410416455883)) (node (lf 17114456239) (lf 137447141425188) (lf 17114456239) (lf 17114456239)) (lf 3228003)) (node (node (lf 12617908397) (lf 9371864823832450269238) (lf 12617908397) (lf 12617908397)) (node (lf 7718232147) (lf 1107976775717404680) (lf 7718232147) (lf 7718232147)) (node (lf 9372063017957968363702) (lf 1107978974741020714) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 8043537100045640073232)) (node (node (lf 16577388711) (lf 108862456250376) (lf 16577388711) (lf 16577388711)) (node (lf 1126021967331803290) (lf 137447141163020) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1056881) (lf 108858899578950) (lf 1056881) (lf 1056881)) (lf 8043555121041219354652))) (node (node (node (lf 117659959279768) (lf 7896107275837910876200) (lf 117659959279768) (lf 117659959279768)) (node (lf 2105535) (lf 91262820859937) (lf 2105535) (lf 2105535)) (node (lf 1621361843598065704) (lf 1125984577425915930) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3375425)) (node (node (lf 126455515512999) (lf 9150548925446248644652) (lf 126455515512999) (lf 126455515512999)) (node (lf 59929625468941) (lf 1157560357452955718) (lf 59929625468941) (lf 59929625468941)) (node (lf 8255348851) (lf 91264028917798) (lf 8255348851) (lf 8255348851)) (lf 3482023)) (node (node (lf 3288719405) (lf 9150566947541339553850) (lf 3288719405) (lf 3288719405)) (node (lf 65426915254343) (lf 1098987168514752520) (lf 65426915254343) (lf 65426915254343)) (node (lf 9445854497302006923448) (lf 134148203774002) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 7527109330774125920272)) (node (node (lf 16711622825) (lf 17247535116) (lf 16711622825) (lf 16711622825)) (node (lf 16980353181) (lf 78069889269774) (lf 16980353181) (lf 16980353181)) (node (lf 3211529) (lf 9076897073632771997770) (lf 3211529) (lf 3211529)) (lf 7822338307344378200092))) (node (node (node (lf 6107160603) (lf 9150566937645734903848) (lf 6107160603) (lf 6107160603)) (node (lf 178126521466949) (lf 93469293559850) (lf 178126521466949) (lf 178126521466949)) (node (lf 8255283307) (lf 1107978974740693028) (lf 8255283307) (lf 8255283307)) (lf 3260743)) (node (node (lf 101166882300070) (lf 9371765740242601426990) (lf 101166882300070) (lf 101166882300070)) (node (lf 113813078204559) (lf 141303753916498) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727597867061) (lf 9224281855247157641254) (lf 68727597867061) (lf 68727597867061)) (lf 3375485)) (node (node (lf 11879653521) (lf 8043735291414593568844) (lf 11879653521) (lf 11879653521)) (node (lf 5973385241) (lf 84665750994956) (lf 5973385241) (lf 5973385241)) (node (lf 138005018534075) (lf 127550328815666) (lf 138005018534075) (lf 138005018534075)) (lf 7600815246673852039192)) (node (node (lf 138001394393243) (lf 1157533965415399438) (lf 138001394393243) (lf 138001394393243)) (node (lf 17114587351) (lf 1098956382189010958) (lf 17114587351) (lf 17114587351)) (lf 3408153) (lf 8043564129339985739806)))) (node (node (node (node (lf 43433863553039) (lf 7895981175048344272936) (lf 43433863553039) (lf 43433863553039)) (node (lf 16980091067) (lf 1157552657918656538) (lf 16980091067) (lf 16980091067)) (node (lf 23757471850) (lf 84669643391002) (lf 23757471850) (lf 23757471850)) (lf 3162407)) (node (node (lf 34636696870927) (lf 7896026213243641315372) (lf 34636696870927) (lf 34636696870927)) (node (lf 128107132035271) (lf 127550328553505) (lf 128107132035271) (lf 128107132035271)) (node (lf 13429788193594314407980) (lf 1107994367903711268) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3359067)) (node (node (lf 24741897609229) (lf 7600977391653600460852) (lf 24741897609229) (lf 24741897609229)) (node (lf 16174948557) (lf 84667898478600) (lf 16174948557) (lf 16174948557)) (node (lf 66528440148023) (lf 1107978974740906026) (lf 66528440148023) (lf 66528440148023)) (lf 6346382602065745772560)) (node (node (lf 134153036562613) (lf 141300800765985) (lf 134153036562613) (lf 134153036562613)) (node (lf 67626072694811) (lf 93461844148236) (lf 67626072694811) (lf 67626072694811)) (node (lf 2089087) (lf 127550328815684) (lf 2089087) (lf 2089087)) (lf 6862900449926877265948))) (node (node (node (lf 114359947894926) (lf 9150404808059149271080) (lf 114359947894926) (lf 114359947894926)) (node (lf 12819325087) (lf 17247649828) (lf 12819325087) (lf 12819325087)) (node (lf 1892519) (lf 84669643505690) (lf 1892519) (lf 1892519)) (lf 3473717)) (node (node (lf 29140078370853) (lf 8043699245025388494892) (lf 29140078370853) (lf 29140078370853)) (node (lf 128657491869899) (lf 17247862852) (lf 128657491869899) (lf 128657491869899)) (node (lf 1144046262452601006) (lf 134148204101668) (lf 1144046262452601006) (lf 1144046262452601006)) (lf 3178857)) (node (node (lf 25841409253391) (lf 9372026953419035902006) (lf 25841409253391) (lf 25841409253391)) (node (lf 48933972369477) (lf 108856349179912) (lf 48933972369477) (lf 48933972369477)) (node (lf 9372058511608756486326) (lf 9224416965435002257450) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 6641602564839673528336)) (node (node (lf 3825655833) (lf 8657715208) (lf 3825655833) (lf 3825655833)) (node (lf 6241869853) (lf 111057922768908) (lf 6241869853) (lf 6241869853)) (node (lf 2105585) (lf 9003056051943247773766) (lf 2105585) (lf 2105585)) (lf 9371729701549977747484))) (node (node (node (lf 1261056277933719577) (lf 7600977385056530694184) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 2105533) (lf 1157533967026012198) (lf 2105533) (lf 2105533)) (node (lf 136904835899561) (lf 91262820859940) (lf 136904835899561) (lf 136904835899561)) (lf 3506497)) (node (node (lf 26940786663461) (lf 9298140892434703007788) (lf 26940786663461) (lf 26940786663461)) (node (lf 14765629642) (lf 141300801044554) (lf 14765629642) (lf 14765629642)) (node (lf 7986896979) (lf 1044926379994791974) (lf 7986896979) (lf 7986896979)) (lf 3342709)) (node (node (lf 3288703017) (lf 9298239979323086733370) (lf 3288703017) (lf 3288703017)) (node (lf 12618104422856315822162) (lf 134148203888648) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 69827377979483) (lf 108857154650162) (lf 69827377979483) (lf 69827377979483)) (lf 7896125277042280857616)) (node (node (lf 67624059232307) (lf 17247649804) (lf 67624059232307) (lf 67624059232307)) (node (lf 6376087583) (lf 747675606824828942) (lf 6376087583) (lf 6376087583)) (node (lf 3244301) (lf 1126027458379579474) (lf 3244301) (lf 3244301)) (lf 8043708243428550230044))) (node (node (node (lf 120407194837147) (lf 9298275998224501112872) (lf 120407194837147) (lf 120407194837147)) (node (lf 179225630408775) (lf 93469293772842) (lf 179225630408775) (lf 179225630408775)) (node (lf 8255266859) (lf 111055640870948) (lf 8255266859) (lf 8255266859)) (lf 3195211)) (node (node (lf 1400875) (lf 9297996778346138517550) (lf 1400875) (lf 1400875)) (node (lf 13893165199) (lf 1157560359734657128) (lf 13893165199) (lf 13893165199)) (node (lf 13724936101522781667380) (lf 1107976775717765158) (lf 13724936101522781667380) (lf 13724936101522781667380)) (lf 3506557)) (node (node (lf 3691421747) (lf 9150566957436944203852) (lf 3691421747) (lf 3691421747)) (node (lf 14564384969) (lf 3355738124) (lf 14564384969) (lf 14564384969)) (node (lf 9298289549712696230074) (lf 137447141425202) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 7379472332187444281368)) (node (node (lf 138001260044443) (lf 141296774299662) (lf 138001260044443) (lf 138001260044443)) (node (lf 1827037) (lf 78070829056014) (lf 1827037) (lf 1827037)) (lf 3522841) (lf 9150422816960100646942))))))
set_option maxRecDepth 524288 in
private def p24045 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25e0588217001a025a2f7c1cb06fa0ff42f7805e9d7313b42bd46278c4e033a71dc1490229262e75e82748ed3105c2dd85b9081a0b843b4898a8be31b6435785f080c302cc0304a2389d210bc21a842c92b70484521454d8166072c1be805f1dae1532303c6af0c0d2046555804b15ed200e274842c8fa710dc15247a590061fb43e980790f49200e408880300da256a509ca13144607b40f78a6c94472a140f48aac9427282c51181eb14252046039806b10211ee60f781088e531ee439480130e911ee600780110f71238e5318aff03522a8a3b3cebb04d616e42df841704d201143b38eb9009e16fc2dc88e31d4a38ea4e3ca15059e271a32dc25100c2196c2fcc6e90bf1010e20b826b04d200a40214e898cb6094234ac5bf0b7210f474445cb8166172a324c5f90dd217b22e7c5cf0d2917462e886488c8b1c0c3224ed98c02025276bc6ed0bfb1abc2fe4ac385262b0c1ae8ab895fb16fc2dc843f02a212ea4b8c1b70a6d23a62df85bd01ba112c2398afc90fb16fc2dc88e9089221f2474c5bf0b7223a44b845ef8bf21ba435545cd8b9a17ba351c5d10d45182e381860a8ba70ff435385d30c16028a76ac6f30dc13b4e0d0852a9da316f42dc83650a693b3e5698aed06ba2c1a766c26904be04dc752cea50ed121f6227887c9d972b0c1638ae291d3112c42e47698b7616e42df899b082e09ac134825f008a04dc3b488e9002212644f24ea58b7e16e424a849b11c52aa62df85bd082e104c134826501ee0a8c21c8468948f2aa40258af2938717cc139498780962bb22f9cea50185013e2dc85bb131616fc4c3826904be013c09b88c7092e270a087c5d10be5013e13282690b72013c43480f70b76262c2df8987082e1034135825f026e01144638763092e13044f2800d006e1f74501809d0292043c03e802c809f16e42dd898b0b7e261c20b826b04d2097c09b8045118e1d8c24b8a4713ca02fc0068923009e1f72764ce0f083d180e0588602833b067431d85f69bef121c6fb4ec780962982762c57b1d8707fc7234a1f9546011c50f4ec19546012c5744dfd883e37f41584ebf84e63af675280c08dab173436a447388e61084238494184d2099407c46298ba218a249fc5b90b7e24fc2dd89411d7624dc24a8e9a9d77105c20682e08b9700f42f685cb0bf2018275cc26904be04da75bc2811d6b09d4759ce130ce10e861d08adc8df31bec37c4eb19c020422757ceab04ed3ab6219846a8b83170430980c49d5719bc754c61d01893a9e4c780ce9d4b186c336c6a50cd917fe2e885fe9d4709cc332c41f0cca3a8637886b289832a044f2811f148d12fe2608427097d3a7e241857c92ff16fc2de897f092a264274ec43b09713a6e5768e9980962a9a74bc43d05153a560528086944301245104e2585923892727c44b1035175637885d48c4f189c72782809d2705c407b4e918b6a0dbc1ec83fc9d1f180404b4e8b9d160ff24ebc3fd1d160d322d2c3fd0b4a3a1c35344d18a7a39b2191c5bf064613424eac9d513ae09b2746c5bf09a13a2624384ba8cb319641284dff883e37fc083453d9d12094229cc539085214f2420c5d10d611b9e2e586e68c030ff430086fb0d5120a6420823710513a2e35486918df61a42356c5cf0d5a0ff2744c6571d0f1c0c380463b8df618ea742c19d1d07094431d86fb0cb129461c48556949f119c2ac463d949e29441364603812e067430186e90c793a06276842c9cff122c2164a5594da29ac1364a5394a629541364e7d8562388e71181089cf711ec6534e7985d2365271bc41f1c6e033273bc4871ceb10ec2164623804e188c2f3c6e30bcd39ce24682be9ce316ac21d853e8c971c0c3254e6f890610b2736c5b107ce16a2735c5b10b5139a637d86009c9b16dc26582510daa1b5c32e484d8b6616dc24f46f58dc61bd2425c3fd0d3e1c0c35346878e061a1a363c6f10d8d210e2df85bd109a210c224884a9c17393413f46798d4a19e22e2c5c51c15399e09c810a9ccb04fc0854e63889e0a02730c0cd1cbf030c4c7ce2f0c3d18ce2df85bd131d17262e486329cbb18cc13985c90cdd396e15a8e599c46042a72bcaab09be2a7272ace1b04fd38ce2708e329ca717243134e518c4e0a0c727c5c90cf5179637985e4938b039c4e24e4d8cf21a943124e4b85262b0a49ec5bf0b7a1134227893c931f1134227898e9c9310141d74e2b9c56107a340c6e30d01391e71e8a1d008e2a7271ec04b1c79391654c839d142518762e4861c9c870314720ce2f0c551a2e709868a9c7f0d0c13b4e3d8092284a347c6a50d1d38ee00889e48d1b1b443464e39883e38de31086f30d6937ce0258df29c6b03940614e3389ce2bda718c2cf1c5938be37886128bbb1bc42ee4e2d88f2171e2e382b29bfb37f4340490b8a46242a715c6bb1c53388415a4e27858e38961598e159c2a09ca711c6311c431a9434145c78d06107c2e386ba9c3f0ad470ec2831c37383433f4e19858e385e15982771c2b19f4709c6f10cc9170e31685c30c420332708c2c704ed383e35a8e0d8de619ca705c62f0211382620f8dff0215381e371862e9c0b1adc20f4e038932126c4c94e01883e37fe3178dfd8dc61ada6fdc62d1bf31bcc3104df78b7e16e40a584ba9beb37d427384d9155137d657984db153937ce0238a1c861f0c3c0b2844d0995) (q (ReplayFast.packedGroup 6 0x24fa4b6c0a5005d25ae21e82ff051515f6241857d0b02160c214849f098a12ea4b4c08d1835259e7758c1a928f251c4aec04b195d254617f8eea928f048420f86b70d661b8c378862f0c2604240c180c4928b0394067494188fa11fc23b8d2c927f06a4497c41f0d6a1bcc31080cf01ce241e0728b2a9203012471b8c3f027204fc7758bf491eb23d44808d9309ce37aa480c4e309ca35f247fc47d06ba0e6c70f48f589be138426e8d7e91e70b1c13948e3834616fc2de8aa908d518d63818634910309fc43ece0d0c2921de1d080c090db1acc20f485b9d660a0242cce1b0569210e0a480da907f138c2728a9c907b3ad413f483b9d6609ca319ce4703fe17ae2dd85b91d7111c656e804b15310236052808c840f081c238450d8b7616e41d584ed0af111c60d18df711c5081e47a8487082e16e40d185bf0972101425d814d0602391c103892d0b72068c2df848709720b8c25d813908e2143437986b50c66134c2f5841f08ee261a408c2930fe30d0c13a45eb92022a9a286c5bd0b7219cc31082830a1a0342238c1a31bee238c0d18df708e223d44088487082e16e40d185bf0972101425d814d0602391c103813905c617ac3f8883d1075081e2dd85b903fe081c2be483d86ba3b8a41dcac311fd18ce0d185bd0b7214dc29a862383420d4477245eb834616e42df8487097604e425c82e31bee3b9414181a90ce62ab43798ed70d6a107c23b8eda8bd319542f545a98c4603422b7c6a50bd111c60d185bf0b7a105c209826904ca03dc15184708a4729c453e829314dd14361a881a10a710e4607380ce834710f40d142078756391a0d1c43f0876095c13281b9082610141b38207003610a421385bb0b7209a40d18153120e14341c8857b0c6620fc42c84b5027e23cc2b781eb155512d64978a82872310a421385bb0b72097c12b82030402077e1d58578834710cc12b8265037210a421385bb0b7216bc31987f110b20e4408a857b096a20fc76e8941107a20ec43e852307c608cc4d18ad7155616a40d187010e06195c436827b1086077c2b0825102ca216a421c5bd1102210a436c87d0b7a16ec4368561108e112c4a8483f95b220fc58643919d860e4242cc93f14cd0e4621986330fe20e4412b826503723b744a0883d1076148c5338aab161a13944e28ecf019a11dc71c4633886618ca1c8c43304ae09940dc842704be04e408a8ec3040a18cc76e8941107a1fc441d83910a46299a3f8cad115fe0d74574439187c608dc03385af1076032429189a315ae2bdc2d48b0d0e021c2c38186af0d4e183c051839110b2020c72587f090b316f442c43918b7a16ec2af839110b621fc14b8e908c673b744a08413080a0d9c3198ec090eb3804732485990ea21dc2248858927f297c1ae8a60925f29ec1ae8a708c6716f4319892e927b0a0c49ace0d0c5924ce090810890e70b1c716483f86ba2be2319c5bd107e18cc439492f907e25ac2258856921303141d0c41f1d42184a1cfc39f074228721cfc39f07362852135c5bf0b761d9c4c9856112a9081e1038429084e16ec2dc8ec504d521b6436844d12cd240623b841e91ff382c06848fd9bf2199a47cc66504ed23d6548804b1599238e7638a5a90eb16fc2de896d1322113c43a48818896251a135c2571102081c213825f029a0454102826b082e09a405280450059081e21d8206907f16fc41f4207887e238c10348f185c604e425f48e3887a16e421484270b7615e42bd8413080a099412f825703720804041836700b520f641e88e2910327fc02589f490fb20f42df85bd10f61584421895d089e251243dc5bf0b7a16ec43d48718cf20a0a41fc8710c6625a241ec5bd0b721d9c43e8881089a25ca41cc0a500b515be12b8265037216fc2dd85b9120223fc47e88f10abe23ec15b88f9092a3b6a103c43f087620f44f78909040d159e2b3856f0ed1081e12f8257040e10ec541826904ca10fc529843314fa29540dc8a13035220e241ec83f10791ae635c841e907716fc2de883b127a24cc2258934907f10fc21d826504be095c10181b911ea20fa496caad00962be241fc43f04ae10ec13281b904be080c2198a13143e20e441f8a09008e296a41cc43f086616fc2de892d125e112c4a08838907f10f421d843f0866250476e884301ca29340d48a30907b10fc21e843b0866280449f89f6907716fc2de883d107e112441d493f93da281450385bf0b7a099412f8257040627d40dc81a903d624b4497893f0896112428d86269ddb38e4067490984ae099412f8203037223d2440c5bd0b7221f444048f5814a0214026805291e716f42dc88f51212147428d88f2921316e42de88f5127e147c4844eeb814a00ca774c1db1c11238e13282570372238c49f4ee785c60ad2772ce5101a121ce22488729dc706a454e4ee19c72034235ec6bd083d3b7e35a841e92df0d44141487b933221ec227896e9dbb105c20982a09db7299458381a9154d3b5e26e84e515553af62b885690ed115b62b685650ed139f62408e7c9d770a4c1394e0f930225f424b88be9217107c707827e920f109c20b84050a1a10f4180450d8b7e16e41348257097e12e421f815280c702c40e380628a07140c286842c91eb23d448589068d4708942cd431d863a0f2c20d44cb8b6e132a0aec15d0991165610d85948c23028c1d186a30c21) (ReplayFast.packedGroup 6 0xd4421982891d2e0a34171841f1c0a21b4075866d1c42381c35b8e2f02420ad415889ff0212041c42680c501820e3c1628a5d041208a40ac81c30c25297e0258cd881d71c0c63040e1854e156c28b80e101d5296e702813f1c0e041a529c0e31c6d294614982808a5314a422780ce949f0b1c524c277065e0aca317c127059e18bc50fc38d0565284e09f81068d970a64140462f8212128c0ed862e8a8f012c6a644c79d2e0b8c26341fd85d2387415841f783ee07f22a2c2e31bf907f60fe826c898f0cd415a4453859e0fee01b801685fb048450a429b8322145213ec295050107765098a071c0a381c20f8e210cda3b7c76a86b11c1a120c21f81dd098e0bf408d8125143e04e40a8810b07f6068411380d901ba114c2a3854501b20374092811b04fa1a0c1638297809631ea13ec5b5072e0e3c13e82c7052e1154149829b146e184a14bc44904e509f66468a3317ae184c174829704f9114e29284530b3e131424c86cb09710fee024855b00960fea50fc43f01b6035c0d0852b0b3e130c25d83190a050bf60ee8a071c0a1adc703841f1c423b7c76a8e0d090610fc08382fd0272036c14181a1131b0b8c295859f0985131e509841f03ba281c70286b71c0e388476f8ed5131a131a4cdc6cb050d2636093851b80962dfa1fdc52b0a5216c4116854703e2192c32689a30e0a0fec2d3450382f23a32263c109020e076c09c8a1e83bb281c1ae81dd070b012c63e42fd890610fc0838139191a0b1c1588621094107761ad835506a2281c70286b71c0e107c7108edf1daa1ac4241843f05123a5c14682e305e60bf415a82b1071e0c9c16382c503ba045c24c849b08a211542a1851b01ba3a9406b84b7096226344cd838507a2140c524841a83bb10fc0848107109a076c09c822901b6035c2be81a101ba167c29384550a8e131c63d81dd1466184a50fc43f0afa036c2cf8ed2942b03bc0604a13940e28260258c82940f04847028e07020e04e44368e2f087e27da4ffc2c704ee0c9c15949f781ae037406049f58bc218c24f7c15101ad27b6143828d04e5251e08382b1094204e4310493f81b6036409c80dd020e24be72080c0920304e426284bc9083186c31886f08e070b1c380ce1505611bee33486b709451bce2e486f18182041c374c0dd0dc704e406b46e1809230aa36ec04918491b5e2c184c509391b46775808d0272076c08540eb81d604f2365c2e305611b060258cde8d171a2c13b4653859e0ac2075c04b19c2012c2ad81210ca638144368e070d6e38bc0838109109a012466f8a57121208bc0dd820903e2192c4d180eb0181194e090804b1dbe107c702886d1c1a3b547108e070d6e38bc08381090272076c66f86530a5614a42cf857d0182398c66c457d890610f42be86bf89861abe1c68ee68ca70d7466c835b06aa0d440908e051c0e041c08482290d6e213420f8e21087a24242ad820914ae0a2c17182b505620e741c782c503e2194c1fe46a585d20a0a308c0af0c211a6e0588e8e8bdf02cc2f746038426180a291c2070a4512d610384b480c70ddc031415d8b6e05722a6c5b50a9916562d985948cc716f4527454b8b6a152a04ac0b10129024e05880928b4f16c42d345a38b62168a2a4c5b50a9100f605a803c807302d401c405f8166017a2c9c5b30b2513262db84c88ca7198c32946438cc6190a31bc6630c6d182633186088cab1abc34d460f8d5e183a31cc6550c71178e32a85e28bb719542ed45e18d4a17822ecc6a50bb11a2636b86888d331ba434c46938dd21a4a323c6e90c8d1a8637d86a08c9b1bec326469f8e061a7a35dc6d10db91ade37186ca8bbf1b8c2ef46b18de61b022ebc6f30bad1aae37886be883f1aec20f43fd8d620ff2354c6ab07f91a9e35483fc8cbf1a9c1fe42518cbe094232ec65d04a11ad62df81a30b7212e2051c0af014500ee05a803a8c67122c319450d89121432359c5bd14a11a8e2dd86a28d2b068c76841d183a23a4a022c0bd008900fe05e803e808302f4020409d81720272341c48105650c3e2db830e8b3b16ec2ce45598b7a15622abc5bd0aad15562de85548aa716f42a945518b7a1542055c0b7015516b62dc85ac8b3716ec2cd45998b7616622cbc5bb0b2d19ce34a82068cc3081c5384657887e37da317c5830afd188626282e30979184e12883fd1082198209ec04b18bd038607086131ada31fc09e8d6e8c27012c49f8dc88707012c65140e1925e03846c08c851af2039471b841f0d6a1bcc3108673027e2fd406781a10092240461f82e305fe20e44b78d6281c303846bb8c81027b0394090887681c3038409e81211bfd04f65158a2f083e1adc371862f020e042c08d81251dc206ac0d2865681c30e0c090841f0d6a1adc35986f30dc61bc4310862f0c260424070813b81920302070c121027a04ec4a280cf153e2a8407080c50412195e02483f584a207c43258656870704fc09e813b0272320c5ea841f0d761a94341894713da0e7460b86e10342029441c8eeb00a60e0c1fa82ff06cd1b8620f86b70dc618bc35a86f30dc2120c5178a2b0a5614a42a385430e0213ac64349ed856a012417189c59dd6305a380c59f071a0e5c2c085a703b61c040848703024a268e32b8250928f0d441ae896b18f924be0d48947009624bc6ec498784a2198c3304973809632c24a3c9470096))) (q (ReplayFast.packedGroup 6 0x15e42bd838d03b6396a43fc28d0b7a16ec43d844d089221fa768c4d5083d3b1e2068405075929b653d804b14d903ae24080ea9d8b03940608ec1931e033275cce530d8903ae07582b09d6b150c5704eab8b7a16ec4ca856112ad265e2de85b9132e3af44b04ea588fa37f2750c27f0cc137d60d185bf0b7209a412b815305f612e2286c25f04ae14322f5c4f11be914362f5850d0401242e149890a9d273aac1394e91834616fc2dc82f509713a3e26c83430675398e26d886c955b2be42738aac925f24bc0844e558df21a9a71cc66504e938a671486309c5b3af40844e1f83fe045270ec3650515386e7438e6a9c1712046fe4e019d4e03026fbcdf9019d34b672a82b099d30e340ed8e9e99c700ec0e5837d0bda17e40304c478aba157c7154ad98a862b5a3b4cad9158a0a4c580456b8d02157470245638ac615ac3b44c2b85263afa344c6890e11306608f887690770a4c41d4bfd9d6609fa41dc83b04fd091e12380aa97b30a342364bd780662e0e017816d00892bfe1ae828295bb011c6a84ac38bc61a12557c04917e12aae0248bac95531be432c4aa7856601cc00c4a67824e3ac252bc1a9019d28f61718282947310f414349df93be27741364a19943a28641364a358a86115a519c38d0d05032e0d480ca943f0c7c7464a07859e0b1c5c949ff97d60a5458b484b90960e8a4f6c4c508a927160238bac93370ba4158494786ba0a02479c04718911b4618c82868a7b14f42d3462f853a23ca2e2c681056515f60258ce28a57049c00b4527824e0fea075c0eb0d0913ee1a8852a88b710dc14342f3858e266a14fc45b0979073e0e7855482370bcc14f82868043046c0108a071c0a381c34086b70c5e2e1a1c9c04719010b162e28616824b167c0d08526823727b44e289ff09f6008464d8483023613ec01089ed13fe326c163841f0cda10cc75d8cae8237107c33c835715420ba45ed82e5147228f47028681058e0acc1c683db05c619b435b8e071dbe251c2be811b024a0b141c986d118390d5e1488357050115f62be827b11e515f66fc857d01a118be2418127059e18bc21489468afb04e42be49ff93da27de163843d133527b627d89ec8c230f7c30849ed804232424e2c4fb0042318a4cdcaa112d3107c171866d13d913ee2ad812109f625a2369c28d133513ee1638e05083e21b434086b70cda38bc15984a3094209cc13b80c501820ee410a84fb0da52636363886c92d30084090886d1c5e33ac0708b4e83bb38bc0704021804207744b3ce05083e1a043368a4892a30cbc13b4871851a0a1a357c4390d5d213620f82e910e11abe07a81b101b10776163802180420a5a0a3c04b17a90086090802103ba38144368e071c5e041c09c8439024227da079c439028e03cc06b468789d610bc21646518092192e0258c368a4b012c5d444c784e60e5e00b85e30cdd0bae145828902770b8c146870081d7172408340e181c60302010c0e101d621342638951024a046c09d84330906156c20f8e051c42381c024810b03b600841758687191a2f641638a1f12d10bae20f80490cda3b7c6fc84330d5e0a1c14680d1035206ac0d281f10c9623cc51a8a33134500860248edf1daa37e42f2839701a20bac0d481ab034a07c4328864d0c1e1c1405185a70042149405a85b50cb121362638951024a04ec1ae8351083e38147108e070216076c4b3884d191a2f6416382b3071a0e744b449679dbe37e41ae83510ab603440d4896705c63a5c63e4967883e388415a839d072d131e219813b12a2049c4b381250236131c241855b0d0d131e09d8951024e259c09f81391dbe3b5402484c7191a2f6460d8aa105c63baa263c43309061abc2634967827e0d441ae884d1705254609d89511bfe10cc09f813906ba120c76f8e0d1daa0a0c02482e3098d254609d84331bfe04e409f8951191a2f64550804905c6259a4a8c13f0272120c20f8e051c42381c35b8049128e0b1c5eb89511831213674b86af85c60bfc5508bd68d0f3b7c7028e0d1bf23b54703828300920b8c17484c70272034408581a9035606945178a2b07e9131e261859f0a5606a4263457d9c1a3b544c68282898f27145ea43979dbe107c2f28df91c42009c06882b5046206a41cb81f10146183c3284355827e0342162c1ab034a184a09dc4330906048476f841f1c0a21b47068ed50cda388470386b71c5e042408381db027204fc4a382c5058e012409d857d098e0a0c17183548afb15f4143859f05fe14ac0d48bea827704e4146813b0502131e6238bfd011a1abc775413b827204ec2be4355898604ee2cf813b0a550b1624184330242251c16282cb020e04fc08481db109a0d741aa835b13fe131c5fe8aaf0cbe1a1c17682b5071a0e740468c46898f0d4426340eb81c2299c0758a5702792a7e764828094af10cc24181211dbe38144368e0d1daa381c35b8e2f00920424083884d02722a7c1718a5709852a7e550828319d1299e07580e10866299c54f828705c63184550c2c71bf92a7e1468c61153319944794a6782423b7c20f8e0510da3b547108e070d6e38bc0248109020e21340ed81390afa295e2cf852b0a4a0704114855b018a0304104817d02b207c452b8a6694e3012c5c84a678c9a1962369c30f0b261be43694a618096335a075c0e106ba0d541ad80eb14bd29760ca80c481d7) (q (ReplayFast.packedGroup 6 0xde40d185bf0b7212e417d82e3020a3b3c1ae835908f62814083862d1c0e179401382b703921d9a15bcecf06f216e424a81c9009e0adc47083331c0907261bc82391cd61c2c3078049014504162dc8423034616fc25c82e305f603fc6fa813906f210942dd88d511b6041423d8495117a0adc2bc88d30abe2c3426f8dfe820b16f446b85b911b616fc46a81391342280c583851d0506227c33a80d30bce381c40f8025004e04140e4844b02ca0c4c11c820f1c99174e07f84250846068c2df85bb0b72104c20285d3097637d4319860b08f60d9c76788d88c67174c07f8425084604e46fa860b0b1a37fa305c1a30b7a16e44b845eb92b62bea2e9c0ff09810de62118e91040e0de42d7c26904be04ba1bcc37908463a442dc81a30b7e2bb41038a7b08f612ec09c85af0bd637fc0908a3e8b5f081c53d8acd15da16ec20b84130b5e111c1508ab9147e0a4c09088b486f3108c748820714f62b3457685bd082e104c134825f0c1616bc223812f05422ae451f85d30526048424a83791d7d182e57684231d22081c53d847b0b7e16e40d184bb027210942dd85850bd62be4774857a8ba7081c53d8acd15da16fc20b84130b5e111c1508ab9147e0a4c09088b08b5f2ba42178af28b471adc250458d9c66395a2b6cb01085e2c2a24ecb091442077e21284230b7616e40ef444f81c6189a224c56f0c350ef600185ca87670ba4696439f9d360e7c1038a6c873f0e7c0908a3f009628c2135c49904d50e7e223841708260a84057839f040e16fc134825f025e22c21cfc0af040e16ec134825f073e04bc45a439f840e09a412f84951dae04bc4564379889622ca10cc58d161102be057892d034616fc2dc84830976086435a82e302721274269826904ca097c12b8a5502a611c210cc48304d2097c72381ff026e044a0a9c4810b7616e435e841f0b9238840858ce9056904362768694808702bc086804303462c241d98e7e8087043407f8043088e09a413280f9089e11242df8417081a0b642b68864821b0e7c14681a3050e02bc2248043088e09a413280f9089e16fc12f812f104604341cf81a30b7e16e4134825705fe120c0a984ba821b09a4132825f04ae2c2431e81211509010e1cf84490ece04341ee8379089e02bc1468447034616fc2d7826904ca097c143865701fa04bc43f80d710460ef410c80430e7202d418886a70d5a1be438585930a86168a260c4c10ba628a409389ca8ba7048409589cc873f04341c685bb0b72174c30584ed073d182e057892c8ba702bc22387690ba613ac3058e4b0a86291a305cad915a9174e2dd810d071a16e41cfc4830af104361cf8447015e1da408684d3093b068c737439f821a134c0d18449085a1d9c28c80af073e120c586439f821a134c34a410d815e068c0868adf16120ecc73f828d03462a04240839f083e388415a82e3050d0ece27584ed160a150c583439f92c22b4a086c449015e09a4132825f04ae04341d9886d0d8e127424f856d024e0e7c16389d4876702bc08683b3093615b41cf85a18d7a107c2e48e2111e115b6057856d0b1b2b941638ac48adb068c2c682c714de39fc27584ed0ada2b022c6c1a314e639fc27584ed15c215b62a18eca821b068c23c847b15ca29cc73f863309d604321d9c5c7073f2acc14e89b8821b3ad457140af8b7e105c20684050ab604343b380af0abe0e7c16c83ad12f90e7e057810d0ece157c2ad85bf0b7a2394057810d0ece157c2ad840d080a097c12b839f00ce0ecc102826a873f0434057856d08ee1d9c1cf83e70b1a1d9c6238ab28b1b15b416389da873f15b405789c70b420de4184858b0b5e1a9c1cf8e690b1916864ce82c7133d1636206855b080a04342b68767015e157c2c5858d075a16fc3f3809505aa0b3c559439f8ada02bc2c583790b5e0c2432f860b0d5a161408687670abe156c2df840d080a0e7c1d6826b00fa3b2c40585a101450e7e376870b0ece145c2a4824b1cd502be2b68477021a1d9c2ad85bf0b7a16ec2d7840d080a26641bc83ad1326158c75e83dd073e21b44af80670d8e127424f83090776174c3f7807d015e204a2e9c0b1042e004c76c40af815e08e42e9456d821a0a342df85bb15be11f42b6887b01ba25fc4c98ebd12be156c12f82570ce6080a4bfc55b1d8d15b656f847d021a1d9c2af856d150225fc227867292ff156c2df85bd11cb103420283ad132115b62ae856108fa16fc2dc8c470d7a0b8c2e48e66821b25fc226844911ca04342b6496185262afa473c41f1c421af42e48eda8adb11242b6855f0ab6097c12b82030ab6103420283ad1d5515b62ad840d080a097c12b8203075a265a086c1a30b7a16e44ca8497092a3b74269856d0aba10b44b0810d11cd3b7623e8a65890e151435a499588fa19ce0d18673090e195c09c842d14ca134c71b48e5889216f42dd8417081a23944ca849905b2262276dc47d0b7e16e4158868305c63af4733ce67097d2656224899512fd23962de85bb04d2097c09b88e4932b156c2de85bb081a101457683ad0736265276bc417081a0b72716c47d0d7a38142e486811c5a23c62df85b9020e23c415a497f889216f42dd8417081a2b7c55982d912fe26244edc2d513b525fe56f855b092a013c2af8ec712fd295653d804b14a9396e24085bb0b72396a72cce5905613b4e07280cc9cb7) (ReplayFast.packedGroup 6 0x10e02181f68217010c18e41058086106a027c26d0087054c74c804f14da11ec027815300860414244850d0b1a381470385bf0b72068c25d813914da16ec08581db1d3e0eac71e4153820a013c02184890a1a163453681a30b7e16ec2dc8aed153a11ec7028e07097604e408581db03d23a7c1d58a1c820b09a4132825f04ae013c52a804306f210ac0a981051d22238a0a9c2dd125a07ac2b3804306f210ac35a82e31d22054c5518a911dbe383413f829913610b761bc842b0b7e16e40d184bb0272010c35a82e31d22013c49681050b7a0b74234828d09822a04569847f021624d413f44c1925a11dc08285bf034616f416e8469051a0de421585b9097604e40a98edf1c0a3834703810b00860de421586b505c63a4475042dd80860de421586b505c63a440a9892d098211dc16e86611dbe3834291827e85bb1304496847706f210ac2df85b9034612ec09c82dc89830de421585bf0b72068c25d8139009e054c4968a8108fe3822238c2c1082f0b8c15d440d8392203a202c06d0fa10de6021810503460d66242842c85bb054c704426b858a031210cc4ff1d521b7a0a9c83f125904362f98274815f0bdc15f404f808612341ac4043882e103416e804f02a608640278153155a02bc0218e9b158a0de423840af809e02bc0a9804f051a2b1474d8153009e11c423c8aad1d45010e0278153020a068c2df85bd051a010c2348b00809f3b5c134825f026e146402784c109163b0c089404f9d36013c2de88c304d6158c08684048ac7122c0898a9d03fe37ca135ce9b020a068c2b18e7f0916044c0ff857704d637cc72245639d3611c423c810d0ac62a0c26f8dfd05c61a522b1c471034616fc2dc8695090612ec17186568a33179c23844b587d608e42d240af82a604140d185bf0b7a11a44b280af160112562768e7e88d73a1c2d3440588e23a6c23c8af714f61464010439f891607fc08941338b9a1812086c10d02650b661cd85c6809f3b34027426b8b7e16ec13588bf11be125446e426b822e16fc2dd8e030969081e07380cc82a710342ad8405075a11c423e841705ba054c10384e308e2179c2e3420788fa16ec134826504be095c57689df059e081a0a9c15308e211f4134826504be095c1cd856314f62bb44ef82cf14c9054e0a9856308e211f42f388e682a7156c2068405075a11c423e85bb082e103416c8153040f0acc027856b1301054e2388e9b08fa0b1c55c84e302a616840ed826a82a7381437a8e070212126c2b9413382a604141cf820708e204cc53e85eb15d22c042718e2c826709a409980c7020a068c2df85bd0c65054e0998105073e11c40d185bf0b721a5424184bb02720b8c0638105034616fc2de826904ca11ac1038a7d15d22a8c27381528c670994235c0f708d504ce3198133020a0e7c1038a6314fa17ac082839f082e10141808afd09062c04238820714fa0b8c31e8e7d03d62a8a31ecafb08e20b1c55e4133820a0e7c3198a630c7a19cc099469589061ad2099c105073e2bec1038471082e1034134825f05b22af41638133117119ce082839f15a211c42df85b905d212fc0a88a008caf04e4075463d820a0e7c10385eb14f918ce08288e28c17048449f456d89ba107a2aec48b1c3d15161b281b88393256403587ea820b04142388257084616e40d185bf09720b8c21284bb0272072472d825f04ca09a42dd857b0a8a07fc52a4545881a16e42dd8425084615e40828e48896b16fc2dd8e0e8393179c12f8269026e041420b840d05ba16e421181a30b7e12e417185bd0b76099412b84b50a8a2c2431e89eb08f204ac15888c51186072433e454589ae182a25ac105082e103416e804f04be09a409b84230b7e16e40d184b905c616ec25a856d08fa151457d8a4313c204ac158856b1189151612f8269026e041420b840d05ba16e421181a30b7e12e417185bd085e2c145258ac113ce04ac15888c1118619f47178e13018209cc14688e8896b097c1348137020a105c20682dd0b7e16f41328257088e12d42a28b090c7a27ac319812b0cae230446180f91c9d12d6223825f04d204dc2dd8265096a231407c86570981151623e8105082e103416e804f0aba1512319c4230b7e16e40d184bb027212e41718b09150a27ac307c12701d5182e2dc8423034616fc25c82e31d49179e134826504be095c2f382cf0c1627522a2c5b90846068c2df85450971182e16385e7957e0b244f245d382420b1c75f45c19c42186a2d7ce2f018514761648dfc89ef1b9c35444b58b7e16f42dd898510ce112c4c4449d82423ac2209c2c706f309cc3368479083d0416211810506b33a4410341058b5e04120efc98d0945041608284231d2219842dc81a30b7e12e41718207084a12ec6fa860b096a2a0c141867906f2137c54080491416077c20f8477150904162118e9102090ade22680c0839313dc2e0410581fe0de42128423034616fc2dc810515a611ec25d81391bea182c56b84df1bfe2b4c09389d8820b108c0d185bf0b7212ec07f8379084a108c6fa860b020a0724767835d024229320e4c425084603fc6fa860b06f2068c2df85b903922c1c25c84df05c60a0c7068edf08fe12720e4c105084a108c07f8df50c16049c4f485bf084611ec1bc81a30b72137c76f8e0d147a12e2082c4050826109421180ff1bea182c1b381390ba6)))) (q (q (ReplayFast.packedGroup 6 0xf141bb86a682c701b405b87fb00ae02e412e8419081e099c2db85b10b6626944aa87a5039215d474684a904bd018e03683950496058c05d879301721f2c05e875b016e1fec02b841504c602b412e840f04ce094432c85fd03da1be44a1824f109200040318953049a16742ac81c908c20f242ca8955092e04dc455424f80da0e54125816300ae093a1cac0b70ff602e411c82310f4a073c495424b817201b43e580b70ff6097420782130436244c12581c8849f02ec3c980b90f9602f43ad80b70ff6105405682510cb217f437c81ed12860b74126895306ee017a0f6c5fd06f607b2126c4f10a0e07241e4859282c702f43ad816302ce2124231895483c7071c0f1424b8a1216720e7c415080e098c12a852f0aae234c0e741ed80060182036c06f00d9078e00081630cb501d620382550aea288c469406d816e02e403a87a080d3268c32281ae80af101c05b82550176156c03485ad00da14bc296805680f31aa434c835e80db01a4207825d0ab6166c05b80b903c601b403c80730ad21e8a036c55b080e09542d68517017a02e429981ed04960934036872306260c1c3e684ad0f91092e125837d0396103c12e855b0b3610142d98399072a02f405680b90832099c27b86ad088e1bb474685490b12184c127806d0e46059c3e6424f817a02dc39581670ff907b6207825d0ab6166c202824b080e09542d68517049e07b2299c0b701721ffc03687ce880b02dc05c8404849f02f405c824d00da08d439187bd062612bc3e6424d817a02dc3958313060e1ff425687f8849702dc05c80bb0ed601b43b741ed849a092c1278399072a02dc05680b90832099c1be84f70d5a111c37686d91d1a15242c284c90ffa01b43e641e38ab6101c12a80690b5a145c207825d0b3602f420c8267017607b4746855f03c61d6c4ac879312ae25540e5837d02ce0c4c29981e78bfe017a0f1c0bd016e02b40f181e70ac201ac406880f0e5a152c405455f817a02b405c80bb0f961fac3f487270eda1f9c0f181e70a9716cc0e5837d02ce0c4c4c385338dde1b6c2a48585099107b62ad840704aa01a42d68517081e09742cd80b70172111c2af81ed03c6079c2c385330fd201ac40645338ac2145c05e80ad017216d40e5837d0a961b9437586ef0c8a1b544c3858b09ee1dc403583e907ca1c9c3ef87e5035e056c25b85330f751dc605e80b70e5a05ac0ad880b095e1fda2c5c0bd016e162c035872d02d60c1c40584ad1011162e05e80b90e4e05ac18387e7095a1f7a2c3c1ef081e09742ad859b016e02e43b887eb0b0e162c5818a7f090e288a3b8c06b0792203a2b0c0b7017202ec3b8806b0ed913de2da81cb06fa13dc2a5455f817a02dc05680b901761fec3ad89590f961e4c4ab85b30792072c1be854b0dd61bb436a816b12aa12b44a783e9060e1ab2231c41904ce10362318e8c80d302dc05c87a5081e09742ad859b081a157c05b87fb017201a43e5440d816e02e42b885610819157e05b80b90abe1016202880091cb12dc2c048e382d204da46fc11f01810926458824891bb0a4c54f48d9816202d400a48d78292035a46ac48709790f3e03f83cf0139234e1bc85ac918b123415d417382e60112461c47b12652306243814d022922d674b810b147122ce0db840a91630a2418b828a84d710741354491892213fa3e9c2bd062a0afa3d9c127059e1eca200c6b10c290a16200840305161f4c14248ad84e60aac13f489f890a0afa43fc12b018121ee4c780d08a8b098c05b82550176014c2a2805490cf16ac74e4865816e02ec0db8052907f02f405b82f7005d208e0718ec101c1204e14a87ef81c63afa289c54f0a251f462c284d703bd1ece34184811c451da602f85f91d111d9e10d85928da310bc2a7846e8997274402589dc898f0a7414989b680530c6c0144135853a150c13a86d108ad04c6098825b0269073616484c682d7059c18984ca81f70c341e086a881a707340b580d301f51b4633686c2897f0bdc15d4245851612f425f848304890c8e19186d11d191ce621f89ee8e4b110c74046e7890a0bec15d41b5836a036a124c2a5051105b61e9859a80830f342cd402982da00a40204241891a092412081148dbf05bc746410b87da042a35ac2c904e51a9e72a85928d2b04e40884673890e0442331c29d04e5198601b8008881710fc0a880da85bf0d9402c42db85be102c16d46578bb619ba31ec03716fd18ce14a827283ab07540294605888a036a2f9c57708ad17ae0a48487087e08ee11d8e3a8bcf045410e81108b7f052c088437f890e10fc261410b86fe042a2dec48b0296387a2b3c445022a08ee06b8111047607340b8423f890e052c21f8567047e044406d80d7036205c22b3c4870acd16ee246811282e305c410e804e8b7302f405b85a5829200b22d0c4411c3907760ee861e8b1b0a4c22a827f0aef19e4361456b888a0a1a2b3c14b0229158e21d85ab0a69148e70685d71bf20a0400580cf06a201740d080588a3f0b1c158451982e604da286cdf91c1a0a0428f80ce898301140b68110883714c40e743f78702155a1bcc483063b10cc34342dd83ae198a122c3f7048a14cc2d6426d88f6041a134c269001e004c3a142698f660044392426581ce115c75c80ce84bf1a1c2ce4257824e14ac4fa810683ef0e2c2ac41a38906166a0a9c4ed1ce9) (q (ReplayFast.packedGroup 6 0x13a473b48f188fe11dc69248e98c36189429748e79ca614ba24dc49b0ab9230e19282a4916b0b245cd489f994611f465b419f882a067a1a7c34f1a5611f469c434f88fe12046e8419f881e0d3c0cf48678cd625046a2466b88fe12046ea43b7832219ac28a420584aa103c12e8205076d216627084e719fd212662d84df1011210e17b85a08aeb15d40604841822e04e4762410b850e042c14546a7832a11a22ffc1910d4d127e363849e868317fc386433f86820cfc309429b8a820a6a11cc38d047120fe2a78536872b052c2438394897f13a42a78514821720fc17b810b097d203e17185a08cab195432045358a9e14d2406c4e11969202e69c84e51a1d102e1e982e0848b0bfc0a8824508150d8e24283629013315426e8c56900332d426e8cb68fff35f426a8d7a8ffb11e470c47fb822e0e7a3fcc36512d51bc623d86f084730b0411c42b785aa04ac15b47f789021f9e3f386948fd7048408347e9858e11e436947e7858e1b4a3f2c6090d2d1f466dc842f1b691f3e06287cd8c361b4e3368e210da609ca3dec3ab057914be072852e833f02ec12e80b904c6067c028449b896e0eac24d46f182421bc23ddc4e31ad11e96111857a8f47137c01047a195860aca3cfcd15085e34423c9c2e910b21a92349c69306951dc61a58af115de3a2a3b7c5e10c351db60a680308ed732cc2178cae8ed336042178d888ecf0b8c4b7472d978e10bc5e1472b85aa04ac00c472781ca237a2bfc42508460e7c0ff855d0756238c111857e8ddf06dc49f46298dde21b2078c30f01e218a436d470b829604ba37cc47b02111bbe7098eba8ddb37dc33346eb89b613946f446e589b6337236cc3ab057d1ab614a86588d4f160c2c446a388f611fc66146999aee13946ef46958242210220bc2c1082e09fa348c27f08e23aea335c54108ad196e07284230c361894297c0c10a5e3b4a313c1a90c4d08ee2118421029208ec421465997fa18ca322c29316590a7e211842102a20a7c39c448f81de123a305c4e709be3562303c29504fd17f614e80ef1d7d0ade20f8e0510da19b435b8e2f056e09ca2bac575094117be5f885eb89ca30422e3c4e309ce2fea2e2c343131516de26c84e7190d168e2d18668856f0adc25045b5852638bc70986ab01823aec24c84548ad70a34171856a80ef01dc22a45b388ee21b22cac1b70c15162e2ec861a8ae716142b94589818a161e25185758d6e185a086c2950219159e23c8295153107560d881d501b1158e2d58578896306dc06c4473896211ca22fcbef09022f921b1c2f5057e22d415d41d7884a10840db85ab04a2036429b836308be075c2ac4561852a09d22a8c3870aa1157e24082b48aab19c4140454b80ba002a2a4c2751d66251a29fc2951d6d14ce07180e1019a14be08b869487d30fa45f04147828e2f6a296c3650511126e0ff8580892319e433688ac891f030c27c84568433126c10c82770cde19ac30e86bb0922031210cc493091e086224dc6b90d7a23e435d861d09fe126c062451f8cda3842287c2c70982142e19785c689ef0cac13a44c987360b1c2e344c188f20b1c47c44b5852638e2257c4af08fa11dc60244af980e11e460944978b8a19a2234c1eb0809118e0f5810888370394149810c880b048472188c287ff0a54071810c87d712dc29f43e980962f7a1dbc3b100ad042e08582be876b11ec49f41e3816a078a1ccc479154103ee05a80fa848b10f412243958ace1812010c479004101de0b3807682a7120c0a9438182e613021bfc4790a3d03f628480fc80eb10d403a437d87921d9a1a6c48310cd0b762f5840a84bf049c136423f816e08fa128c4ed1ce1093e2768562849b052c1bf424b89020ac208dc43d023508e624682bc846b11141454221888a0a220fbc1d903ed07b61c0841a83a30f5c35141cf85260726286845680ef0c4c01c85f100ed058e1db83ff076904be22181b701b503f611081d30b3210242ac40ad80c20d3434885f681430c4c03b409f816e02ec02a40918b561602044c4b71d3d01ee17d889e80ef059c2644075885e153c234407181ca30aa036c4770fa1015e05b80b90112015c12a825d04c6099c50c804b141d018e303809280af018c03d805680c7015c05b80b900c601c43cf406380ee015e05b80b900da1fec03a895500ae08e411a87a5095e23ea02bc0b900da1f2c05b87fb0832099c03a89551d1a02440e4821b079202ec3c9806312ae0df40e58163017a1d6c02b80ad013e1e941f585a70e161c343568987060e056c4a784b111f5027e05e875b016e1fec05684af095a23ec4a7815b07d20c1c309409184ba103c2cd83790b3901d605d806d0f26018c4ab837d0396058c05c87cb017a1d6c05b87fb04c602b412e840f04ce059c18980a10392166c2ce84eb00ea073c10982170122244c45585cb0a1e000442481d101fa04bc21c8e7e80eb02ec3c980bd0eb602dc3fd80b90472027c11a82310f4a338c47d892b00ea00040698848839f059c3b440a182ce0df40e5821b039e02843b441cf87920c4c2f7406382c601b405d879301721f2c05e875b016e1fec02b841504c602b412e840f0496018c0e381bf038a2124495891308c6073c4aa87a506260fac0f6859d0aaa0b740e4851712860f241bd84b483db02ec3c980b90f9602dc3fd80ad09e2142c28489530392) (ReplayFast.packedGroup 6 0x13842068c5718aa093c2828562881b01345ed8e9302562db2026c407009a3a52175c42105d50fe6261828b0b3e13ea1e7c3dd0b6202c4106863683e705e420640ab8b56120c25d406b80d6024a00ec16f120605ec3af8175117a096c0aa82530bda193c01e803b003a003400d801f100a1f644ba83f901560f3c03e806712f2252c114820b020207cc2b884ad12f51bf6188801c8d671acc03383e300fe01f445f88a3064e15c41d146b387720f1445f807f0f6918de2b8853c8be339ac31b814282d7138c2738c4482cf05ac2f881668d3710740fe45ad91c61574098446188c21aca22cc92b0b59003e007869a881f116474643c7881e2dcc60a8127183d007600e815b00750c4e18983c70fae0ee43ed43c787760f043f14313878a0f1c1df897682e70c840b942ed87c20bb20b3c31302cd0ef618881c507791a4e2c986930df9212605f8e8485b3138c16c436389c60d8a404c04b009230e23d9c04b00923102044c6d90aba0eac0ff80888f2b15a4084476f89be3b244a346ff81a237ec4ce44f9863613e2335cb3d05262cfa322cb290c8a2c9a30fc299053a3532300ca6119d5085e10682170426223a2a6c0bf0c0503ae09080ea8a8b187c6fc8e2f0a73030c0c38ede8997012c69a44c785aa2eaa25bc2c709b223e2031c0630dfd11be0e2806088cf33840258cfa889f15f467e444b80962d1a20cc12b1a2510566aa82c91add025604a81f3024e047c6614085814a0212207c40f0256047c619440f96f604845ba438787b20c9c1b5823f8d261aa20eac04b1b9506d60258c6682e30e1c028416782ce00ea08ac14b047e10fc08a867301ae06d40ea8170850b0fbc1424407814a01521d7c34507b618021c4c11f0189036e0db8365088208d411080db01b20e24124839588ce0e521c4c389072b12dc29c409189da120c04843679092138c4044363873638aa162c66b1282219c23c8d2e855b0e6465842a1809630d2134cc3900963132133c4d90d4a19c433b8e0d1c261a3476f8277055a3a3a121ce51019904d6073813480a7014c121425d80a60e5212ac05306c505c602981708087014c021410580a60412027c053009d08061a18e16814f029c5eb419f818a04b63b783fa821b11dc20f40bd87360aca05dc4811cb102e608f82c511bd02de1648682813f1a14125408788f2194a02bc0e30185014e0298351013d014e05e8a89017a26b402b8a8d082a101c05b80bb145a027c0298367034221942278a5880af015c043848d131204440a58544810f02f402b8087131a283a043c087080e103c03383ae810f02f4086812c80af067c02b80b70172097412a80870401098e08f826a840b264c732419f833e098c1d5820484c702f4535838d152a067c4e880b7017202140ed87b31549067e05e812d930e283a086c0b70172021a05ec0bd033d03e61a1810c81ef038c06640bd825a09e44698419082a04b413c80f7054213c413180b704ce02ec0298055036e14c407c8e8d098e02f405d80b904ba1064207826709960b8409b826912ca1e544b188510896153207bc0b70176014c0db854f086a10bc0968279082a098c20c8267054603dc23748d3882a101c05b80bb06ce0152096c04b159215144cb819f1476098c05e80b704ba099c12a89df137a04b430d863111a616944fd803704aa098c12e826713be28ec55a80bd0832103c575813705c20b54095874491a7111453b86f115d504b612a826304ba099c4ef8ab51476106420780bb0bc219b44698a77025a047c57582e105aa1e0413980030a55234e2ec840704c602f405b825d04ce09542d289fb12aa011c5738a1911a6263417a824c840b081405b80b904ba09541018084840b101c102460f859e04fc3074997816e02ec1b28054898f265c2638ab0933b12040834999853209962a18264932f131c55d82991365265650989939bf60d524c8ce29020d263e09f8ec4931b101c05b80b9081e021c04281ff0759262612e8267026d261e0248a9a930b138c1d0456389da158a4c0c13f0199131e26389c1052a2b3a31fc2931d6d16361648e1689f305dc02242ed84f60bb224cc499148a047c4f144998242049c4e4430b94ea012c53441c181ca0a4c41d858d093209fc41e830b0ce219ec71786ab1ca6030c22b80cf019a08440e084f902fe06640ae863e92ff0cc476f415d8daa057224cc83b09321632294ced51bf23834273835d035214a44a3414f829e06d2313c35d0c4d25f621b842c92e3038c730496f891a04424b0c16307620f2c462470d8412070c4d146378c6e1c32121c24302de013a2b1c4830ac5257e0238cca92b70b2415948ad852622b2177c2ef05752566667804b19951ee609580c48937126c36c444f852a113a24dc48b0935095e23d825683f710bc0fd46eb88fe1ee2288c42f0a2119ae23d866a8b73139c375452d888214b216ec5b905b90c8e0bc832292af0bd451c4955853a03bc33042b985820ae24a9ca15002200224a7c005002d250e0728e00847716e411d49358872122434340f5891610e407a45139952120463a410b85ee042a0fdc4e90a2505260d4835481eb16e40a48e3b11ae04440fd80f502e124ce149869191d219e433686908f7b12243de46d989121b62496c4351d0106760ce806092571214401c43b10051446274854f0a2115ce23b85729227))) (q (q (ReplayFast.packedGroup 6 0x654206ccfb12e22d72203c86d083e38bc178829506eb00a402581cb16562c543dc8b5c847b016c014804b00ba08f412a8db91b6e136c5dd82d5025603140368e2f1b7a21b42bf847b1a450dbe0958e92869300a4223843085eb0b043de42f188460bae33c866d04fe11c413942d7852612b2158cedf0c52383420b423d84aa08ee64d81951b71083607785d51c5e254a0e5cb2b032a2d7a0a2c2e30db101ae75d84ad04e5016e0258da100963244014804b1b46136c0ca8b4f00b633ac07180c30c2a38bc6fc886d019a11ec23b81391a3615746d3405b8096016c5a780291b4606545dc812b018a186c2f081451b4e11dc035414597722d3c21183ab0f7a1f4c16082e107f6026c74a8bfe80d7012c0148da3032a04ac06286190d76185c37a861b0bc218542f284db08461614234858909fe13f468d82c105ae0dd411d82bd05760d245ff838d05c61a5c01b85730c120054011820d00d5034e2eb8e0d0532193c13f405b80b6012c6cc40a181de0a6406186151c1a175c35882810016002422a845706de072c047c05f01421b542fd405b80b6012c6d0405b8102016c71784790052012c7318da28103012c648405b8052012c02d81951b45016e06280c3022e04ac090808100b5020e0a2804e8103108c5d08113022208f40fa8b1301c62e4c357814513a9016e0148430809b0a4c42d8eba805300a41a8842f009601346d08cb11bb22f1402d8db705260a0433885d51c5e384c75d8b5d01de254a02dc04d009600a45e2842f1bb232c46d083651bc6138402d82551b95016e164805b0cda09cc14e8b5c80b7108c20f84811a6623a412e8cfa809b012c014805b177201345c38b1506a2012c14e808117760d945e484e1082609545de4081853a03bc2da855480b70134025804700b6312460e82d50256020a02dc04d0096016c6488b4f0256012c50a8e2f01020b041678d990b661ef46d340818256285430b8e070c3617841fd801717fe00d4052802d027209b47628d1b0b4a33aa02dc04d00960b5402d808f02560202047c2d5009a00a41a884230842012c0478b2b053a09cc33386691c1a177c14083fb1936042c5ed408f8842012c2fe85bb051a0a4c5a982f5050d016e16a804d085e108402580470b3e016c04784fb0bfa034c59a8b590b762cec34a82930da62d4a047c2d519462cac317829d0cd207342ef8681006e00641598bdb011e0e3474a40d3809613ec2fe8b350b760a4c12e8b5280b7012c08b812b024e328c5958c6f053a0e7c65b84e508250136217804b195e13c4023872d0256367c2108b5b009a034c14682951b6a0a1c17a8421051a10bc6cf82951b6a0a1c1718caf0256167c6e486d30562186c33e80c10bba253a026c42f1b3e13c42034029885e13c4025804705d600a402d804d1b3e2d6c17880d3080f0b5439640d3885e32bc6cf84f101a61cb2178c2950975034e2108ebf04e61fbc06e86690cde33e42ef8e070c3a1bc41fd8d3111ae3022026c2eb01a6016c023804b005217b4648840d165618dc13986690bbe2e1c1fd801717b600d40528407009a00bc03283ef074e0bc4082465b819a193e00f80088c6f0b545c345ed85d6034c02d8047009600a42f68b4f142a186c71785e10b66369c1d587bd009a0b045ff83fb177116ce27285b28bdb0bac023804b0052016c211840d0b7628542fe861505820b5470682bb05c609fc12a8bba8b7710840258b1505aa3afc1398e9301ba03943348183166a381c37c80d702962cea206c2930975034e02d804700960bac014842f1892313c60e8b7905aa020e2fe8b1e80b7011c02582eb0052016c60e812b16f1016e023804b05d600a421784f100b632bc095872c80b70bac023804b0052016c6488b8705aa02060938c6f0afe32dc27284770c52017612a8c9a80b7045c023804b05d600a4095812105d6011c025802908462e9458a857f022203bc5e5813909ca11dc0a58e37172d00a62178da119623764628805d022e36842178dd916ba0a7465880ef08462f1408f8d330b76044401482730cce19b42eb865b12aa33ec11d8c0a80530b04009801105760af4014808301021c74069805a80bb2d7414e80ef142a18542eb8009001601742038c0b006e2f12175c42f0096011c2068cb11bb231446e582eb090211f46998de5073e157408b813902963b1467d42eb809610346e5842f1bb232c46d085ed178a0b241758db7052618a40c38e928bdb012c2068dcb008e31442178dd91962368408b8bc50592047c1758d331b6e0e7c31484e51bc91036217804b008e167c2068c911b3e36642f6812b177117b6023804b189213ec6758bb9059e17b430d80c5030e107a2f6c5e11c42006415882b3011e0b8c1c68e95046a39e45ff44fb81ca250c27d80c08b3f11e423d8477189a37246518d2b1ba215741cf81390296045c7628cf0881b012c20682c705aa2ef227dce2f031621b2206c04b081a12ec139866f1c26187427d82eb19462ef40958e93030e21b227dc42f193636d45a98a1502562eea25dc42f08420a341448db5095b0a745a9440d885e012c206829505262d6a206c42f04e619a434084ad081a0ac2256c04b008e31346e48ca30c5213940c681871ba2101474987fb1a55103613986690d0210bc025804705660ba41c6840d189e0134604440d8096011c31484e5030e) (ReplayFast.packedGroup 6 0xc4c218894d118e24140be8101017e319a218c1bb0e5211440648b9116fa10c40be80bf11551146446854d0f7d10c65ca8b7d055202fc467440d906e248c494890d11de249c39480c905522e520d1c40d084a155c2a984090a0210b4746825b034510961308e8c882f16c4116846b0e191036282840f04c2154a0a5c0e50295101e271886c87e70d0c75b43f185aa04ac37d8276862f10842148514815b0ddc056402f862e0c94017436388fa0d8a1d7c47d05d20d8a086c4d702190c560db825085e311e417842b38526251a123ceeb0ece20e20b1c1631bd213746f3416389c6137c6f8402b87e6091c1d8816300560f2c15d424787e6091a0f8c64d03e1017e0df805e820b0fbc18a8104855f10d429a40ab887602aa152c2d5024e128a144c2e904fd093616a8632843f047c4ce421989c2136c6f3420d8532220450a41ed873e21042ae41b3824a3b4c0c38e5e8277062c0c3814a824b039406ccedf10da37e471783af019d0196164870080a7011c0258c4900a61214025804700ca312c06c82e3052609fc3388c1d189604940778b1e824b16d462840d98276012c023806518960a4c01481b31d76199c3378df90d623b5430e8c1d024a03646144125928a03941d740d9887e10b426984eb18a610fc3928c550a86114422b84c501ba12e409280d8836706cc029413b8096011c032805318ae139462581ed05c604ea0f6c29304fe20ec3388b79163e083460e413b98ae312c09d8c3108fe18a40d9c2c1057504ee4628e73058225840358c1d07e219b412688e91851019612a805280b7185429c405580aa0a22029c0470096014c626405580aa019415240538096011c628804700960b1c23c805b09a613942708c5718aa04ec625804d1d7620ec1a8866905c61a0415984830b5610ec128834d071a16042bc84c30366087c029413b8a5a04ec2d0405b808e012c1b78c4b08f227da014c219055e016c014804b008e314c60e819503da312c60e8c51080e105a0f6cc1d0842103406e80d901ae07b4146842398a2105e11e8b7883db03742108287051207b458f80ef08e6313a206cc1d0842030c30d840d051a31443f489571899103660e80c30c3619b430a85d7084610841398425163d0866157805b0052108c210804b008e314c60e8c29032a086462584170186185430d85d71bf219b458f840d051a09cc212c00916f20b2401b8c4d02162f42206c05b0096011c29680cf0352315210cc2af0096016c014804718a630746148219068e0d140ca8a1b142e101c20b82af0096030c30a861b1c1a37e433680cf0352103220bc0e3163d1036140827f04e60f841818078880f0a5458f42198096016c014804718a6065426d82af043231421d7c17f01850dd613e8eb30c650d260d48e00860f0b5447c429f81c60a7a157c05b009623ca14fc1a90295099616a812b0b1107e608f846283eb139426d8df0839706a4132414b9d4e030a041c47b14cd016e02d80290096052c20b81cb0106061c0ca8dcd178e0b242038de08227047c75840838396105c02d842100960a7c1a4811301062f143f4861b018a06c60908ba48107012c02d841703960a7c1a481130842020c30d87e91789020e21184210186031406e80e3022e2e5c06c81b10105044e21082c9060e044c30d866d1c421b4c139847908fa0a3414382e3055e0e346998de5084a108c2ae81ff11c9044e21184210186031406e80e3022e04ac67d80d9036234cc041c113022207e40fa808286930a7c0e5805b00962c5416483490c360dd21a4c4210da611e45ae430785921084240811f0f9d0a7e0e584170296016c0258bbd16b2372c210812b05aa08f4062828d0c360a1c2f083fb05fe300a0e5c4170296016c014804b039637346d781951b962d6414a823d1779072e1a4805b03960b1c164804b1789072e20b805b0052012c14f818d030e136c2dc87d11bc2101469a839f16be045c0e542ef852a038c4e1429f882e016c014804b08620c1c6db8de1032a0bbc17182e918163bac14f813908190c1e23c841700b600a4025804708d22b2c563823b1b722eec09580c50b12186c2c8858f0bc219b47108019002e384432982b301260c1c1d7446988f2105c02d8029009621cc1cc886d11f20f6c1728e2f1c260ee4319827305221dc40ca80c502562c5220bc14b00b6012c1a4876b09b6328c20b8c9b19620b1c23c886d1c2618cc595441780962e1c02d82c900960d243b584db00b632c4203c47908420f564b48dfc876707fc460436f88f20b1c31442f1858e0eca11ec2d506dd072e14a8e9282970f540e5814b00b600a4025823d16be2cac1708b150f7a0b54095806d16c508f60e5814b05c2016c11e829505e2186c1ea80290846012c3de82bb0b720b8c20f86ad08ee18dc2498a5d1bd10f560e5814b047a016c01484230096378465884db032a2d7417082950f7a0bc46f2861b083e030c062847f01c6045c69985bf19f5072e11e805b0846012c1d382bd057e0b0417181cb05df1ab45ae41cb874e108c15e83d50116076c15f82e3058208f402d802900961ab45af81cb16562c54202812b167601b42bf8b62829708f402d84230fa60eac17780290b72012c1608315063e052c6f28cb7179637a409581951d260a545b1414b8052108c210804b080e11dc23f84bd1bc232c469981390296)) (q (ReplayFast.packedGroup 6 0x7613f883d1c1a25fa009c1d702a500460958452801b04844ce4007838a0d2c0f386968007012c5a74001801a3a3400180c90876025c04a808102aa096c130817502de05ec1fb85570aa610241b484f1002612a40038001038600743c4877f00221e5a00ec01d08de17d47438073115e22dc44283e3046e02c2000c4a912321e3448d874f123a0f8c2d88001038e01842fc80fb05c2245a00ec1c300021d743a68743002316c411b82111091001e21d8081012a025c028843b04c2155c20482e1003e000c21d8081012a025c064826107ee05d40bd855708120da42a984f1000e001418884a9002605bc12d8155003a0104008803d021e01f405f843d0c8901f63c287830f0e0f042d883e307f9004618880110f0a1e0c3c3826f078216c41f189d68083070c00283bd0022027403085fb0bf21734020826f078202b2020c8d1111602cc37e82090fea01f4453401d83860014130855309e2155c1b4840907ee05d412d8081013a007445d80410f3100760ba80050202070c188816f02aa00743ce879b0f021e2c1f18211017e08dc593833f165500760ba80050202070c188816f00c217e400e807f01f904062d889a9017e231a03fc3e307b20f9403f898281fb00140e180610bf617342fc83110d520ee407e890513061bf403fc07f100d03f600281c300c217ec2e685f50d3e03f405f88870d661bf43f940fd838601842fb863b033603560258b2a803f000c21d8081012a025c064826107ee05d42ab840906d2154c2788007000a0c44254816f02aa109c00f82e10f1e23ac4918891038e08dc2d885cb03c604a409181111645007e0ba817b00260014188817502aa007c3c88895038e040200fc31104de0f045a88b13136a2d3c4eb801106b6225a003c4a902ea05ec009816f04b6007c0e3800701fa01cc3aa874b0ea20f8c11b80d500c103f639f873d0e8e1d2423783e3046e03562fa8e87016302c42cd40b38b6208dc7444073838e010610880bf0339007e0bd816f02ea096c0aa87190e2a1c4438981c3042212a438d859b07c608dc2ad816c802702d405987150e221c5c05f8a41134e0a640738a3704422892001c0c90a0610ec04b8095010201cc746826102f60fdc2ab8409000602d4059870e800705ec0b7817504c2096c0aa825301aa007c001881f0ef620d40098734803f007c1708860803f05ec0b7817504c2096c0aa82530007166c25484ab087a10fc2ad80fd0006209c4198837003e1cc2001c55b02e203f406a8041104a205439782370006169c1a0846e82e303f43bb877d0ee61c3c00fc305003e08dc17686890b4d010610880d5038a0104437873b04f6000c1de8b5502562ca2020c0fd0ab605b40dc804082db16c429e41018022172a07ec3e107c621ba06ac37306f61de2064c43b084a1182039c43b012a02043ba8831016607140398851143e1b7c0aa825b02ea20ac25484ab1032217442982110b6208dc4d18e8707a6166c1f380b18ab6169a039c43b012e215404a83c100e63a3204bc5070aa102560e985090aa502061c581d90aad01ce0aa826102ea05bc0bd817907ee155c230882b1032215c1b4838b10621ccc3ba81c5042202d4186807309522172039c5b1046e0f8c3094041905208cc117882e802700441de400f810231ea006c00f04b60984006855908121672006c00d034614140a9400f801a068c2078152801b068c07e800d09d207dc0078259044a05c42ac400f83ee03f42cc83d107ae0142006c00d1d1a096c2cb400d81fa068c28b84f10a0a141c74681f3085a094c0aa825b02ea05bc0bd816d03a201042528e771256129c06a85b1001e003444388910f6a206c45c82370162084c0e184d0801b0c4c28b800d0406004c04a400d86261f6c4908863001a1d82009c0730025025648788450f8e00343ab40738b6208b42b88e6d0e0a3a1c734864d00e61ea406487c08027217c3ea891f1292070c11683ce801f0c4c28b8203001e025c00982a9012a1d6448887c9035a211a04ac2a907ba16c411685711cd61c147438e690c9a01cc08080c90f8501ce10580730129004e206801300221c8c390871d0ae202fc6564097842e025c116823711f5025e2d88e6d0e0a05f473487cb012e1d6a10bc7650fbe249443581ad802210c20bec7090b9a3a1c18181ad01921eb439b817d105906b618187c50ea623b40bec013003e00e2064c0bf0e1a1264513400f8b62145c00787b71156226441088cd016208b41f38e1b0e19003e28b83dd001e14c4064838702f903263a088a51136205c441801f046603242f8417d87ba08b42b88e6b0e0a1c1c3508647074a0aa4449881d111222740e180c902fa06b2007c3dd0b62003c1168571070e39ac38286a1074a0e8c15488cb064e2322007c8a90e821ec4453836b061a085c007438787ba15c403987af0f4e1c7c05a841682031eb415487aa81ab0c4c06a8531070e080c080438790d21f74235892282031ca41c38101081a11a415487ed086221e2206c40d1745040648a892911de249c080845088d71d8c463800d838602fc0068602870f1d2447088db11a2233c05a830d064e0aa456d838688d31f84437843183861532206cbbf02422e1206ac0d5040610342188931126e24ec450893911ee0404394845185522e8a218c43110d22094427882f0e5205f40808b9e8863) (ReplayFast.packedGroup 6 0x30fc61782c70202048419680c10b821a0a252c0e5080221b471783c70181125e24b83da89330d0c28f810e892f09a41bc84738f6610341f5445d82420562206c479068612da1edc3db08a50d361498ebb1076199c17186b113da0d321edc18f04d20de46248c1d08e613b42ad8a171436314c628821b1cfe30c21a2c3650a5a117412743058d7a187402b8b1e84370b1c206866d1c423844139837f0d060d141a3830507b6212a0fdc4790cce1b2403a4159858e11e40ac833d04363abc2c1819103f5124e35b866d00e9069623e841f1c4206943414473805230ea218c0e31831077e0ca829e831f063c150818f18910696090879503bd063e0c781a508150ade1cd8872834b063c0d283fc84df11f435c868d07360d743b7833b04de05ea0d2c473056e063c1b38269092211f41cd8407045a38bc729849301c6295c61f84310349124e4398b208357012c58e41a581c60edc02b80e114ae38dc0d281ab042206640ab8a11141a3a0a248c04b188911ce176818e88e300a44be446f85261242235c2c71335063e15b826906ce315c23e886d1c26063c6258c51058e11a63198b1e831f11f40c7446588fa11e462c41cf8d6230f461b80e5039d11861648eba88b30b1c090887303be15a4758418f85e6314205fc0bf031d114e62780531875114606087e90c351136163847902020cc4285443186861302212c47907d5100623c848118650fd60d484e11dd90ade1fa840108160a8413482ed082e012c26f8c3f08f20adc5bb4417809630f2200cc5507ea307461482690802103e2708c3a8803313c61d8c5101ca06a423c8eec87eb0fd4200840a881b11e4087440b8096310a200c3f5054209a41bc83f509be1ecc1a184c107d50ff60258c2487f3012c5bb43f598aa0de41fa43f782720fe21fac269183a314461483f708f221b471783f487ef138426a8c4087eb314c58f8c3b032a015a1f5c04b187d0f9e07181a91dd90ede0718eec8743038c2e9405980b203742a540c38d7a21b471c861d0d560cf41db80c28717110c25842df86ba09f2124c249128d0a6e1ae82990d9609262bb8a3481fb0e8407e40b386ba02ca112c44106ca0b7c124838b0a75088614a82248337088414d819a87c728d420080c287bb10bc4be42f185260bc2199c2e3040d0ca623d8a5a84e310741ee828106520ccc24b827087bb19c433a8e130d0209c41968682857b0af43e9840a87af11fc3b743d38096300210bc1eb09ca085a1e8c04b19fd0f3e0958b9e8793048408f8bb0817f02fc77643c38dba33721dec0491a1d0ed6167812708f2030430d892f0bc2388455343a782ea390417e43a5966a241c5ad42878576109c14341779aea16146b7404582ee0c840224241848211621cac38f178a047c658438f824e06c45c3404182420102115c4370d0d082e3f28092840b2e0c77541f188f21a143378a488147120409f86ff06aa08142d4820b0c4a08ac710855f04960f7c1dd80a30c22183402581f0857f0e9c15f438781c6075a1bdcb4d08ee2d1a0e3c4e7038d0c8e232832284bf0b5412f41b1825606c21b4c3691bca11fc699436988ee11ec69c43118b4609ca103c20712020c421adc8fd0cc50d060238d0e84bf397412f432780963562189c3430d163a3a188c0e708a90c3602482ed8096305a07dcb8b06862e0203ec07d16d203ec5e942d99aa2012461a42b19a12012c68d42af80963422152c26d024e04845c04267836e23d20b3c1670941098608f861d0de5096e14982ea84b3047c1648253043d05660ac85ff0a21094e318862b0bc219b4717801704e608de00280c081531b9c03d82fb07963bac01980a9076108d61ae86a484670484497422d89ba11f435e419b833621f4365422586861522110c0ef053217cc365416189ae11fc436415d853a03bc71b86bd1dbe107c2ed861d1ca61ac43368009001603841c884550cc6058418681c504220574117865c841b0704106421b88f2384416386fa84330ba447f421788fe21d2107c4e110d90826090847b10ed080e14a87f083ef04e410f41f58c36189429941f385921f3446f41e780521da20f1c22311c50766190803e83af0b54095812d10fd074e14e866083a3181422083eb0469071e26c84e31b2106e630e88e680eb0b1c7088273067a0a3403a41ad8532039c35881c88347133c756419d96da047c5ed419b81de030a0cbc34304cd01462438050803b0a4c00e417d88f2389a003c377000d05ee23e82d882f3187c33540a78806029a031c21b00c505d623d87ea82e711ec152405f86e2017a0b8c4e9055d05be27081f482db139c10c4159885e12fa0aac2ff147104161e58104829f10fc0a7412988f61a52091c1210769043e090861b0c620304062810904da070c0ac8195032e08a41fa4101858e048470b8e11071e19a43378e070d6e1874084826d09460304062822902b2083c2c981c3155103f609580e080fb01f408f812116e103ee08f812b17d103e6270802081e312044c840c9806e0732059c3430c7d02c60ca80f8815b0bec36c409d90fa0302031c37d0792018a04bc7fd1a1102560248c2e81030f0c34940758a221b5c03a407f8a5a16841b28437036e04bc1ca84b080fb2d9c0938bdc80e70a4c1584061889a03c2028c14d022205cc0184041827e170c509403d888a035a00fc04b17cd))))) (q (q (q (ReplayFast.packedGroup 6 0x12241768c31057a2de2176c41702160c741768c4a863b12241ed42ed85da01e420b848909660b7a176c079015a0bb215ec11f04aa312c2588b1e835704842244079821601e45ff810b00f22ee40858079057a022468d813f1aa2102c6cf81ab1b462d3c0ca8970857b105c03c810b189101e6085831d078e1b643de808905c60b0441d86ad16762d0c5ad8b19027e1b6417187bd05821ab415e81ab162a047c5af81951d2603147578291051e185430d83471c1a17946fc85e10506009c0a488d907ca2bd403c43c7882e042c1fc80ff05da0f1c5e88c51089311ec4ca818b14b50fe618e84170216122461883db892e2c7a18ec10b063a0954600431d84aa042c18e808907d60f6c5dd840b1b6a0af40d58dbb04760a7c5a943eb84aa348a1edc2551abd0c76085841704aa312a176c4171876042e17687bd05821b64171831d0216012c63d86ad16490c7618e810b07b61b6417b838487b7042c256825518350c76085851b05da1ef4160831d0216012c5ea813f164a00dc12b8c84863b042c176808903690bb6256810b05d9078e23d86bc8217078c056810a8543012c68541ab89120c72085c4ad07f212b408583db0542047c24484b103550f6e08584ad054212240258449185d042e0f184ad0912192c085804b07b5078e1f5804b03c612ec36c87bd05c60b045d386ad162112ee1f5804b095a2dda0eec11f01c607744c043eb8096078c256848907d6022461a8449892e2c721f5c04b03c611241f586d90f7a0b8c16084bf081612ec6a986ad168912fe5f586ad162d12ee15e86d905c604fc25d8d59167a0d740718242857b0eac24482bd0ac512ee36c82e30f7a0b043568b4b15fe0de43388b491c2638fa1f5c449023e012c2568bcf186a04fc1f5817505aa094c58e43eb895a0faa224c04b03c6112436c87bd05c60b0468486ad1671112602584ad185d078e02584ad03c612ec36c82e304aa2cfc5f68ba901c600dc09f88df089200920f1c4ad0976022412a8d0a811315741cf81e3011112ee12a8c3680a30bec02886e6895b011c25641d381ce074a256c417095912de14a82ea896710dc08544ad80923202255c4db1819105e02484ad082e122402384ab092e2d0a256c4ad082e012456e84890682047c0238b4309630a5407082eb0c35096e12d861a895b011c55544ab80922b72194c1210651125e14a82eb03e912465ad8b1508162cea238c047168511a623d8b4688cb038c30382950cb50b0e21d82c2882f012420b4453827e05d2212c0e5008311ec02043e79a6e2cec27083e6870f2eb46bc8d51070e2d0a20bc255081f011c6af440b823e263a191c11705e7053433941cf8202073c19182f286cf10ec21f8c2c864710ec1b342f388760bcc62a42ab887a312a0e7c3230202073c16f82aa880310fc61442ab887e30920e7c2ab04d20404191840108160b7c13c843b039e30d2205c10106460b7c1ed440185be305a155c32305be30f20e7c0e5188630dc0e782930c2a199c76f827301820aac0e043db887a30da19fc43f087a309a03bc481083e19e443686ab1c5e1754077829905fa002460c828900ed0c8e219810085e70d9c2074231846218420b5c16b07b50b7e0258496834b150c077845682030b7c080870b067e0b7c0d2810104d210040258c2f0b2a30fa0f8c2c703e10b7e0d282f3054209a4205842509be107c33c82df03550bce0d2864b034a0bcc150424582aa0914191873885e7069413482f306cf137c2738c4285e7109402582f3187d0cfe17681a5834a31240808c1d08a609a41b3870b18ae11f461883db067d0d9e13484ed18760d9c24580f517a211c46258c5108f20b1c4cd867d1c2611a21b3c2690ab630c46288a1b142e117410d8c52867f1af41308b78834b069422942e7805210b20d2c10104d23074173833f18aa31241b38c4b18ae11f4116856d0b92388462882c7034a266c61882dd17a10ff61748606867f30740808269189231443fb825d18610b9e1738c1d020209a462a8c491896314423c82c7067e0b8c1748bd105ba1ce40a884831862037425e8121098a15d219fcc3b09c20e62173c26905ce31546248c5309aa3144182c47905e50b9e0808c1d04d213ac21786871cfe11d46248c510fce30c2080c2e702020ff2173c10118510b0e6fc8e0d0b56120c06780cd034204e412887670985063e717805682af172437c4101860a0a840c78305020205ac232826905da1244255841708fa101c7178e3501ca03041088edf1bf2012c7698eed02f60d8c5088a0d186e08bc0ab81bb05860b9c19f84b488cb0c141508101060a063c1348465092209a41cd847d00961ecc10082c916ed12ae407836288cb124423e846489530e6c13d449389d20f742d08365096605c2232c4071c261b1c03a83ea84f7107c336868f0fe238ac13d8e8e860b3124080826908ca0c146278c5107b6107c336862f163d0c161348101031e3074628846518760f6c249830518a5124e7028493083d129e095858701811296090861d0b9203140c286f8860b0654182449780a6313a1edcc5709ca30ea080c3db02020a82239c33104e9040624b83db05da09a4080841701ca11cc2738c3f094a0cc470844a58cde187443f8b7688e7122c1f58479065b3b7c4368df91c5e14ba080c4730802156c278841701ca12942738a11141a) (q (ReplayFast.packedGroup 6 0x4466fc8e2f0a65028e0518079039e2b7403e8189091604440518079039e011c5a180e3052a069e0fa86790bb2181c00482e3006a1db20c4c111014601e40e78add06820bb40238b4302d30a541d08d78829705b43ff411180fa052c088848b021504460a5811100fa028c03c81cf06f211c407180471a1e12043fc8bad0ffe30620a5c0a300f2103c0e7411180f2073c02381108217053417f810a822301e40518d6a821704442f385190061028e03c80978092073a03ec0970146062403e816900f2025c05180eb021613840a584810096302460780e50586016a0a5c4db09c2012c6078c0d08ba302a085c48100960494604810b0ab627f44fc814b181e302c090821b02b230320a5c0211815052608f818d030e09aa03ec0a300fa05245ff407d829205a403c8097014603ac240807d034e062c0c681870296098c5b741a7824a302203ec14902d201e404b80a301d6120407f8c01086e069c03e8b6d0592061c3e741a7886e2db4240811f05921f3c0c18eb0816f120435e841f0bc618743368e21016d05a605181688313012c5ff416980f2042c0e7814917ce15741cf8139022e208c58c41498096025a075c04b1805034669581ed1b91028e04b8079021603ac05180d10292120409f804b178603940d94149827e102c10f804b0c6218ac2f0866d1c4238bc05b8d9e81a30524205804b1b91028e075809700f2042c2ad80d1029205a417480a3090204fc0c581891c1105a603c809701d603440a4804b17722eec21b80ff162a038c1ca8451178905260258bbc81a303ac09f80970216156c08f804b02d212044ce862d0c6218ac2f28df90bc219b47108e2f029202dc0d582e9133603442af8027059a069c30841ab9b4a36542d082e30c1e36820b4c09700f206ac0ea40eb812e01e408581cf01d605a41cf81170aba04e4411804b162905a60258ba481d7025c03c810b039e012c01481df04460e7c0f680eb1b3e045c0b48b5a81d701e408581cf073e045c245809701d62d3c071892d06923692075c0790216073c2ae839f022e04e4245809702d203ac5a982e904862d7c26d839916b9090e5ae839902b213845b040eb925a08ac5af8b61032a03aa0b4c0e302d1088e1118d1b059234c405684908447088c04b42318d5a2cea111c3791a6a06540a98d37053e2cea0efc04b1a56157409c839f0096045c4118b58838300a4025822b125a2d646e681df1b9d05a6164812d018102de08f82c9016e031400c827704e60ee40ca819301260dcc3f2834a81d703140d4887a812f01e408581cf01d6025c5f9816903da2f920b4c07901d6025c5f78bf508f22fcc0728121018224bc30d86171c5e076c7108e0710da09b409c80f1057a2fc2078c483087616ac35f8090812f01e408581cf01e207b40b48097038210946bc41c183da343a04bc0970792263a04bc1ed01ca344c0e08097027202ac2628d0908f20b1c1e78574812f11e40728e3706620ce404b41c19a2e137c1658d0882d335bc2128d0c81e303ac6bb80eb00f235b408581cf01e2344424581ff0aba0e7c09c8169038213b42d5857b044604da0e0cd811b0a137c18c40f19b02114c090862b1c5e03845a240eb80f2042c0e781c101d607fc2ae839f0272045c078823110462c5a118c11705d20d141188823168508c61218479046208d46ac434589da16ac1e3819684870ba46c5835d0486038c5a340f181e22fd45f8837917ee10345f540f18aba04e41cf81ff01e235e423c83cd1afa0de46bd84d514a62d0a078c39f0aba04e40ff80f1068a0f3608b848309da065c1ee81591a990d161bc8301063311e471b80e3167a0b2e23c850e81e30e7c08b848301e1065e24184ed0b561e9418c40f1968e07d45d885e1082a0fea075c1c1021603c40758be517ea2fc44f989f10ab60f6c5f540eb8ab60ba40cb8d791a1e04fc075419785d2065c11883cd1a1108c623c82e9058e0e6419b81fc832f0ba42ad8d13027e028c0d082311b1613b42d583c704a236246aa8351032d08c6240823481e3070403c810b0ab603c44f889f317ca117c5fa837917ee2fc424c8bea81e303c46bc8d0f08a604843158e2f01c22d0a078c1c101e208c41a2845302421e8c3158e2f01c20b2c5a5434586f234542068d088463344c1188d8b05970d140a94231890204fc1f240f19ac6342c23c84530c6235343368e21149d03ae229812101d618b437f80f105961794118802687cb137c3d18a53168d0f6e206844c846b08d426f8ec8838301e45f780790216073c6b581c107b50f1e21a83c687b734346b784330652048423d84d309be13644ca8d731ae206842d5883e879b04fc1948175066e24f20e0c55d073e04e408b88231681027617482930382027414443c78a9e05c43118536863316ac2768483012215ec1e6859c8603137c26c8d8e8003068406881390156130c18c800106020fbc2b1425f9a62343c12f8d36874b11e42354387886a1b421a3cd0f00a634c218ec0c701c60e92176c0471ad50af626f84e717f1097e0728a568217011c0248bf1008e01241c340ad92aa195c3314079821601e42568c1d015a0af40858079170e2f6c09f82ed165601e40858c91057a01e4085829504be32c2176c0790216017215ec10b00f231bc03c810b011212b460e4079857a02b403c42bd882e042c62484170216) (ReplayFast.packedGroup 6 0xc5b142ab854e011c155430587aa333c222830487ab0f54675444d84f2011c19f4063823e098409482d50d9e178403184a286030c042d044498592259a0fbc2c9088a12040fb443584be2ec2216c48118f62e9c1c8803c884b097c6bc406380c60062155c2790556040219fc33f0201106620c8cb709ca10f41f6441981ca10f40f9441789ca049220ac39b12b5103e072840d88fa016a1fcc04b1b4d0fde27284e71b4d0fd6167817a87db0b24240841f1c1619b417188710d690f9e0258c2887cb047c08443db84be2f121eac25d1a3500f635e8c190b92037401e43cf98c6097463743cd9922318c65a8b8709c20b32029c053000632ba0fbc1f30da60374318803d83ee00f21e3c481077311e469943b589b616e467e8003196502ee163813f01750e8664884e718f50e5665a84e11901091642c8cdc829709140a543918c1636942708d5083df281c45a40b983de02e210dc4dd0435049e093812b18b90d6e1ad8390871f0e6420982e3051a116a1b0c48108fe35d21a6c2ed18d90d265e08477177d0d1623b8d9a866b11fc08941ed88fe07b218cc04718fd0c06171828d01950bbe23c847d1b510bb6240847d18f10b7e23c847d19850a7e23c847d1b1905be0b7829e859b0b244368e131bfa15ac139411383d6044a15ec2c907a90ade23e8d04853f0a7c26b84d51b250a7e6c784dd1b210a160088b9e801b048430d863101821ba4006426f89c60ada136c4df04dd097e22287f684b303fc1ca416581fe0e3a030c16500c1092e1f68284848b139c180421d888a0912087c47b021d042e243810a8437135466341ed84c21af20c7c48108b1062616483fa82ff08d464440cb9c2a092a029c00300a611e465840538006014c640407d804232c202ac2f11961014e59580e7057a0fd465a40038196014c0bf8055000601f403c8d3101a3011c0c440cb80a6015400180791b92014c0bf80550006120402f8b5a80a707b402a800300f2014c06882ed039d014e03c805503da2d6403c805503da014c6d780e505322ef429186150e4d014e03e805500f207b40bf8003177a032c06880528197039439386151bf23b540c78483087a0bfc0d484e107ee032a0f6c07d01ca05fc02a8003043607b410e8d1b04b234dc12f81a909c218942378eec84b303941a682c91749087610d821d0352250c0d88d3283db05fc00181ed0487011c16f421d9a461fe469b421b81ca081e240805a8383047c0f4892e831f373c16187f91b5d062e0d68b4082ff05fc02a818b1a1e2eb402a80791ad6000c6bb80e500fa1c9c08f861512863b1470681a10272091c0e783b51af1062e02a8bad0916015403c8d6b000635dc0dc866f08c235420bfc18b00aa000c03e8d771abe03940aa828d02fe343c6bc85d31aa100be01782048317015403c8d6a82d31894361820680ab012c02a4137843a04da02ac07d02d201520c4c3b3039d015602a8189031e062c5d3818f0312015403e8079052601240e781c10902077c7068df914a2086c4a241df8cce11cc76f41c180aa06240c78b9f031703940c58d09090209b20c5c0e503160b241a6804d06ba345a0c7c189000634446a9818b175d062602a800300f234346b68d4f01ca0a4c5d58d4f023e3afc16a841482ff05344b582ff02aa0d84461803080ab01f402a816980f2025a0aec41d031103660ff81ce812f05342ae809680ab01f402a80d90ff2353206cc05501b2000c6a98d091ab2039424084df18322e9a02ac0d9000601f403c815d02d205fc22083651162015402480a5039d05fe6b08ba901ca120416487270172186c0ed8e21146602420b4c7f91a15057606c800302d205fc240818b139e2ed44e98baf09be00840ae418b8902090a0bfc0031a2e344426f829d0826344a0aec86d02ba063a0b4c0d91622000c59c848116962d1426f80f181ca306206cc00300fa01e46ae896b05fe05544048361118625b2051c4330859000e0518003076601f202fc0e300b704ec06c40398096348a001c0a300f205a400180e30072012c6cc8d1b09022ee408f8c190316380201cc0e30146019c03e801b00f20704025817f09020964078829503be016c70685d71bf2181c13e800b0012033c06682e500be056c324803884b31204071807d086e07cc2a28a570ff22f220f9c48103e503c65dd848101c6096446f80b90272186c0ed81831c420a7c078417f859a348c5d2829501c60b24177827302fe1bb2166c437059a34d426d8305860a34ca166c4eb07ba11d469983e7036205620e0c04b1a5607046d78bbd023e204c165c2d51b95070624181c08007000c033822300962cec0ef8b14857b00a40a9422380962d620b4c1691aa201f40518079167a353c1118d090902038c5d3826d9832237c26f861505863562111c26d1a9905a603c8223057a2d0c68781691ad50af65a180e31ad6343c2408d5f086e07cc5d640f181e236ea111c223057a0b2c1668b9f0592106440942cb814601f416582cd8902062416382c917610b2e1368d0a857b088c03c82bd052a34346b780e308f604843b780e11ae60b0c30a42bd814601f403c8d5d04db0bfc08d8205814a0812111c223167212040c4826b858e2d1a121c2c90311088e03c8b4084370d440d0883883bf052405b41b38096353a0d5cedf1c56383419a82828313259c19883391c2d))) (q (ReplayFast.packedGroup 6 0x35846a68b3f0bfa01f617a8650801b017c01c800d17ea2fac12f825517dd003607c837900be00e40068d791aa2097c096400d80be00e413d80db00fa362c26f800c84f7036c13d82551add09ee13d82551ada35cc07784df041109ee12a8b4081f303e4153803900be09ec21280d684f7036c07c805f007209ec6ac81f7176909ee3d1842d03ee2ec20a9cb3d03ee2c42006c445001a2ec41f68d548043120401e8b10801b1114010800d16962ed42f0801081f3017c07c812d84aa35aa07cc05f007209546b782551ae2353c2228343025219b4263827680bf017c0258039025a36bc01481531b7603e46db412d80be0f4c02f8261025a08ee21f848905cd04b6025805f0072011c5a9823b1776312c08f87bd018a0b04096405f807203fc13d82550096017c601427b888a00e407f82550096017c06b824b16b2372c09485e104f62ef2142c2c9058e2e2213dc2d50a4d00e601c827b1a16357c02485bd186d09ee01c825d18ce34246878be504aa343459c8d1308f20b1c13d8b9f065e1e84008427b9c2219a42ef828484c3012c64d423380962f6a10ec04b049500e610e803904aa012c1c9403980720876023804b04ba16f462541e98902003411982cf1c42129c2b4868283830f3c094415189ca127206bcd9902da354203ec7a304be3562027c21d05ba013a031c4df09b23712027c03100c601f46878d6b19021ce406e81c1090605446a8804f1af101f6031803100fa348c4598d2b1a6e138468d8d33078e0b1c20f866d0c662cea03ec8b300fa018c01882610902035a027c481087e048402782c70c4215d206bc2590e720374063892f03d2035c200426180fa00c4031873901ba373c27082091b9501f603180311166328c0e08cb5060201f204fc2610592027a0f8c9bb137e197a0d5ced104f619b40d582a912a1018e02580310382054439c80dd00c607c46858c7d1ac612043d181211ace02ac6a684c5058e15d20f8c06303e2344c4598d091a2e0b1c1ae8375167107c6240873901ba22cc20c81f11b16137c60c8bb083e31e8c0908d59018218740f84419990a1e8c64440638e7231fc6868d5d1ade04840318d711a9e03742e282951681018e63f8d0d101210fc6a784f108f6156c033806317550dfe2218128809f0dfc71081288087013c021808a8133120473d408b8132022a12dc25b14290b9e27582e687df137c6d641578242055c0f143939a1e05b469543419ba205b46bf41c185ba0e4c06380d7083200c420083ef0e7203740e08341017227120e0cd39179607046bf4393818e035c20c80310726100220cc0d70062106213ec35d0ada381433c8e0704fa2c740fc8b0e820310fc08043ef80620d3a15fcdbd1ba22d8c14a80648497092c64042679a1e2eb408f82bf127e099c35e40d782a210fc05280d6814f0fbc05340d7806600b427c80d6880310040804419887e0124080440f89ce138c68c440d81de30621edcddd09ba377a018c43f05f6054401886e687ab012c6b343b189ce1eea15fcbad04c2343a15dc5b91afe135c6bd4045857e0b8415d40318062011406b42f98762100c17c8bd6849705b465140af891a0bdc057824b12c10f3e336824c879b2c940e6c29503990c1e1a183068723012c644438f89c6137c6644059836e01641c54365809631fa199c6d90f7a0b8c16086ac863b139c2718c8a860b3b243034105864204144b6430189ce2032166c4e509ce32da0b0c1610b0a127a14dc4d909c6331a0e8c1d118fd039e073829a83a3317c0e88079040f322c23b8c8483a331f463f84851902320c62f80791916138c63d8293080e107c35e876f0d5619e47298c8908762c9414c833304fd0736175841e806b0b8c01a896c8313012c0b6c2a700be01fc0148b8719220b240b68441092a168465b889f05c613946fe416d80fe2cac65a84e102da32445c382c903520d6c657838f196105b603f805f01fe0f3a03fc07f03a210dc0b6818901c6000c02d81b188fa11e46f24189818e0f545a7847d057a2c520b6c07f018e074402f816d09260ed203fc1b103a2017c153810b00fe33ac5f0844d0312340423e820719d610dc0148b970da61b3467d803703ae04ac06e84a1039a13145ec4207858e33ea0c4c10b17c20e7c10381170c3617840c48b96840f122c1cf822b022e297467e416d89a610dc47a816d085e39fa0e8c207000607446ef847d0599074602f8207063a042c180813b000607442068c1083a3000c092847d1b4e07445e54301818e0f542078b5a859b0c7402d420780be081c67c810b17c22cd467581d1172d081e06d8206855713945b14207836201fc67c824519d60a742098cfa83a30b2405641b1966a01fe12e805f80be31bc5c38c91059201fc65a83010a5901fe02f807f192210dc5c38c6f09c20fb203fc07f00be2e1c6378caf00a61064648407f80be318c5c38c6f090232441e682cd06ca06dc26981d080bf017c03f82ab03620c140718206860b12046758b970592047c12985fd021233e40c184370f9d06c603383d5169e139405b8b1480bf01fc66782a700060d3c02f8b3a80ff01fc0d88481088a096449f830503ee06dc1c8430587b62ee20d8c07f090206c412f803d177106c603f8da103ee2f1203fc30509c234dc68d8d3316760b1c0d8807f1a6106c60d885fc860b031c18243d5966a) (q (ReplayFast.packedGroup 6 0x2de2ca8d0c816b052c0fb8d18815b2d0c2718b4c80db34440908d80807b04840ab820900da05840f081e501da03a41688e4c8047137c010c1e30412172406e86e302e9007e01e8023002a003400f8021015a019c0258bff016e2db2010c04b01ae2f9a00fc01f0042032c27380b48197012c5ff85671815007e2de801e807b032c011803d001a012c6018b1917fe034c5b680ad066a3042069c9350912302c604812104b5032e011804b0196300a056c4e70bd5008e00680ad01a6012c24082e9054e09e401180eb03d61394240841f02ae19e46d0860716b903ae6d382bf1795008e0068015015a034c025855b00ce008c05ac187031a098c2028bc4804712041748dfd0d7a107c4268e2b0bd219e41ec83bb05120e8c011836d06121a7c05a81f10cbe181c55b40d3815a0034069804b01d63744272843f03da2ef2075c04b01fe0da407584e503d603e42428157039a368207cc15716b903ae6d38b631bca2f2c21f81c081a702b4006803d09d600a4025823b1b962d640418dc9087239ba056c00d007a005402580d7167602b46958d1b0772048c69940ad974a346c056880b090a0da40e640ad926a1ef469882c101590166140835100b101de6a584771a8500f6006803d01a603ac08a804b163230340ca80d717ce120403b8c0908720674062893f1c5e06dc1078c0e81a7003402580d301f2065426d810102261204174843f02620a540918065178904c6240809f1629044e2408b4f00ee367c21c8113023e2ee2089c93f018a06dc717820f1b49040608082e90262044c14a81411da201945e4870b1749050623c82890ce2384c35a8bc4826319e4303811381ae2cea080c0d71a3503e600680d300962d7c6d180d71a6a12040918de081a7012c01e800d1b32035c695843f01a604a46e540d396b219b45de824d1b95008e01280230282184203ec2c105c6196201ec015001a00f406980f900963034608819508fe01f45b640f981a61ef4160804b17fe2c646068295032a067474940d38096032e01c8be6807b00f4065819501a6012c080819501f2379423f807d178903e60ca86a717962d8c16a80f88203369c23f807d1771034e0658195001a012c069804b00722e9459d8295047a34ca069c0391a35032e01e80cb009600a46f4847f178e047c21f8113127e06dc27740cb809600e469a403d802a003401e80cb032a1ef416086d905c60eac02580d301f21ab45dc40f9823e067a069cb4f10762d6c0a780f30d5e010a065c7bd05821b641718089009608c468d403d807a012c6f0403d801a005401e87bd0756048407f84890fa609e40ec82e102621024151804b16be03e45e380370e8500f604484ca8043012c58c4015807a00340108015179e04040658c35163a30ec5bb811f01a630f449a842f090a200c622816b188611fc13e40cb801a005401e8b1d0042310461a8c3b040608843378c430c3a0e2c06e88df16ed005601e8aaf001a008401e80cb002a008407f803d00922d0c5d6811f087e35440698d77126a35fc23f8266829711fc23d8d8c82470ba414a8702819701245a18d6b1aa20ba414a80cb058e0562077cd711ad6080c6a740d392aa162c50a408381de0bf41d380d30c29005601e8aaf007a00840248b43175a00dc21f8d79023e35ec23d8123036e052c6be8ed1010617840378014804300f40fc8021185d08766ad83791aa507e601e80d70779069614c81a483ef11dc68941e980922d0a0acc0491af105460f5847f02a100f601e80da82a700a4089c43f06b100f6006803d008e012c62481131862054c1218439126a2de40b581ed18ad054e62981950845046e23f81f8822b139c2554113963e0a5462440f996be0a546d140db808e040201ec047004300e4080400d804200341308c7c801b008401e825518fe00345bf8c8119160fd4642403d8042095410e4021804200f40068d5f01ae35a468583b1175210fc0f6403d804200f41e9407d83f2047c7214011810e2b0c008403d804200340258dbd00fa36bc06b8d23177611f401e40d7890e045203ec021001a012c01c8dbd1776012c6918d9508fe07e43188b530bc200dc6db805f82560b5400b403f88fe00f627281128073121408a4021801a00e402f802117e22fec271844503da2daa010c2550042017c01c803d007e07dc21a403f81fe01f45d5811f006e046c01f8bab05b604c46b782d50e8901f60a98b40807b00e412a805f001a035c6ad836109c6353c01e8ba68043017c03e8039088a09540108d771ad62eb45a180ef03d235e2010c47f09c6008407c8baf0792036a07cc47f09c60084206803d1ad900860108b4080fb017c01c800d176e361c12a811f088a0d8449f8b4d01de06dc47a8c1880bf095402f803900fa095412e8b9f1a1a0fd4689407d8072003412e8d18807301f40068255007211fc025816d16b2035c5de811f03f20b2c12940db930a285203ec2550096017e12e83928073012c1a0400d8072017c0068c7d04aa31fc64080db0831003602f800d1abe00e4006805f1a9a03e403e8d5d1ac62a2c547855b02420b1c3d18d6702b235941a1804904bf09dc087c66d021d01f66af89351aca2a2c547855b068601f4024810f1ac501f6336807d04ed03e602f800d007203e46ae8d4d1ac6358409082c70bfa2cfa07cc05f001a00e46b18d5f0242) (ReplayFast.packedGroup 6 0xb2408b801c816f02dc24081b4816f16dc025800f08922dfa04fc13f04ad010e00083850086024423e829b06c60b8c0bd839b083e1a3c21e828b06a20cec07d82c9001d02460258c8a8087012c63f8255009631f4000c00d00860004631809100f2328c1748c91013e32c41ca8398813f01e4651805319220ba42d5817119620d441cc82c70d35024664082cd192202dc64882cd196e03cc24280fe80030004034c00d0279015602581d0800303bc000804b05d2322426f80548003010c077809f05d20364025809100d20002048c38d0122076c6338c7b0176321206cc04301de027c17482a701b2012c000841d00a900062d5843b09060ba41538279056a1e4c33f83511bf2093c12881710001027e025809e81df03b407c804b18fe0e3c24280ee81f3010c13c800d00960744217892b18fd010e006804301f2318c03c8ca305d232446588399076a320207cc00d027a03e402582e90b6e015206cc38d073a036404840f9808603b603c836480d31204633404380d2010c00680ed18c632dc10b8c6e80d301a402180ed01f103fe0e68b2a81f3324465b8487059a2cac0e680f388ee32c2076c04b008501a60218383059a0ba402582ad1921010e00680430a2e03b4640829b18be28bc5158c8b18ce04fc23f86bd1c6e382452d8e5303c207940af8355037a01a2076cc8101da0a6c24380ef98f6081c1e640ed99020a6c0768083083e388464283a518fd03b664b83af191d03ae1748e2a813f0ebc6454043801a03b407980ef013e010c03e841f0d1e19b433c848506ba2bfc17180f901d63a3c1c682b912a103e6006804300fa1af42e48c61192631a409f82a481df010c03e80ef18c503ce07680f301f2027e2428043192a33246608477013d03e61ae8c7b01d603e41718e73118a0e34160831281f30d0c14186710cee384c346827704723a3a075c0eb0ede0a5459740f3970e32dc6598cb1021a19b4648824d165503b60218083083e38840768c9519560e9466040ed8106107c71080ed1922328c1d28cb081df32c4637816514b503b611a8c7e81d7331c23b8cbe81b70a640e5409f839a2cc202acc7b07323212021c21b1992135c662402588060b8200ec39704ed005627183ee8027136426f8daa801b010c00a8c810026322c02a8c7f073600345ea82e901ae319c2af867f0bca0864644812f02722c9431e80248027010c00a80d718ce015463f8c7b17aa003424082e919020074641809f06f2004a04fc48102fd015600a804318f6035c5ea800d00aa319c645847f1902138c2428b25052a01cc5bf8c83006e027c644838b1446037464380090cae1fc204fcb25052a319c1eb8c8a80ab010c00a8c7b1902003459283330619010e02180150465010e00a8043013e0154166800d009602de65182e90559027e02a801500860b34006804b01ae2cac2428cb718de11fc0e64055802a003a021c00d002a0154021804b1946324404f85bd18de120465881231655027e00a805501b6010e0258047183a053c35783ab01e6010a02ac00d002a027c26984e70742054c02a409f802a25740068015013e090c2de80b70096328c63782e90902242a05bcc91191e31a42408235109a0d4418a8c9480ab32bc02a8ca2813f003400a82430db21ef417182c10096003c41d8cae8133026403a8c6c81070b7c6568477194d01f63518c7908ee31ca03ac09908f231ca036c2ed069a11fc656406789ce13945e5405980b211fc23d8da880b3347423b8d20804719bc33d829309ee0a02010c4e51ba1007e27382aa802b008c010801f002a00345f889ff17d601645fd826f17e901661538b170b7a117c3b78bf903be38342eb80588047007c0108bef002a003458b8bf113fe2fac01184850b8e2fec0e6847f01ae2f92011c02317d500f66c3847f1a21008e36c807d0f790086006801f002a008421f82e9004600f46aa80d71a26120404f8bb0807b0ba423c81231aa208d46ac803d1ab60e6c15a8e210e160dfc684403d887e16f42ca8d0880472cf45a38b4305e20b1c23c8235168a266c5a5867d1c261b1c708807506862d22010c43f003e003400a80211682353c6b78d6b052a008c6ba84770ede35cc38580b6804710fc2de8d0d004611ec09086ef1ae5008601e84f1003e003400a848500ce00840758295007202d40368d791b1a138c3b780731b16079c401406d816a0a5424280ed00da343c0418d77144623d40e6406d890a13c421f84e300e603bc4018a230f3e01b437740ef852a1dbc68b81290cda09345da40ed9afe34643b780831b26288c6c340eb887e2d1c5a1837b169a02b42038e051c5e381c01c86f11671008621f8d5501a600e40108d0880cf10fc2ad85bd06f21b643de82e30582019c41d8d771a223604036802308f61bbc6c24067967a355410e80831a1100f60068015003e03ac033803d1ae2353c6b78d6b1aea05dc1a1847707e22eaa01ec485007a00e406580b5039900f60658a871ab635546ab847700723424041803d174d019e033800d0ab616f40768d7115262a5c6b780ef021e3432076c00d0db21ef417182c10d5a16f421f8d091aaa3544011847b02421bbc6ac40eb96822d1c5a48b3d16860d0c075837b169a16141f88b1081d726ac4d780670ab602243de8b390582097a074cd6b09c635d2069cd5b09c63542065c1c70575)))) (q (q (ReplayFast.packedGroup 6 0x2d5a03dc43d087610cc21f807b011a0a4c0548001198a331c3b78079012e144a054c08d0526000c0728df10c4e3642046ccb9000637b203dc07b0096360a03dc29300f609b43b78477011a039402a408d8526189c6c4407b89c6109c662809f1a8e03ac6eb847d06590076219843d087602a403d84d90686023400180e501720a4c25a841b102209244c581950cce045c6fc8ed31b2604e4081801d01a625bc68b40b9809610f421d8d67068604d421e8b3e811b0d0c21e843b011a327c09a8b28811b00041a184d9087a10ec219843f05260fcc1ae8b8d1c720154153808d0092041466483b3184101ee21980a9087a10ec21f80b901be01ec65a8b2b01b6074203dc4270006039403d80eb023237ac04f8d3682330a4c51a82eb0d8501ee6e7807b035235aa04fc09f00d103ae14984270d21037e21e843b193636ec07282d701be0f8a05cc05302de02e464d8dbb1b7a08b430e8e3501bf06546af40b98526014c06f866d04ea014c05c80df854e1b0c20f847d113e2d8c0d28dea81730a4c33c866d115a1ad44368edf1c5e1aac58a81ad091e32d2054c43d087610cc0548caf1bba36d400184d51bbe2d6c07182950172372423e85231dbd02e6219843d1b6a2d6c14a8433195e2d6c0718003084e2f0c0158c09006e07740048d310bb207d2054c43d086602e4054408d88fa023205cc4330876109c05c8b651976000c6f7801d1ba6136403840b98866088403740a980963582038c0031bde12dc0e681f508fe34f2037c04b168901a623f802e80830f0c02383e68077139c2728d00805f009c12a802f007601a435e861d0082000c03783c901c101be5a68b4104d605ea034c02704aa0104017803b004e000c05680e3004223d422084e303e62eda020c027025a00bc01d8041000635fc0c78d788083009c017803b00d22fc45a180e3008235e2034c00311ea210c00188f5088235ac5a180e303e62eb201dcb3d005e2e9c0018091086100be0138001190201240178c16804f009c5d4806900761af42e4806f0006009c08f810714b604e40548bec80df009c6ae80270076000c6b4816500d2063c6b1405f85aa059c02f4069804e31f400183b11abd00ee63e802782ca01bc01d8027017203ac58b4027804e21b471783c901c201a403840b99dbe37e420f85d90cf2038c2328c1916d501c60f48b1c807700ec037800302ca01c40a980b901de102c06f84d302b103be2e385ee8173000c0a9807101de05ac02480ad1afe038c05c40ef8006054c08f80ef104602b2077c8f50272121417d86e7087612f418f8044810b082c1a54071800600840a982c9023e01c404280df8d32024e2718d86810b23d422e80ee80770594037803b012621b4717841f0cda037c042811f14b6038458b40eb8792296a06fc003005502165d98bad04062c4201dc16500de024c013ce051c0e000c0138d751756047c1f28a5b0dd6076c5f7808504d1009e001802700762edc0c78bb0804f3b7c6fc8e051c0e107c710856f0cf204fc52d82e901d60a244cd8e6506aa260410f811d0232009c1dd83df05220a3c11381bd13a6273c309409380de000c065406f80de059420f8093090a12dc592409398fe01bc0b28b7f08923202037c4d3018e01bc04982a702b20742049c16516fe01bc63f82c90126320426f827119120a341498c83070e037464282c303f5024e18e8c8080df16dc640403b90da38bc7028e07083e38842f0811f1832147416480170032256c1f280e1018a037c172803b00de0efc1098133012505a61c7880082cb03e45f580011aaa000c0488328802b00546d284dd1b4d03e663d8d4d0006024416c8b3d01c63b7c1db8e371c1a068407c4159885e056203bc47514460de403b416189ce1a6205ec47d0179057e14e84490672389203dcdcf1b9a37244cc8b5880571214034807b0dce02a41e5802b05f1028e24380a282b3121405140ef81de35e2034c2fb0dce01ec034820482af04e40544153976e138c5d6402f814a055417f802e829f1994126414b840a0c844b6414185de05020a3cd5b08ee35520a0c3451b3904c614f8d6f08ee35d2097c241097100ce6b184771ad100b6019802d06360e02094cd3b08ee34fa091cd4908ee3502090c04b1aa5029e0258d568137012c6ad408d87361632042c08d010a026c05383ac822b0d6c0d0822482270b8c26288d4821f012c691847b1b6d0416655848118ed03ee07d847908fa370a074c4770659008607484e7004104060258d6c81ff012c6b440fb9b6211dc6d940f98272091a079c04b1b0d03be27184e71b1903661718168812b012c04a40d39aba35cc0c58d6c81930a8469140bb809634e200ec47d003902de26c8306813f11fc20b4075854e01d2048c3f701a501a6208810480bb103c405404f98c6010e027800c800300040a3401d89c612a2000c01d0086328c000805c8087000400e8c9b054e092a00ec06900020e1412a83650086007404883790096003c1868b2519060e7c14e811701922dfa048c0b70086007404f847d0121027e025800f164a2dfc04f867f0bae074c6418487085e25f4269804b001e322c2648c84808709540218364816f09541b2409f991631ec20a8b7e8087012c0078b2518ce2dfc6428285006e027a00ec04300f20d9402180b70096003c1868b25190e2dfc1cf80370686) (q (ReplayFast.packedGroup 6 0x1b4001806b063101b6037814d0aba01b4020406f80da0004001806900060052036c0f5001901ae23c803d190901a623c846680c723c4046405580aa2cec23d8b5c80ab012c2348b38802b0054678404d92be308a01ec03d000611e44b9403d809606c2013c0e502760624092800308fa009c1fc847d01ca0a9c001804b18220274037402781ca111c1538003004e045c4a18ec50182068409c86151c1a012c121824700dd009e23e848105e602ea011c04b19cd00560258cda8027009c009804d004610ec6488003002a369c04f8d1b084e03a46d040278026013402a8069087a0134009805500c610ec011802700d6137c000803d18d2120476f852901f101560268013004e10f42ad807100020154036804b01f101c602680130046009c04f82ae80d7325468f8003013e36b2013c01308760c9c009804d004e0a5c034c0030135018e64680031b2d00f60098055191d009e0118013009a109c01381b3045a012c0dc8c7a804f004c21e8427009a008c0288001009635340dc867b00f6251a011c013086604846cf4013809a10ec2198023004e000c0098ddf07b637740318d31007a372423e8d7703520edc5ad406388fe01a435e81a903d6172431c80bf08c500f62198023002610f46da804d004e109c24b8b5a802701340138003087623d4013804d01ca000c21d843d0046004c2148421007a018c035834f018603c41498d2280d700f40018427065a01bc0dc806a80df36f423e8dae80d71b1433780e50526118413a84571b9e0cf42868615014d018e035843b087a004c0268023004e00f4001806f00c6027c08f840b1d8a055c60840639a6e29e418580e509e2018c3128a571a1d018e14986790cda29441ab827f1d7609d41f0806280df000c0478dbc80d710f4009804d0046009c01e842701d623a402885d91802074c5a9403d807a2eea029c4771b6d00f607280030852108414980c31796027c23e8ba501d62ef2013c43b0046013465a8433195e000421e8c9b165606b4333806b05821b9c651805302d2227c76f4023804e10ec1c88027009a10ec2198003004600f46f78d3d009601a201ec04b1a2e000c04f8d9280470134001803d004e10ec219842700de01c40dc802280e337bc6e984e308fa11245e6406f809a000c01e8027087610cc21380eb1bde138c0388b64807b009c21e843b07a9009e026843d007a009c03780030002053404b406f807a01bc025843d00ea137c6b4847d08922ea203ac43d1ab901be21e804d007a009c028800109be10f42198427009635840dc80330d79009e150806f0006009c23f80fe80df31ac03780278096009a037c48108fe326403c8ca0807b0134009843d086610fc1ae806f007a0a4c1598eb70ce20cf471786ab014e0284025807503a1029e71a80e50322115c2a08316814301bc0008051029a020c04bc55d061900f60268433007a000c504403d88660134037803d012e000465e805108fa329204bc42708660134037803d012e012c24b8b44812f03cc23e8100807b00f4001807918e21204652403d809600f2037c43306ba137c3b7829511ba01ba02acc91087a10cc21f82a700a9023e04f83ea811b31ac0018d2880e7137c2738ce4809b01cc21e843b086610fc025804d19b2335c66f8ce519b6137c1b78ce0809b01cc025843d087610cc21f808d19ae336466f8ce500820a4c1ae876f009a11fc16087bd19cd0236039804b087e332c039804b002610f421d8433087e10a4210805119ae336466f8ce505260d745998eb7067a066c0004073887a10ec219843f084e33ac6778cff19f20a4c0398ccf011a33c4175808f1a0215b423b8cfa811f10fc214849b00810236219843f19f210ec21e8cef19ba21640464073887e10cc21e8cef087633fc6758073172e33c42408ceb19f20a4c35a8e13041e3372039c43f087a33bc219843b00e611ec67d4073884e33e4122807280c70c0c169823e803b33ec23b8d00802710fc009801d19d633f40318cf1087e10cc67c843d19de10ec67f84d5011b0dbc67d4063887e004c00e8ceb087e33f459a843d19de109c0318d01096e043467d40638666010200ec43f00260074530843b086610fc046808f087e10cc031808d0142025c21d8433087e340c40886670cde175c30e8b37087610cc21f8d0312aa28541918be2814310fc21d808d18ca10fc219809781661b02047cb9901662e72046c43f0af9018e21f857d086610fc36084d9068610ec21f82930166334c71c847f090201246838cf5107a05141b3401d802610f421f8a5e802710f421d8433084e00740318547003a10ec2138433087a018c053801d0876109c219843d00c6004c21981208027109c219843b087a00740318013192a039c5934013803a10ec2138433087a018c009808d0876109c0018dad013e347c0728b51053207d40dc86790bb21b1435e82810016002422a847701420d4c0e2808e811b03942138433087610f400e80630096092403dc43d02f1018e6ca8c911b3e36946d180031b4e027c68d806305322d3a031cc911b3e039451a81b90d890076219843d087600740318db91bce376c6598293000603940b18de9013e34d40758dcd08fa21b476f86ab0391018e00e843d086601ec6df843b00c632740018dc7013e349c213808d08ee3702046cc9d10da1af47178e530a66) (ReplayFast.packedGroup 6 0x50c00d8331006101060c28cdd015601ca002c00d05aa004409386170cd20314139827706e6019400281730082085427381510101001636786cd0bc2003416a86690022049c30b8273018214ac25280051665010630b80c50182070c16a866904e605cc03d8215061e1b6c3218198801b00440938041005a0b54029807d011a018c02685e10d6e1874146807b0182070c03083fb02aa0032020c2d501a201f40468063009a1adc30e807b0182070c030403f99ba00fc0a48b96807f33745cb8cfb0082078a017c2c902ba02ea016c04300e200b403a802f0012012c0178009000601bc01f8dbc80eb31ac0728c9a80df14945dd402f818e00b40178d22805b01bc042808917520214008807500f2123463e83b1005901d60428c7d010a0044001808b00fa1a046ae80751ad1022e0088003076102266af80858096326c00e8b5280eb0e6c050406f8a8e3652027c04b009d00be025802e80cb13cc27a809c801b00341f4405185220f14042404983320d2c2e78640808318742e48389030602fa01dc00919ad00e60048c5e805f02e4685402d802a2cfa012c09b0021005600a8010803b035c0084017802201e40128e72802b020c088803c8023010c017804b005a2ccc0008017003a00541f482e917220044670402d80820294243814d005900be66e802f002e007400a8029172e2cd46758295059209cc7098913014633fa017c02f172e33ac22780d9005e33740278017003a005404f805505d2037a017c0410096335c00e801514e2113c00b802f01860e6c011839f03fe065c0734017803a005c19f80490071005e01c813d0072007400a860103de00ec028839f0046012c05e8b3319c201d400b4051803a005430081ef007200ec04c844f022e0144011804b017a2ccc6708017972219f40be85dd1c5e08dc00b4051822e007400a81ef00e2122c1158189166617f466f403b8072007400a838d0736008c1cf81ff011616b201cc071003a036c00a401d803a00e45cb801d007233ec01d82d519d500ee00e803919ba007401c8b35003a00e402883e9009e33ec09583fb0082177c044803b00f901560ca8062803b00e4530804b091a01040448b330046138c064801c80630034018805500ca005202ac255001a00c466e800100aa047c0378cce80ab00340188cef0912000404780c51d2638bc02a8029014624b467f408f801a00c40008195089e023c1bc8cf8811f061c04b4065801a00c41f4800101b633bc1748065051a0b24053867d1c2609dc00d80311c5e20ec047809f065633e412280e90182031406e84f5070e113a074c12b19f5039e1e88ce4815b25b40a58205064a0a1a00fc01f0159030e26c80c281cb012c004402380463402070c5af0105037e08b82f307d1036e0b68cdc804b23144b083cb0049034e0698b7e81b3136437240d781c6016a05cc00919b1024e34c81610125021e2738cca806b38842f082cf0a5600d4043402f868602e2004c009005d034e004815e81a300240a740cd80120af205bc009016d032600481cc818700240d540bf80120f9205dc009089102e6004858c816b002471c405b8012016a059c009076d02c600480fc8153002418840a78012266a051c009041d0286004895a813f002428e40658012019204ec00904c9026e0048124813300241004097801218a204ac00911f1023e00481fc811b002435e4083801221b203ec0091c0901ee00484a080ef0024084406d8012041a035c009060901a621780a280c70024484405f80122a7a02cc0091c6d01566758cef052633e2029c009083d01360048ea2807b002476f4033801204ac02f40318006000200ec25519b10026021801d006600240378030803b00cc021806d0066010c025801c8067002403c803d04aa00cc0298dbc806700f4004825500f2012c019403d80aa00240188475007a07d425b800900f201346d384771b41013600480790096051a01ec009006200de02880008063002402a8475006e00f40188079009a038c02c84b70c3618940708103019900c6018803708f633ec01b847b006200f402a847f1a0a002467683330dc10136004807900f900f6004803708f609546b1800904aa043a01bc00904aa00c401b8063199900de01e8059006200da01ec03d0062002405a8079199500f602a8295006200f4004804d06d201a403e80e30c4e01dc0588122809b015403c8333009900f6004803d04aa032201ec03d025200c4034807d00aa0a6400484750026016425b80d9041901a666a847719a100c60048031001900f602a800905620ccc04a8346806f002403c895880130024021806900860054004c009000602640358c7f01a20002004c009008600da004c2c5001203ec08584af00aa020c0a080e3007a04c41a481d703a900f601e8130806f00dc23e84791a0900260a0800900aa0a54021841d006e104c15b403799ee11dc679400980aa0b1423a80830282038c14a807b095e07d433c85d907fa002401b834880f7015414a808301c60b1423a81a680db339c23b8ce080ab01540368b6300960dea036c47708962d7202ac04300aa01b403c8089166a012458d407599c204ac5c8406f81120102036c06d00aa01bc00180010216035c035838303a101c666c804b19dd01be02a80d700de11e400a406f80aa035c233406d80aa01bc0a6855d039e))) (q (q (ReplayFast.packedGroup 5 0xb40128019162a00840198c0a80330354179811700c601540c9811702da00b40238b1500a619b42f082c90d6a00640288094802f004400184e711ea032c03384e502da009c6ef802d0a9e10bc010805b01de037417988c1034604da009c01100160354001801f0446004406a80830d8e014c243801304aa00b401282eb051a012c5ad8b1500b600a406e846d098a2d7409582d500f5002e5928b4300162d04008801b005a121c4998b451686005c5888b49016e2d1a00bcb430022006c016800300d2134c0298679090e288c5a58aff05c610bc24380131ce6005c02283a9099a04ba010c2e90022000c04f82c91076134c06580690125006e12a8b411686002e0178b10800f003400d800b005e00440038003003600745db826f1761001e00d804b000e006c05d8b7e800f001c016801b09a6139c2db831d09160f740698c8280170034003802d0022002c001802304aa0082011c01101c6006c04180591c5e04e4060811712de012c6b780b11755002e006801b002203b40068007005a0004005800d06ca006e01180070035008e01180310856134c00a40318022008c0718003000e00b401880211ad602cc0708195035206846e68dcf09260892018c007004600b403f8031002a109c0668bac8063001c016802300fe004400188f5019635e424982c7022a024a011c007005a092c003802d0022000403c800b806202ba003c295004600dc01d8023052a004407180070c0e01ac35686710cf60f042ea8e2f1ca6002c02b80c1019e0ddc0df84f5042206040244007802200ec011804d052a010413983c1007a185402b84f501c6001c00585d90baa189433880f7019e0a0411781bb0a4206041b583e1007d013614a801101c6148a020c0e3052a199c337866d1c1a175c6fc861d00a60a0400580cf00ae030427a836b07c206fc290818104220d7c32a81988077008c14a8011007614fc1ff80e3016a158441e866707c2175c6fc800b01ee033c1b881bf045e14840c0803f86be06bc2e8869c8077008c14a8037806e0004651814d00260bcc08b8cb1058e02a408986ac80470a5401180b500460a5419b8eb680470cc414a832b00bd0036011800d0369008e637800d801a008a018c2f70159008e02180051a1e016c0718b3a801b010c002800300ba012c0218005173e2ce40588d12800b0034025800519c10036008803f199d0016006800519d6012c01d401b84aa00b2006c01112b100160028011171e00fc0258b91000b00340088005010e333a002c00d05aa004409380050bbe381c35b852b0e5601b405f817300f604e40ad82290aca131401180411d5e01941be86f70c6a) (ReplayFast.packedGroup 2 0x2e1c0008259196200d40298631031a01da006c07900560002005c0e5000f0034003800f1aa2002c00e8b4e801f012c0058007001a004400180911aaa003c6a7848d002a2cf2007c00d0022002c00180071ab602441cd8e31174d002e0078007801a001c005804b00160354009801701061b1c02985e102da)) (q (ReplayFast.packedGroup 1 0x2d8c04685c902362c52005c04b0011000e0028003000100260028009000d001602180050003001c0218039009e001c004800b001a328c0038047183a) (ReplayFast.packedGroup 0 0x1000a002406b80030012001c000800b003e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24045 : (runProg 6 (evenMask 217) (s24045,get4 s24045 0) p24045).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [63] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6511 := (m.poolC false [24, 51] [63] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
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
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h66 h74 h75 h89 h105 h118 h119
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u68 := (R u74 (R u66 (R u65 Z63 65) 66) 74)
  have u70 := (R u74 (R u66 (R u65 Z66 65) 66) 74)
  have u82 := (R u74 (R u66 (R u65 Z69 65) 66) 74)
  have u98 := (R u74 (R u66 (R u65 Z70 65) 66) 74)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s24045 := ⟨⟨⟨⟨⟨⟨Z158,Z5266,Z158,Z158⟩,⟨(R Z1513 u89 89),Z6148,(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨(R u112 Z2473 112),(R Z7138 u105 105),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3452⟩,⟨⟨Z654,Z5416,Z654,Z654⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6476 u118 118),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u49 Z2700 49),(R (R (R Z7515 u82 82) u89 89) u105 105),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3665⟩,⟨⟨Z1044,Z5541,Z1044,Z1044⟩,⟨Z2025,Z6672,Z2025,Z2025⟩,⟨Z2973,(R Z7617 u105 105),Z2973,Z2973⟩,Z3880⟩,⟨⟨Z1258,Z5809,Z1258,Z1258⟩,⟨(R u112 Z2274 112),(R (R (R Z6949 u70 70) u82 82) u98 98),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3157,(R (R Z7718 u89 89) u118 118),Z3157,Z3157⟩,Z4957⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z5322,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1558 96),(R Z6332 u118 118),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u113 Z2506 113),(R Z7409 u82 82),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3500⟩,⟨⟨Z740,Z5453,Z740,Z740⟩,⟨(R Z1865 u98 98),(R Z6511 u89 89),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R Z2757 u50 50),(R Z7538 u82 82),(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3735⟩,⟨⟨Z1102,Z5620,Z1102,Z1102⟩,⟨(R u112 Z2071 112),(R (R Z6788 u68 68) u118 118),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3015,(R Z7651 u98 98),Z3015,Z3015⟩,Z4755⟩,⟨⟨Z1360,(R Z5934 u118 118),Z1360,Z1360⟩,⟨Z2315,(R (R Z6972 u70 70) u98 98),Z2315,Z2315⟩,⟨Z3224,(R (R (R Z7749 u98 98) u105 105) u118 118),Z3224,Z3224⟩,Z5068⟩⟩,⟨⟨⟨(R Z403 u70 70),Z5362,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u96 Z1602 96),(R Z6377 u82 82),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u113 Z2615 113),(R Z7441 u89 89),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3569⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5477,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1924,(R Z6560 u98 98),Z1924,Z1924⟩,⟨(R u119 Z2838 119),(R (R Z7559 u82 82) u118 118),(R u119 Z2838 119),(R u119 Z2838 119)⟩,Z3794⟩,⟨⟨Z1162,Z5707,Z1162,Z1162⟩,⟨Z2141,(R (R Z6831 u68 68) u89 89),Z2141,Z2141⟩,⟨Z3052,(R Z7679 u118 118),Z3052,Z3052⟩,Z4802⟩,⟨⟨(R u32 Z1420 32),(R Z6006 u68 68),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2359 48),(R Z7015 u70 70),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3318,(R Z7788 u118 118),Z3318,Z3318⟩,Z5118⟩⟩,⟨⟨⟨(R Z590 u11 11),Z5384,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1652 96),(R Z6424 u105 105),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2671,(R (R Z7491 u82 82) u98 98),Z2671,Z2671⟩,Z3619⟩,⟨⟨Z991,Z5502,Z991,Z991⟩,⟨(R (R (R Z1976 u70 70) u98 98) u118 118),Z6620,(R (R (R Z1976 u70 70) u98 98) u118 118),(R (R (R Z1976 u70 70) u98 98) u118 118)⟩,⟨(R u49 Z2908 49),(R (R Z7583 u89 89) u118 118),(R u49 Z2908 49),(R u49 Z2908 49)⟩,Z3852⟩,⟨⟨(R u32 Z1215 32),Z5751,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u75 Z2224 75),(R (R Z6867 u68 68) u105 105),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3109,(R Z7699 u89 89),Z3109,Z3109⟩,Z4871⟩,⟨⟨Z1475,(R Z6080 u70 70),Z1475,Z1475⟩,⟨(R u48 Z2406 48),(R Z7100 u105 105),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3378,(R (R Z7824 u105 105) u118 118),Z3378,Z3378⟩,Z5171⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5287,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u32 Z1520 32),Z6300,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2477 112),(R Z7152 u105 105),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3458⟩,⟨⟨(R Z667 u73 73),Z5423,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R (R Z1815 u67 67) u97 97),(R (R Z6494 u89 89) u98 98),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u113 Z2724 113),(R (R Z7520 u82 82) u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3684⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5576,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨(R u48 Z2041 48),(R Z6688 u118 118),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2985,(R (R Z7633 u89 89) u98 98),Z2985,Z2985⟩,Z3884⟩,⟨⟨(R u9 Z1266 9),Z5814,(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨(R u112 Z2285 112),(R (R (R Z6954 u70 70) u82 82) u118 118),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3165,(R (R Z7724 u89 89) u118 118),Z3165,Z3165⟩,Z4969⟩⟩,⟨⟨⟨Z336,Z5328,Z336,Z336⟩,⟨(R u32 Z1574 32),(R Z6356 u82 82),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u113 Z2512 113),(R Z7416 u105 105),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3515⟩,⟨⟨(R u75 Z768 75),Z5458,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨Z1873,(R Z6524 u89 89),Z1873,Z1873⟩,⟨(R u119 Z2818 119),(R Z7543 u82 82),(R u119 Z2818 119),(R u119 Z2818 119)⟩,Z3759⟩,⟨⟨Z1112,Z5646,Z1112,Z1112⟩,⟨Z2086,(R (R Z6797 u68 68) u82 82),Z2086,Z2086⟩,⟨(R Z3023 u51 51),Z7659,(R Z3023 u51 51),(R Z3023 u51 51)⟩,Z4767⟩,⟨⟨Z1375,(R (R Z5975 u68 68) u82 82),Z1375,Z1375⟩,⟨Z2336,(R (R Z6983 u70 70) u89 89),Z2336,Z2336⟩,⟨(R Z3236 u55 55),(R (R Z7762 u98 98) u118 118),(R Z3236 u55 55),(R Z3236 u55 55)⟩,Z5079⟩⟩,⟨⟨⟨(R u9 (R u1 Z424 1) 9),Z5368,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1607 96),(R Z6390 u82 82),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2645,(R (R Z7446 u98 98) u105 105),Z2645,Z2645⟩,Z3579⟩,⟨⟨Z941,Z5481,Z941,Z941⟩,⟨Z1931,(R Z6574 u105 105),Z1931,Z1931⟩,⟨(R Z2864 u55 55),(R Z7566 u82 82),(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z3811⟩,⟨⟨Z1186,Z5717,Z1186,Z1186⟩,⟨(R Z2158 u10 10),(R (R Z6836 u68 68) u89 89),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3075,Z7686,Z3075,Z3075⟩,Z4812⟩,⟨⟨(R u32 Z1431 32),(R (R Z6045 u70 70) u82 82),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2364 48),(R (R Z7020 u70 70) u105 105),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3328,(R Z7797 u105 105),Z3328,Z3328⟩,Z5140⟩⟩,⟨⟨⟨(R u9 Z619 9),Z5389,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1656 96),(R Z6449 u89 89),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2675,(R (R Z7502 u82 82) u98 98),Z2675,Z2675⟩,Z3635⟩,⟨⟨Z1001,Z5508,Z1001,Z1001⟩,⟨Z1990,(R Z6632 u105 105),Z1990,Z1990⟩,⟨(R u113 Z2921 113),(R Z7588 u98 98),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3861⟩,⟨⟨(R u96 Z1229 96),Z5775,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2242,(R Z6889 u70 70),Z2242,Z2242⟩,⟨Z3115,(R Z7704 u89 89),Z3115,Z3115⟩,Z4903⟩,⟨⟨Z1483,(R Z6096 u70 70),Z1483,Z1483⟩,⟨(R u48 Z2410 48),(R Z7113 u118 118),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3388,(R Z7831 u105 105),Z3388,Z3388⟩,Z5184⟩⟩⟩,⟨⟨⟨⟨Z263,Z5306,Z263,Z263⟩,⟨(R u32 Z1530 32),(R Z6307 u89 89),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2481 112),(R Z7157 u105 105),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3467⟩,⟨⟨Z679,Z5434,Z679,Z679⟩,⟨Z1820,(R Z6500 u89 89),Z1820,Z1820⟩,⟨Z2743,(R (R (R Z7524 u82 82) u98 98) u105 105),Z2743,Z2743⟩,Z3708⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5600,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R u48 Z2048 48),(R (R (R Z6720 u68 68) u70 70) u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2993,(R Z7637 u89 89),Z2993,Z2993⟩,Z4736⟩,⟨⟨Z1307,Z5863,Z1307,Z1307⟩,⟨Z2301,(R (R Z6960 u70 70) u89 89),Z2301,Z2301⟩,⟨Z3176,(R Z7731 u89 89),Z3176,Z3176⟩,Z4984⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5342,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1578 32),(R (R Z6360 u82 82) u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R (R (R Z2574 u82 82) u98 98) u118 118),(R Z7427 u105 105),(R (R (R Z2574 u82 82) u98 98) u118 118),(R (R (R Z2574 u82 82) u98 98) u118 118)⟩,Z3524⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5469,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z6534 u98 98),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u119 Z2823 119),(R (R (R Z7547 u82 82) u105 105) u118 118),(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3764⟩,⟨⟨(R (R (R Z1144 u70 70) u82 82) u118 118),Z5662,(R (R (R Z1144 u70 70) u82 82) u118 118),(R (R (R Z1144 u70 70) u82 82) u118 118)⟩,⟨(R u9 Z2093 9),(R (R Z6804 u68 68) u82 82),(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨Z3035,(R Z7667 u105 105),Z3035,Z3035⟩,Z4786⟩,⟨⟨(R u75 Z1394 75),(R (R Z5988 u68 68) u89 89),(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R Z2344 u105 105),(R (R (R Z6987 u70 70) u89 89) u118 118),(R Z2344 u105 105),(R Z2344 u105 105)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7771 u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z5091⟩⟩,⟨⟨⟨(R u74 (R Z508 u73 73) 74),Z5373,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u32 Z1642 32),(R Z6400 u82 82),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7469 u105 105) u118 118),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3595⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5493,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1940,Z6580,Z1940,Z1940⟩,⟨(R Z2892 u118 118),(R Z7573 u118 118),(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z3823⟩,⟨⟨(R u119 Z1193 119),Z5729,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z2189,(R (R Z6846 u68 68) u98 98),Z2189,Z2189⟩,⟨Z3099,(R (R (R Z7690 u89 89) u98 98) u105 105),Z3099,Z3099⟩,Z4832⟩,⟨⟨(R u96 Z1450 96),(R (R Z6058 u70 70) u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2386 112),(R Z7075 u105 105),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3339,(R Z7802 u105 105),Z3339,Z3339⟩,Z5146⟩⟩,⟨⟨⟨(R u9 Z625 9),Z5404,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6460,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2679,(R Z7506 u82 82),Z2679,Z2679⟩,Z3642⟩,⟨⟨Z1014,Z5521,Z1014,Z1014⟩,⟨Z2007,(R Z6643 u105 105),Z2007,Z2007⟩,⟨Z2946,(R Z7605 u105 105),Z2946,Z2946⟩,Z3866⟩,⟨⟨(R u96 Z1238 96),Z5785,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2249 48),(R (R Z6896 u70 70) u118 118),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3121,(R Z7709 u89 89),Z3121,Z3121⟩,Z4932⟩,⟨⟨Z1489,(R Z6125 u89 89),Z1489,Z1489⟩,⟨(R u112 Z2430 112),(R (R Z7121 u89 89) u105 105),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3397,Z7852,Z3397,Z3397⟩,Z5198⟩⟩⟩,⟨⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5317,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1534 32),(R Z6322 u105 105),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2485 112),(R (R Z7401 u82 82) u98 98),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3493⟩,⟨⟨(R u74 Z703 74),Z5438,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1828,(R Z6504 u89 89),Z1828,Z1828⟩,⟨Z2750,(R Z7531 u82 82),Z2750,Z2750⟩,Z3719⟩,⟨⟨Z1096,Z5610,Z1096,Z1096⟩,⟨(R u112 Z2064 112),(R (R Z6741 u68 68) u105 105),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3000,(R Z7642 u89 89),Z3000,Z3000⟩,Z4745⟩,⟨⟨(R Z1330 u10 10),Z5869,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2311,(R Z6965 u70 70),Z2311,Z2311⟩,⟨Z3207,(R (R Z7741 u98 98) u105 105),Z3207,Z3207⟩,Z5022⟩⟩,⟨⟨⟨Z377,Z5352,Z377,Z377⟩,⟨(R u32 Z1582 32),(R (R Z6373 u82 82) u105 105),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u113 Z2605 113),(R Z7436 u89 89),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3561⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5473,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1918 u97 97),(R (R Z6544 u98 98) u105 105),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u119 Z2834 119),(R Z7554 u82 82),(R u119 Z2834 119),(R u119 Z2834 119)⟩,Z3771⟩,⟨⟨Z1148,Z5686,Z1148,Z1148⟩,⟨(R u9 Z2102 9),(R (R Z6818 u68 68) u89 89),(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨Z3048,(R Z7672 u105 105),Z3048,Z3048⟩,Z4795⟩,⟨⟨(R Z1408 u89 89),(R Z6000 u68 68),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u48 Z2349 48),(R (R (R Z6994 u70 70) u98 98) u105 105),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7779 u105 105),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩,Z5101⟩⟩,⟨⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z5377,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u96 Z1648 96),(R Z6406 u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2665,(R Z7482 u118 118),Z2665,Z2665⟩,Z3615⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5497,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R (R Z1971 u98 98) u118 118),Z6600,(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨(R u49 Z2901 49),(R Z7579 u89 89),(R u49 Z2901 49),(R u49 Z2901 49)⟩,Z3831⟩,⟨⟨(R u32 Z1206 32),Z5745,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2200,(R (R Z6856 u68 68) u105 105),Z2200,Z2200⟩,⟨Z3104,(R (R Z7695 u89 89) u98 98),Z3104,Z3104⟩,Z4851⟩,⟨⟨(R u96 Z1458 96),(R Z6068 u70 70),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2402 48),(R Z7086 u82 82),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3357,(R (R Z7818 u105 105) u118 118),Z3357,Z3357⟩,Z5159⟩⟩,⟨⟨⟨Z634,Z5411,Z634,Z634⟩,⟨Z1765,(R Z6467 u105 105),Z1765,Z1765⟩,⟨(R u49 Z2687 49),(R Z7511 u82 82),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3649⟩,⟨⟨(R Z1037 u82 82),Z5533,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z2018,(R Z6652 u105 105),Z2018,Z2018⟩,⟨Z2962,(R Z7612 u105 105),Z2962,Z2962⟩,Z3874⟩,⟨⟨(R u96 Z1245 96),Z5802,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2259 48),(R (R Z6939 u70 70) u105 105),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3152,(R (R (R Z7713 u89 89) u105 105) u118 118),Z3152,Z3152⟩,Z4945⟩,⟨⟨Z1506,(R Z6141 u105 105),Z1506,Z1506⟩,⟨(R u112 Z2436 112),(R Z7126 u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3434,Z5260⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z5267,Z159,Z159⟩,⟨(R Z1514 u89 89),(R Z6152 u118 118),(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R u112 Z2474 112),(R Z7145 u105 105),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3454⟩,⟨⟨Z660,Z5420,Z660,Z660⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6488,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u119 (R u113 Z2718 113) 119),(R (R Z7516 u82 82) u89 89),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,Z3668⟩,⟨⟨Z1046,Z5553,Z1046,Z1046⟩,⟨(R u48 Z2032 48),(R Z6678 u118 118),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2978,Z7621,Z2978,Z2978⟩,Z3881⟩,⟨⟨(R u9 Z1260 9),Z5810,(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨(R u112 Z2275 112),(R (R Z6950 u70 70) u82 82),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3158,(R Z7720 u89 89),Z3158,Z3158⟩,Z4959⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z5323,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1560 96),Z6348,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u113 Z2507 113),Z7411,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3501⟩,⟨⟨(R Z747 u11 11),Z5455,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R (R Z1866 u68 68) u98 98),(R Z6512 u89 89),(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨(R Z2759 u50 50),(R (R Z7539 u82 82) u105 105),(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3741⟩,⟨⟨Z1103,Z5624,Z1103,Z1103⟩,⟨(R u112 Z2073 112),(R (R Z6794 u68 68) u82 82),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3018,(R Z7653 u105 105),Z3018,Z3018⟩,Z4757⟩,⟨⟨Z1362,Z5946,Z1362,Z1362⟩,⟨Z2318,(R Z6974 u70 70),Z2318,Z2318⟩,⟨(R Z3232 u55 55),(R (R Z7751 u98 98) u105 105),(R Z3232 u55 55),(R Z3232 u55 55)⟩,Z5071⟩⟩,⟨⟨⟨(R Z404 u68 68),Z5363,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u96 Z1603 96),(R Z6380 u82 82),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u113 Z2616 113),(R Z7442 u89 89),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3570⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5478,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1925,(R Z6564 u98 98),Z1925,Z1925⟩,⟨(R u119 Z2839 119),(R (R Z7560 u82 82) u118 118),(R u119 Z2839 119),(R u119 Z2839 119)⟩,Z3799⟩,⟨⟨(R Z1173 u55 55),Z5712,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z2144,(R (R (R Z6832 u68 68) u89 89) u105 105),Z2144,Z2144⟩,⟨Z3054,(R Z7680 u118 118),Z3054,Z3054⟩,Z4803⟩,⟨⟨(R u32 Z1424 32),(R (R Z6012 u68 68) u118 118),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2360 48),(R (R Z7016 u70 70) u105 105),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3320,(R Z7790 u118 118),Z3320,Z3320⟩,Z5119⟩⟩,⟨⟨⟨(R Z591 u10 10),Z5385,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1653 96),Z6428,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2672,(R (R Z7494 u82 82) u105 105),Z2672,Z2672⟩,Z3620⟩,⟨⟨Z992,Z5505,Z992,Z992⟩,⟨Z1977,Z6624,Z1977,Z1977⟩,⟨(R u49 Z2910 49),(R Z7585 u89 89),(R u49 Z2910 49),(R u49 Z2910 49)⟩,Z3854⟩,⟨⟨(R u32 Z1218 32),Z5757,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u75 Z2225 75),(R (R Z6868 u68 68) u105 105),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3111,(R (R Z7700 u89 89) u118 118),Z3111,Z3111⟩,Z4875⟩,⟨⟨Z1476,(R (R Z6081 u70 70) u118 118),Z1476,Z1476⟩,⟨(R u48 Z2407 48),Z7105,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3380,(R (R Z7825 u105 105) u118 118),Z3380,Z3380⟩,Z5173⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5303,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1521 32),Z6304,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2478 112),(R (R Z7153 u105 105) u118 118),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3460⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5424,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R (R Z1817 u67 67) u97 97),(R Z6497 u89 89),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u113 Z2725 113),(R (R Z7521 u82 82) u89 89),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3697⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5585,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨(R u48 Z2044 48),Z6708,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2988,(R Z7634 u89 89),Z2988,Z2988⟩,Z3885⟩,⟨⟨(R u9 Z1270 9),Z5816,(R u9 Z1270 9),(R u9 Z1270 9)⟩,⟨(R u112 Z2287 112),(R (R Z6956 u70 70) u82 82),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3166,(R (R Z7725 u89 89) u118 118),Z3166,Z3166⟩,Z4970⟩⟩,⟨⟨⟨Z346,Z5330,Z346,Z346⟩,⟨(R u32 Z1575 32),(R (R Z6357 u82 82) u89 89),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u113 Z2515 113),(R Z7418 u118 118),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3517⟩,⟨⟨Z774,Z5459,Z774,Z774⟩,⟨Z1874,(R Z6528 u89 89),Z1874,Z1874⟩,⟨(R u119 Z2819 119),(R Z7544 u82 82),(R u119 Z2819 119),(R u119 Z2819 119)⟩,Z3760⟩,⟨⟨Z1114,Z5658,Z1114,Z1114⟩,⟨(R u9 Z2087 9),(R (R (R Z6799 u68 68) u82 82) u105 105),(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨(R Z3025 u51 51),(R Z7660 u105 105),(R Z3025 u51 51),(R Z3025 u51 51)⟩,Z4773⟩,⟨⟨Z1378,(R (R Z5985 u68 68) u89 89),Z1378,Z1378⟩,⟨Z2341,(R (R Z6984 u70 70) u89 89),Z2341,Z2341⟩,⟨(R u119 Z3248 119),(R Z7766 u98 98),(R u119 Z3248 119),(R u119 Z3248 119)⟩,Z5080⟩⟩,⟨⟨⟨(R u9 (R u1 Z426 1) 9),Z5369,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨(R u32 Z1628 32),(R Z6392 u82 82),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2646,(R Z7454 u105 105),Z2646,Z2646⟩,Z3589⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5482,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1932,(R Z6575 u105 105),Z1932,Z1932⟩,⟨(R Z2865 u55 55),(R Z7567 u89 89),(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z3813⟩,⟨⟨(R u119 Z1187 119),Z5719,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨(R Z2159 u10 10),(R (R Z6837 u68 68) u89 89),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3077,Z7687,Z3077,Z3077⟩,Z4813⟩,⟨⟨(R u32 Z1432 32),(R (R Z6048 u70 70) u82 82),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2376 112),(R (R Z7021 u70 70) u105 105),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3333,(R (R Z7798 u105 105) u118 118),Z3333,Z3333⟩,Z5143⟩⟩,⟨⟨⟨Z621,Z5392,Z621,Z621⟩,⟨(R u96 Z1657 96),(R Z6450 u89 89),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2676,(R Z7503 u82 82),Z2676,Z2676⟩,Z3637⟩,⟨⟨Z1002,Z5512,Z1002,Z1002⟩,⟨Z1992,(R (R Z6634 u105 105) u118 118),Z1992,Z1992⟩,⟨(R u113 Z2924 113),(R (R Z7590 u98 98) u105 105),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3862⟩,⟨⟨(R u96 Z1232 96),Z5776,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2243 48),(R (R Z6890 u70 70) u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3117,(R (R Z7705 u89 89) u105 105),Z3117,Z3117⟩,Z4910⟩,⟨⟨Z1484,(R Z6100 u70 70),Z1484,Z1484⟩,⟨(R u48 Z2411 48),(R (R Z7118 u89 89) u98 98),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3390,(R Z7832 u105 105),Z3390,Z3390⟩,Z5185⟩⟩⟩,⟨⟨⟨⟨Z267,Z5308,Z267,Z267⟩,⟨(R u32 Z1531 32),(R Z6308 u89 89),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2482 112),(R Z7166 u118 118),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3488⟩,⟨⟨(R Z694 u10 10),Z5435,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1821,(R Z6501 u89 89),Z1821,Z1821⟩,⟨Z2744,(R (R (R Z7526 u82 82) u98 98) u118 118),Z2744,Z2744⟩,Z3710⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5603,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨(R u48 Z2050 48),(R (R (R Z6721 u68 68) u70 70) u98 98),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2994,(R (R Z7638 u89 89) u118 118),Z2994,Z2994⟩,Z4737⟩,⟨⟨Z1312,Z5864,Z1312,Z1312⟩,⟨Z2304,(R (R Z6961 u70 70) u98 98),Z2304,Z2304⟩,⟨Z3181,(R Z7732 u89 89),Z3181,Z3181⟩,Z5007⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5344,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1579 32),(R (R Z6361 u82 82) u98 98),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u119 (R u113 Z2602 113) 119),(R Z7429 u118 118),(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩,Z3525⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5470,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z6540 u98 98),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u119 Z2827 119),(R (R Z7549 u82 82) u105 105),(R u119 Z2827 119),(R u119 Z2827 119)⟩,Z3765⟩,⟨⟨(R (R Z1145 u70 70) u118 118),Z5668,(R (R Z1145 u70 70) u118 118),(R (R Z1145 u70 70) u118 118)⟩,⟨Z2095,(R (R Z6807 u68 68) u89 89),Z2095,Z2095⟩,⟨Z3044,(R (R Z7668 u105 105) u118 118),Z3044,Z3044⟩,Z4789⟩,⟨⟨(R u75 Z1396 75),(R (R Z5990 u68 68) u98 98),(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2345,(R (R Z6989 u70 70) u89 89),Z2345,Z2345⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7775,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z5092⟩⟩,⟨⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z5374,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u96 Z1645 96),Z6402,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7471 u105 105),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3596⟩,⟨⟨Z967,Z5494,Z967,Z967⟩,⟨Z1942,(R Z6584 u118 118),Z1942,Z1942⟩,⟨Z2893,Z7576,Z2893,Z2893⟩,Z3827⟩,⟨⟨Z1195,Z5733,Z1195,Z1195⟩,⟨Z2191,(R (R Z6849 u68 68) u105 105),Z2191,Z2191⟩,⟨Z3100,(R (R Z7691 u89 89) u98 98),Z3100,Z3100⟩,Z4833⟩,⟨⟨(R u96 Z1452 96),(R (R Z6059 u70 70) u89 89),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2388 112),(R Z7083 u82 82),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3341,Z7806,Z3341,Z3341⟩,Z5147⟩⟩,⟨⟨⟨Z628,Z5405,Z628,Z628⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6464,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2680,(R (R Z7507 u82 82) u118 118),Z2680,Z2680⟩,Z3644⟩,⟨⟨Z1022,Z5526,Z1022,Z1022⟩,⟨(R u119 Z2009 119),(R Z6644 u105 105),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z2952,(R Z7607 u118 118),Z2952,Z2952⟩,Z3868⟩,⟨⟨(R u96 Z1241 96),Z5787,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2253 48),(R (R Z6932 u70 70) u82 82),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3130,(R Z7710 u89 89),Z3130,Z3130⟩,Z4938⟩,⟨⟨Z1490,(R Z6127 u89 89),Z1490,Z1490⟩,⟨(R u112 Z2431 112),(R Z7122 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3399,Z5213⟩⟩⟩,⟨⟨⟨⟨Z300,Z5318,Z300,Z300⟩,⟨(R u32 Z1535 32),(R Z6323 u105 105),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2487 112),(R Z7402 u82 82),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3495⟩,⟨⟨(R u74 Z704 74),Z5443,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1830,(R (R Z6506 u89 89) u105 105),Z1830,Z1830⟩,⟨Z2754,(R (R Z7532 u82 82) u105 105),Z2754,Z2754⟩,Z3722⟩,⟨⟨Z1099,Z5611,Z1099,Z1099⟩,⟨(R u112 Z2065 112),(R Z6780 u68 68),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3005,(R (R Z7645 u98 98) u105 105),Z3005,Z3005⟩,Z4750⟩,⟨⟨(R Z1331 u10 10),Z5871,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2312,(R (R Z6966 u70 70) u118 118),Z2312,Z2312⟩,⟨(R Z3208 u118 118),(R (R Z7743 u98 98) u118 118),(R Z3208 u118 118),(R Z3208 u118 118)⟩,Z5023⟩⟩,⟨⟨⟨Z378,Z5353,Z378,Z378⟩,⟨(R u96 Z1599 96),(R (R Z6374 u82 82) u105 105),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u119 (R u113 Z2612 113) 119),(R (R Z7437 u89 89) u105 105),(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,Z3564⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5474,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z6546 u98 98),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u119 Z2835 119),(R Z7555 u82 82),(R u119 Z2835 119),(R u119 Z2835 119)⟩,Z3773⟩,⟨⟨Z1149,Z5701,Z1149,Z1149⟩,⟨(R Z2104 u33 33),(R (R Z6822 u68 68) u105 105),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z3049,(R Z7673 u118 118),Z3049,Z3049⟩,Z4798⟩,⟨⟨(R u32 Z1414 32),(R (R Z6001 u68 68) u105 105),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2350 48),(R (R Z7002 u70 70) u105 105),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7780 u105 105),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩,Z5103⟩⟩,⟨⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z5380,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u96 Z1649 96),(R Z6408 u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2667,Z7488,Z2667,Z2667⟩,Z3616⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5498,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R (R (R Z1973 u70 70) u98 98) u118 118),(R Z6603 u105 105),(R (R (R Z1973 u70 70) u98 98) u118 118),(R (R (R Z1973 u70 70) u98 98) u118 118)⟩,⟨(R u49 Z2902 49),(R Z7580 u89 89),(R u49 Z2902 49),(R u49 Z2902 49)⟩,Z3832⟩,⟨⟨(R u32 Z1209 32),Z5746,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2201,(R (R Z6863 u68 68) u105 105),Z2201,Z2201⟩,⟨Z3105,(R (R Z7696 u89 89) u98 98),Z3105,Z3105⟩,Z4854⟩,⟨⟨Z1466,(R Z6072 u70 70),Z1466,Z1466⟩,⟨(R u48 Z2403 48),(R (R Z7088 u82 82) u105 105),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3359,(R Z7820 u105 105),Z3359,Z3359⟩,Z5160⟩⟩,⟨⟨⟨(R u9 Z637 9),Z5413,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨Z1770,(R Z6468 u105 105),Z1770,Z1770⟩,⟨(R u49 Z2688 49),(R (R (R Z7512 u82 82) u89 89) u98 98),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3651⟩,⟨⟨(R Z1040 u68 68),Z5537,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u119 Z2019 119),(R Z6656 u118 118),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2965,(R (R Z7613 u105 105) u118 118),Z2965,Z2965⟩,Z3875⟩,⟨⟨(R u96 Z1247 96),Z5806,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2260 48),(R (R Z6941 u70 70) u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3153,(R (R Z7715 u89 89) u105 105),Z3153,Z3153⟩,Z4946⟩,⟨⟨Z1507,(R Z6142 u105 105),Z1507,Z1507⟩,⟨(R u48 Z2460 48),(R Z7127 u89 89),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3436,Z5263⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,Z5279,Z160,Z160⟩,⟨(R Z1515 u89 89),Z6164,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2475 112),(R Z7147 u118 118),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3455⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5421,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R (R Z1813 u67 67) u97 97),Z6492,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u119 (R u113 Z2719 113) 119),(R (R (R Z7517 u82 82) u89 89) u118 118),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,Z3670⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5558,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R u48 Z2035 48),(R Z6680 u118 118),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2983,(R Z7626 u118 118),Z2983,Z2983⟩,Z3882⟩,⟨⟨Z1261,Z5812,Z1261,Z1261⟩,⟨(R u112 Z2279 112),(R (R Z6951 u70 70) u82 82),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3163,(R Z7721 u89 89),Z3163,Z3163⟩,Z4960⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5326,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1561 96),(R Z6349 u82 82),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u113 Z2508 113),(R Z7412 u89 89),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3505⟩,⟨⟨(R u75 Z761 75),Z5456,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R (R Z1870 u68 68) u98 98),(R (R Z6514 u89 89) u118 118),(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨(R u119 Z2815 119),(R Z7540 u82 82),(R u119 Z2815 119),(R u119 Z2815 119)⟩,Z3756⟩,⟨⟨Z1104,Z5627,Z1104,Z1104⟩,⟨(R u112 Z2074 112),(R (R (R Z6795 u68 68) u82 82) u89 89),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3020 u51 51),(R Z7655 u118 118),(R Z3020 u51 51),(R Z3020 u51 51)⟩,Z4758⟩,⟨⟨Z1369,Z5951,Z1369,Z1369⟩,⟨Z2319,(R (R Z6975 u70 70) u105 105),Z2319,Z2319⟩,⟨Z3234,(R (R Z7752 u98 98) u105 105),Z3234,Z3234⟩,Z5072⟩⟩,⟨⟨⟨(R (R Z405 u68 68) u70 70),Z5364,(R (R Z405 u68 68) u70 70),(R (R Z405 u68 68) u70 70)⟩,⟨(R u96 Z1605 96),(R (R Z6381 u82 82) u118 118),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u113 Z2617 113),(R Z7443 u89 89),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3572⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5479,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1927,(R Z6568 u98 98),Z1927,Z1927⟩,⟨Z2840,(R Z7564 u82 82),Z2840,Z2840⟩,Z3800⟩,⟨⟨Z1175,Z5713,Z1175,Z1175⟩,⟨Z2150,(R (R Z6833 u68 68) u89 89),Z2150,Z2150⟩,⟨Z3060,(R Z7681 u118 118),Z3060,Z3060⟩,Z4804⟩,⟨⟨(R u32 Z1425 32),(R Z6024 u68 68),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2361 48),(R (R (R Z7017 u70 70) u105 105) u118 118),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3322,Z7794,Z3322,Z3322⟩,Z5122⟩⟩,⟨⟨⟨(R u75 (R u74 Z595 74) 75),Z5386,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u96 Z1654 96),(R Z6432 u118 118),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2673,(R Z7499 u82 82),Z2673,Z2673⟩,Z3632⟩,⟨⟨Z993,Z5506,Z993,Z993⟩,⟨Z1978,Z6628,Z1978,Z1978⟩,⟨(R u49 Z2911 49),(R Z7586 u89 89),(R u49 Z2911 49),(R u49 Z2911 49)⟩,Z3858⟩,⟨⟨(R u32 Z1219 32),Z5758,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u75 Z2235 75),(R Z6872 u68 68),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3112,(R Z7702 u89 89),Z3112,Z3112⟩,Z4878⟩,⟨⟨Z1481,(R (R Z6084 u70 70) u118 118),Z1481,Z1481⟩,⟨(R u48 Z2408 48),(R Z7107 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3384,(R (R Z7826 u105 105) u118 118),Z3384,Z3384⟩,Z5178⟩⟩⟩,⟨⟨⟨⟨Z261,Z5304,Z261,Z261⟩,⟨(R u32 Z1522 32),(R Z6305 u89 89),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2479 112),(R Z7155 u105 105),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3462⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5430,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1818,(R Z6498 u89 89),Z1818,Z1818⟩,⟨(R u113 Z2726 113),(R (R Z7522 u82 82) u98 98),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3703⟩,⟨⟨Z1077,Z5597,Z1077,Z1077⟩,⟨(R u48 Z2045 48),Z6712,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2989,(R Z7635 u89 89),Z2989,Z2989⟩,Z3886⟩,⟨⟨(R u9 Z1273 9),Z5849,(R u9 Z1273 9),(R u9 Z1273 9)⟩,⟨Z2295,(R (R Z6957 u70 70) u82 82),Z2295,Z2295⟩,⟨Z3167,(R (R Z7726 u89 89) u118 118),Z3167,Z3167⟩,Z4981⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5335,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1576 32),(R (R Z6358 u82 82) u89 89),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7421,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3519⟩,⟨⟨Z777,Z5464,Z777,Z777⟩,⟨Z1879,(R Z6532 u89 89),Z1879,Z1879⟩,⟨(R u119 Z2821 119),(R Z7545 u82 82),(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z3762⟩,⟨⟨(R (R Z1142 u70 70) u82 82),Z5659,(R (R Z1142 u70 70) u82 82),(R (R Z1142 u70 70) u82 82)⟩,⟨Z2089,(R (R Z6800 u68 68) u82 82),Z2089,Z2089⟩,⟨Z3031,(R Z7662 u118 118),Z3031,Z3031⟩,Z4779⟩,⟨⟨Z1382,(R (R Z5986 u68 68) u89 89),Z1382,Z1382⟩,⟨(R Z2342 u105 105),(R (R (R Z6985 u70 70) u89 89) u105 105),(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨Z3260,(R Z7768 u98 98),Z3260,Z3260⟩,Z5083⟩⟩,⟨⟨⟨(R u74 (R u66 Z496 66) 74),Z5370,(R u74 (R u66 Z496 66) 74),(R u74 (R u66 Z496 66) 74)⟩,⟨(R u32 Z1629 32),(R Z6396 u82 82),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2647,(R Z7461 u105 105),Z2647,Z2647⟩,Z3591⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5483,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1933,(R Z6576 u105 105),Z1933,Z1933⟩,⟨(R u119 Z2872 119),Z7569,(R u119 Z2872 119),(R u119 Z2872 119)⟩,Z3816⟩,⟨⟨(R u119 Z1190 119),Z5724,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R Z2162 u10 10),(R (R Z6838 u68 68) u89 89),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3078,(R (R Z7688 u89 89) u98 98),Z3078,Z3078⟩,Z4816⟩,⟨⟨(R u96 Z1444 96),(R Z6056 u70 70),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2377 112),(R Z7025 u70 70),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3335,(R Z7800 u105 105),Z3335,Z3335⟩,Z5144⟩⟩,⟨⟨⟨Z622,Z5395,Z622,Z622⟩,⟨(R u96 Z1658 96),(R Z6452 u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2677,(R Z7504 u82 82),Z2677,Z2677⟩,Z3639⟩,⟨⟨Z1003,Z5516,Z1003,Z1003⟩,⟨(R Z2002 u55 55),(R (R Z6636 u105 105) u118 118),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u113 Z2930 113),(R (R Z7592 u98 98) u118 118),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3863⟩,⟨⟨(R u96 Z1235 96),Z5779,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2247 48),(R (R Z6894 u70 70) u105 105),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3118,(R Z7706 u89 89),Z3118,Z3118⟩,Z4916⟩,⟨⟨Z1485,Z6120,Z1485,Z1485⟩,⟨(R u112 Z2428 112),(R Z7119 u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3394,Z7841,Z3394,Z3394⟩,Z5186⟩⟩⟩,⟨⟨⟨⟨(R (R Z268 u2 2) u5 5),Z5313,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u32 Z1532 32),Z6320,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2483 112),(R Z7399 u82 82),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3489⟩,⟨⟨Z695,Z5436,Z695,Z695⟩,⟨Z1822,(R Z6502 u89 89),Z1822,Z1822⟩,⟨Z2748,(R (R Z7529 u82 82) u98 98),Z2748,Z2748⟩,Z3713⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5607,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨(R u112 Z2058 112),(R (R (R Z6724 u68 68) u70 70) u105 105),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2996,(R Z7640 u89 89),Z2996,Z2996⟩,Z4738⟩,⟨⟨Z1316,Z5866,Z1316,Z1316⟩,⟨Z2305,(R Z6963 u70 70),Z2305,Z2305⟩,⟨Z3182,(R (R Z7734 u98 98) u105 105),Z3182,Z3182⟩,Z5012⟩⟩,⟨⟨⟨Z353,Z5346,Z353,Z353⟩,⟨(R u32 Z1580 32),(R (R Z6363 u82 82) u98 98),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u113 Z2603 113),(R (R Z7434 u89 89) u98 98),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3536⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5471,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R Z6542 u98 98) u105 105),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u119 Z2832 119),(R (R Z7550 u82 82) u105 105),(R u119 Z2832 119),(R u119 Z2832 119)⟩,Z3767⟩,⟨⟨(R (R (R Z1146 u70 70) u82 82) u118 118),Z5669,(R (R (R Z1146 u70 70) u82 82) u118 118),(R (R (R Z1146 u70 70) u82 82) u118 118)⟩,⟨(R u9 Z2096 9),(R (R Z6811 u68 68) u105 105),(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨Z3046,(R Z7670 u105 105),Z3046,Z3046⟩,Z4793⟩,⟨⟨(R u75 Z1403 75),(R (R Z5991 u68 68) u98 98),(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R Z2346 u105 105),(R (R Z6990 u70 70) u89 89),(R Z2346 u105 105),(R Z2346 u105 105)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7776 u105 105),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z5093⟩⟩,⟨⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z5375,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u96 Z1646 96),Z6404,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7472 u105 105),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3613⟩,⟨⟨(R Z984 u81 81),Z5495,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1943,Z6592,Z1943,Z1943⟩,⟨(R u49 Z2895 49),Z7577,(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3829⟩,⟨⟨Z1201,Z5743,Z1201,Z1201⟩,⟨Z2192,(R (R Z6851 u68 68) u118 118),Z2192,Z2192⟩,⟨Z3101,(R (R (R Z7692 u89 89) u98 98) u118 118),Z3101,Z3101⟩,Z4837⟩,⟨⟨(R u96 Z1456 96),(R (R Z6062 u70 70) u98 98),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2389 112),(R (R Z7084 u82 82) u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3351,(R Z7811 u118 118),Z3351,Z3351⟩,Z5157⟩⟩,⟨⟨⟨(R u9 Z630 9),Z5408,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6465 u105 105),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2681,(R Z7509 u82 82),Z2681,Z2681⟩,Z3645⟩,⟨⟨Z1024,Z5529,Z1024,Z1024⟩,⟨(R u119 Z2015 119),(R Z6647 u105 105),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z2956,Z7610,Z2956,Z2956⟩,Z3869⟩,⟨⟨(R u96 Z1242 96),Z5790,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2254 48),(R Z6934 u70 70),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3133,(R Z7711 u89 89),Z3133,Z3133⟩,Z4942⟩,⟨⟨Z1500,(R Z6128 u89 89),Z1500,Z1500⟩,⟨(R u112 Z2432 112),(R (R Z7123 u89 89) u118 118),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3432,Z5215⟩⟩⟩,⟨⟨⟨⟨Z308,Z5319,Z308,Z308⟩,⟨(R u96 Z1547 96),(R Z6324 u105 105),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u49 Z2499 49),(R (R Z7404 u82 82) u105 105),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3496⟩,⟨⟨(R Z721 u70 70),Z5446,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1834,(R (R Z6508 u89 89) u105 105),Z1834,Z1834⟩,⟨(R Z2755 u50 50),(R Z7536 u82 82),(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3724⟩,⟨⟨Z1100,Z5616,Z1100,Z1100⟩,⟨(R u112 Z2067 112),(R (R Z6782 u68 68) u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3006,(R (R Z7647 u98 98) u118 118),Z3006,Z3006⟩,Z4752⟩,⟨⟨(R Z1333 u10 10),(R Z5914 u98 98),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2313,(R Z6969 u70 70),Z2313,Z2313⟩,⟨(R Z3210 u118 118),(R Z7747 u98 98),(R Z3210 u118 118),(R Z3210 u118 118)⟩,Z5028⟩⟩,⟨⟨⟨Z379,Z5359,Z379,Z379⟩,⟨(R u96 Z1600 96),(R (R Z6375 u82 82) u105 105),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u119 (R u113 Z2613 113) 119),(R Z7438 u89 89),(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩,Z3566⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5475,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z6548 u98 98),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u119 Z2836 119),(R Z7556 u82 82),(R u119 Z2836 119),(R u119 Z2836 119)⟩,Z3774⟩,⟨⟨Z1159,Z5702,Z1159,Z1159⟩,⟨Z2136,(R (R (R Z6829 u68 68) u89 89) u98 98),Z2136,Z2136⟩,⟨Z3050,Z7676,Z3050,Z3050⟩,Z4799⟩,⟨⟨(R u32 Z1418 32),(R (R Z6002 u68 68) u105 105),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2351 48),(R (R Z7009 u70 70) u105 105),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7781 u105 105),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩,Z5104⟩⟩,⟨⟨⟨Z565,Z5381,Z565,Z565⟩,⟨(R u96 Z1650 96),(R Z6409 u98 98),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2668,(R Z7489 u82 82),Z2668,Z2668⟩,Z3617⟩,⟨⟨Z989,Z5499,Z989,Z989⟩,⟨(R (R Z1974 u70 70) u118 118),(R Z6604 u105 105),(R (R Z1974 u70 70) u118 118),(R (R Z1974 u70 70) u118 118)⟩,⟨(R u49 Z2904 49),(R (R Z7581 u89 89) u105 105),(R u49 Z2904 49),(R u49 Z2904 49)⟩,Z3847⟩,⟨⟨(R u32 Z1210 32),Z5747,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2203,(R (R (R Z6864 u68 68) u105 105) u118 118),Z2203,Z2203⟩,⟨Z3106,(R Z7697 u89 89),Z3106,Z3106⟩,Z4867⟩,⟨⟨Z1471,(R (R Z6074 u70 70) u105 105),Z1471,Z1471⟩,⟨(R u48 Z2404 48),(R (R Z7090 u82 82) u118 118),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3372,(R Z7821 u105 105),Z3372,Z3372⟩,Z5164⟩⟩,⟨⟨⟨Z647,Z5414,Z647,Z647⟩,⟨(R (R Z1786 u33 33) u51 51),Z6472,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u49 Z2698 49),(R (R Z7513 u82 82) u89 89),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3661⟩,⟨⟨(R (R Z1041 u68 68) u82 82),Z5538,(R (R Z1041 u68 68) u82 82),(R (R Z1041 u68 68) u82 82)⟩,⟨(R u119 Z2020 119),Z6664,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R Z2968 u50 50),(R Z7615 u105 105),(R Z2968 u50 50),(R Z2968 u50 50)⟩,Z3876⟩,⟨⟨Z1255,Z5807,Z1255,Z1255⟩,⟨(R u48 Z2261 48),(R (R Z6946 u70 70) u82 82),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3155,(R (R Z7716 u89 89) u105 105),Z3155,Z3155⟩,Z4951⟩,⟨⟨Z1508,(R Z6143 u105 105),Z1508,Z1508⟩,⟨(R u48 Z2471 48),(R Z7128 u98 98),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3437,Z5264⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,Z5284,Z161,Z161⟩,⟨Z1516,Z6168,Z1516,Z1516⟩,⟨(R u112 Z2476 112),Z7151,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3456⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5422,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R (R Z1814 u67 67) u97 97),(R (R Z6493 u89 89) u98 98),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u119 (R u113 Z2720 113) 119),(R (R Z7519 u82 82) u89 89),(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩,Z3680⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5574,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨(R u48 Z2039 48),(R Z6684 u118 118),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2984,Z7632,Z2984,Z2984⟩,Z3883⟩,⟨⟨(R u9 Z1264 9),Z5813,(R u9 Z1264 9),(R u9 Z1264 9)⟩,⟨(R u112 Z2280 112),(R (R (R Z6952 u70 70) u82 82) u105 105),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3164,(R Z7722 u89 89),Z3164,Z3164⟩,Z4965⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5327,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1573 32),(R Z6353 u82 82),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u113 Z2511 113),Z7414,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3506⟩,⟨⟨Z765,Z5457,Z765,Z765⟩,⟨Z1871,(R (R Z6516 u89 89) u118 118),Z1871,Z1871⟩,⟨(R u119 Z2816 119),(R (R Z7541 u82 82) u118 118),(R u119 Z2816 119),(R u119 Z2816 119)⟩,Z3758⟩,⟨⟨Z1105,Z5631,Z1105,Z1105⟩,⟨Z2084,(R (R (R Z6796 u68 68) u82 82) u98 98),Z2084,Z2084⟩,⟨(R Z3021 u51 51),Z7657,(R Z3021 u51 51),(R Z3021 u51 51)⟩,Z4763⟩,⟨⟨Z1371,(R (R Z5973 u68 68) u82 82),Z1371,Z1371⟩,⟨Z2330,(R (R (R Z6982 u70 70) u89 89) u98 98),Z2330,Z2330⟩,⟨(R Z3235 u55 55),(R (R Z7753 u98 98) u105 105),(R Z3235 u55 55),(R Z3235 u55 55)⟩,Z5073⟩⟩,⟨⟨⟨(R u9 (R u1 Z423 1) 9),Z5365,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u96 Z1606 96),(R (R Z6384 u82 82) u118 118),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2628,(R Z7444 u98 98),Z2628,Z2628⟩,Z3575⟩,⟨⟨Z936,Z5480,Z936,Z936⟩,⟨Z1930,(R Z6573 u105 105),Z1930,Z1930⟩,⟨Z2853,(R Z7565 u82 82),Z2853,Z2853⟩,Z3810⟩,⟨⟨(R u119 Z1181 119),Z5714,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z2153,(R (R (R Z6834 u68 68) u89 89) u118 118),Z2153,Z2153⟩,⟨Z3061,Z7685,Z3061,Z3061⟩,Z4807⟩,⟨⟨(R u32 Z1430 32),(R Z6044 u70 70),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2363 48),(R (R Z7019 u70 70) u105 105),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3326,Z7795,Z3326,Z3326⟩,Z5139⟩⟩,⟨⟨⟨Z618,Z5388,Z618,Z618⟩,⟨(R u96 Z1655 96),Z6444,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2674,(R (R Z7501 u82 82) u89 89),Z2674,Z2674⟩,Z3633⟩,⟨⟨Z999,Z5507,Z999,Z999⟩,⟨Z1988,(R Z6630 u105 105),Z1988,Z1988⟩,⟨(R u49 Z2913 49),(R Z7587 u89 89),(R u49 Z2913 49),(R u49 Z2913 49)⟩,Z3860⟩,⟨⟨(R u32 Z1221 32),Z5766,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2236 u105 105),(R (R Z6887 u70 70) u82 82),(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3114,(R Z7703 u89 89),Z3114,Z3114⟩,Z4900⟩,⟨⟨Z1482,(R Z6092 u70 70),Z1482,Z1482⟩,⟨(R u48 Z2409 48),(R Z7111 u105 105),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3385,(R Z7830 u105 105),Z3385,Z3385⟩,Z5183⟩⟩⟩,⟨⟨⟨⟨Z262,Z5305,Z262,Z262⟩,⟨(R u32 Z1523 32),(R Z6306 u89 89),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2480 112),(R Z7156 u105 105),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3465⟩,⟨⟨Z671,Z5432,Z671,Z671⟩,⟨Z1819,(R Z6499 u89 89),Z1819,Z1819⟩,⟨Z2742,(R (R Z7523 u82 82) u98 98),Z2742,Z2742⟩,Z3704⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5599,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R u48 Z2047 48),(R (R Z6716 u68 68) u70 70),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2990,(R (R Z7636 u89 89) u105 105),Z2990,Z2990⟩,Z4735⟩,⟨⟨(R Z1276 u17 17),Z5857,(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨Z2300,(R Z6959 u70 70),Z2300,Z2300⟩,⟨Z3175,(R Z7730 u89 89),Z3175,Z3175⟩,Z4982⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5339,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1577 32),(R (R Z6359 u82 82) u89 89),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u113 Z2550 113),(R Z7423 u89 89),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3521⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5467,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z6533 u98 98),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u119 Z2822 119),(R (R Z7546 u82 82) u105 105),(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z3763⟩,⟨⟨(R (R Z1143 u82 82) u118 118),Z5660,(R (R Z1143 u82 82) u118 118),(R (R Z1143 u82 82) u118 118)⟩,⟨(R u9 Z2090 9),(R (R Z6803 u68 68) u82 82),(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨Z3032,Z7666,Z3032,Z3032⟩,Z4784⟩,⟨⟨(R Z1383 u11 11),(R (R Z5987 u68 68) u89 89),(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R Z2343 u105 105),(R (R Z6986 u70 70) u89 89),(R Z2343 u105 105),(R Z2343 u105 105)⟩,⟨Z3264,(R Z7769 u105 105),Z3264,Z3264⟩,Z5089⟩⟩,⟨⟨⟨(R u74 (R u66 Z502 66) 74),Z5372,(R u74 (R u66 Z502 66) 74),(R u74 (R u66 Z502 66) 74)⟩,⟨(R u32 Z1631 32),(R Z6398 u82 82),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2648,(R Z7468 u105 105),Z2648,Z2648⟩,Z3593⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5487,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1934,Z6578,Z1934,Z1934⟩,⟨(R u119 Z2873 119),(R Z7571 u105 105),(R u119 Z2873 119),(R u119 Z2873 119)⟩,Z3817⟩,⟨⟨(R u119 Z1192 119),Z5727,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R (R Z2183 u98 98) u105 105),(R (R (R Z6841 u68 68) u98 98) u105 105),(R (R Z2183 u98 98) u105 105),(R (R Z2183 u98 98) u105 105)⟩,⟨Z3080,(R (R Z7689 u89 89) u98 98),Z3080,Z3080⟩,Z4828⟩,⟨⟨(R u96 Z1446 96),(R (R Z6057 u70 70) u89 89),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2378 112),(R Z7071 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3337,(R Z7801 u105 105),Z3337,Z3337⟩,Z5145⟩⟩,⟨⟨⟨(R u9 Z624 9),Z5396,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨Z1723,(R Z6456 u98 98),Z1723,Z1723⟩,⟨Z2678,(R (R Z7505 u82 82) u105 105),Z2678,Z2678⟩,Z3641⟩,⟨⟨Z1005,Z5520,Z1005,Z1005⟩,⟨(R u119 Z2006 119),(R Z6641 u105 105),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R (R Z2942 u89 89) u105 105),(R Z7598 u105 105),(R (R Z2942 u89 89) u105 105),(R (R Z2942 u89 89) u105 105)⟩,Z3864⟩,⟨⟨(R u96 Z1236 96),Z5784,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2248 48),(R Z6895 u70 70),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3120,(R (R Z7707 u89 89) u118 118),Z3120,Z3120⟩,Z4926⟩,⟨⟨Z1486,Z6124,Z1486,Z1486⟩,⟨(R u112 Z2429 112),(R Z7120 u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3395,Z7842,Z3395,Z3395⟩,Z5188⟩⟩⟩,⟨⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5316,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1533 32),(R Z6321 u105 105),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2484 112),(R (R Z7400 u82 82) u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3491⟩,⟨⟨(R Z697 u10 10),Z5437,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1824,(R Z6503 u89 89),Z1824,Z1824⟩,⟨Z2749,(R (R Z7530 u82 82) u98 98),Z2749,Z2749⟩,Z3715⟩,⟨⟨Z1095,Z5608,Z1095,Z1095⟩,⟨(R u112 Z2061 112),(R (R Z6737 u68 68) u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2999,(R Z7641 u89 89),Z2999,Z2999⟩,Z4741⟩,⟨⟨Z1325,Z5867,Z1325,Z1325⟩,⟨Z2306,(R (R Z6964 u70 70) u105 105),Z2306,Z2306⟩,⟨(R Z3206 u118 118),(R Z7740 u98 98),(R Z3206 u118 118),(R Z3206 u118 118)⟩,Z5020⟩⟩,⟨⟨⟨Z354,Z5351,Z354,Z354⟩,⟨(R u32 Z1581 32),(R Z6365 u82 82),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u113 Z2604 113),(R Z7435 u89 89),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3543⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5472,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1899,(R (R Z6543 u98 98) u105 105),Z1899,Z1899⟩,⟨(R u119 Z2833 119),(R (R Z7551 u82 82) u105 105),(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z3769⟩,⟨⟨(R (R (R Z1147 u70 70) u82 82) u118 118),Z5679,(R (R (R Z1147 u70 70) u82 82) u118 118),(R (R (R Z1147 u70 70) u82 82) u118 118)⟩,⟨(R u9 Z2099 9),(R Z6816 u68 68),(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨Z3047,(R Z7671 u105 105),Z3047,Z3047⟩,Z4794⟩,⟨⟨(R u75 Z1406 75),(R Z5994 u68 68),(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R Z2347 u105 105),(R (R Z6991 u70 70) u89 89),(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7777 u105 105) u118 118),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z5097⟩⟩,⟨⟨⟨(R u75 (R Z561 u73 73) 75),Z5376,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1647 96),(R Z6405 u89 89),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7473 u105 105),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3614⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5496,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1944,Z6596,Z1944,Z1944⟩,⟨(R u49 Z2898 49),(R (R Z7578 u89 89) u98 98),(R u49 Z2898 49),(R u49 Z2898 49)⟩,Z3830⟩,⟨⟨(R u32 Z1203 32),Z5744,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2197,(R Z6853 u68 68),Z2197,Z2197⟩,⟨Z3103,(R (R Z7694 u89 89) u98 98),Z3103,Z3103⟩,Z4850⟩,⟨⟨(R u96 Z1457 96),(R (R Z6064 u70 70) u98 98),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2390 112),(R (R Z7085 u82 82) u98 98),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3352,Z7815,Z3352,Z3352⟩,Z5158⟩⟩,⟨⟨⟨(R u9 Z631 9),Z5409,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6466 u105 105),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u49 Z2686 49),(R Z7510 u82 82),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3647⟩,⟨⟨(R (R Z1036 u68 68) u82 82),Z5531,(R (R Z1036 u68 68) u82 82),(R (R Z1036 u68 68) u82 82)⟩,⟨Z2016,(R Z6648 u105 105),Z2016,Z2016⟩,⟨Z2959,Z7611,Z2959,Z2959⟩,Z3873⟩,⟨⟨(R u96 Z1244 96),Z5797,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2255 48),(R (R Z6935 u70 70) u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3150,(R (R Z7712 u89 89) u105 105),Z3150,Z3150⟩,Z4944⟩,⟨⟨Z1502,Z6136,Z1502,Z1502⟩,⟨(R u112 Z2433 112),(R Z7125 u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3433,Z5230⟩⟩⟩,⟨⟨⟨⟨Z310,Z5321,Z310,Z310⟩,⟨(R u96 Z1549 96),Z6328,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R Z7406 u82 82) u118 118),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,Z3498⟩,⟨⟨Z738,Z5448,Z738,Z738⟩,⟨Z1850,(R Z6509 u89 89),Z1850,Z1850⟩,⟨(R Z2756 u50 50),(R Z7537 u82 82),(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z3733⟩,⟨⟨Z1101,Z5617,Z1101,Z1101⟩,⟨(R u112 Z2070 112),(R (R Z6786 u68 68) u105 105),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3009,(R Z7650 u98 98),Z3009,Z3009⟩,Z4753⟩,⟨⟨(R (R Z1355 u82 82) u89 89),Z5922,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2314,(R (R Z6971 u70 70) u89 89),Z2314,Z2314⟩,⟨Z3211,(R (R Z7748 u98 98) u105 105),Z3211,Z3211⟩,Z5062⟩⟩,⟨⟨⟨(R (R Z401 u68 68) u70 70),Z5360,(R (R Z401 u68 68) u70 70),(R (R Z401 u68 68) u70 70)⟩,⟨(R u96 Z1601 96),(R (R Z6376 u82 82) u105 105),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u119 (R u113 Z2614 113) 119),(R (R Z7439 u89 89) u118 118),(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,Z3568⟩,⟨⟨Z894,Z5476,Z894,Z894⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z6552 u98 98) u118 118),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u119 Z2837 119),(R (R Z7558 u82 82) u118 118),(R u119 Z2837 119),(R u119 Z2837 119)⟩,Z3793⟩,⟨⟨Z1160,Z5704,Z1160,Z1160⟩,⟨Z2138,(R (R Z6830 u68 68) u89 89),Z2138,Z2138⟩,⟨Z3051,Z7677,Z3051,Z3051⟩,Z4800⟩,⟨⟨(R u32 Z1419 32),(R (R Z6003 u68 68) u105 105),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2352 48),(R (R Z7011 u70 70) u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7784,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩,Z5114⟩⟩,⟨⟨⟨(R (R Z588 u10 10) u11 11),Z5382,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u96 Z1651 96),Z6416,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2669,(R (R Z7490 u82 82) u89 89),Z2669,Z2669⟩,Z3618⟩,⟨⟨Z990,Z5501,Z990,Z990⟩,⟨(R (R (R Z1975 u70 70) u98 98) u118 118),(R Z6612 u118 118),(R (R (R Z1975 u70 70) u98 98) u118 118),(R (R (R Z1975 u70 70) u98 98) u118 118)⟩,⟨(R u49 Z2907 49),(R Z7582 u89 89),(R u49 Z2907 49),(R u49 Z2907 49)⟩,Z3849⟩,⟨⟨(R u32 Z1212 32),Z5748,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2212 u11 11),(R (R Z6866 u68 68) u105 105),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3108,(R (R Z7698 u89 89) u105 105),Z3108,Z3108⟩,Z4870⟩,⟨⟨Z1473,(R (R Z6076 u70 70) u105 105),Z1473,Z1473⟩,⟨(R u48 Z2405 48),(R Z7096 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3375,(R Z7822 u105 105),Z3375,Z3375⟩,Z5167⟩⟩,⟨⟨⟨Z648,Z5415,Z648,Z648⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6474 u118 118),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u49 Z2699 49),(R (R Z7514 u82 82) u89 89),(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3663⟩,⟨⟨Z1042,Z5540,Z1042,Z1042⟩,⟨(R u119 Z2022 119),Z6668,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R Z2971 u50 50),(R Z7616 u105 105),(R Z2971 u50 50),(R Z2971 u50 50)⟩,Z3878⟩,⟨⟨(R u9 Z1257 9),Z5808,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨(R u112 Z2273 112),(R (R (R Z6948 u70 70) u82 82) u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3156,(R (R Z7717 u89 89) u105 105),Z3156,Z3156⟩,Z4956⟩,⟨⟨Z1512,(R Z6144 u105 105),Z1512,Z1512⟩,⟨(R u112 Z2472 112),(R (R Z7130 u98 98) u105 105),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3439,Z5265⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24045 ok24045)
